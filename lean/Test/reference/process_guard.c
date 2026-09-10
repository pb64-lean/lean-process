#define _DARWIN_C_SOURCE
/* Not _GNU_SOURCE: on glibc >= 2.38 it redirects strtol to the versioned
 * __isoc23_strtol, reducing the range of runtimes that can execute this test oracle. */
#define _POSIX_C_SOURCE 200809L

#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <poll.h>
#include <signal.h>
#include <spawn.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/file.h>
#include <sys/stat.h>
#include <sys/time.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#ifdef __APPLE__
#include <crt_externs.h>
#else
extern char **environ;
#endif

/*
 * Differential test oracle for a bounded, non-restarting process supervisor.
 *
 * It starts one daemon in a distinct process group and passes the daemon one
 * end of an AF_UNIX socket in PROCESS_GUARD_FD. The other end never
 * leaves this process. The daemon may issue the following newline-delimited
 * protocol:
 *
 *   PING
 *   REGISTER <process-group-id>
 *   UNREGISTER <process-group-id>
 *   SIGNAL <process-group-id> TERM
 *   SIGNAL <process-group-id> KILL
 *   ALIVE <process-group-id>
 *
 * Accepted mutating requests receive "OK\n", ALIVE receives "OK 0\n" or
 * "OK 1\n", and rejected requests receive "ERROR <errno>\n". A daemon must
 * start a managed child behind a gate, put it in a new process group whose
 * leader is still alive, REGISTER that group, wait for OK, and only then
 * release the child. It should UNREGISTER only after the whole group is gone.
 *
 * Daemon exit, control-socket EOF, heartbeat expiry, or a termination signal
 * makes the guard send TERM to the daemon and all registered groups, wait a
 * bounded interval, then send KILL and wait once more. It never restarts the
 * daemon.
 *
 * Process groups contain ordinary descendants, not a hostile process that
 * deliberately escapes with setsid(2). Strong containment of such a process
 * requires an OS facility such as a delegated Linux cgroup; POSIX process
 * groups cannot provide that guarantee on both Linux and macOS.
 */

#define DEFAULT_CONTROL_FD 0
#define DEFAULT_BOOTSTRAP_FD 0
#define DEFAULT_CONTROL_REQUEST_TIMEOUT_MS 5000
#define DEFAULT_STARTUP_HEARTBEAT_TIMEOUT_MS 70000
#define DEFAULT_HEARTBEAT_TIMEOUT_MS 30000
#define DEFAULT_TERM_TIMEOUT_MS 5000
#define DEFAULT_KILL_TIMEOUT_MS 5000
#define MAX_TIMEOUT_MS 600000
#define MAX_BOOTSTRAP_BYTES (64 * 1024)
#define CONTROL_BUFFER_SIZE 4096
#define POLL_INTERVAL_MS 50
#define EOF_EXIT_CODE 70
#define MAX_CREDENTIAL_CLEANUP_ENTRIES 4096
#define MAX_CREDENTIAL_CLEANUP_ERROR_LOGS 16
#define CHILD_HOST_GATE_BYTE 1
#define CHILD_HOST_GATE_FAILURE_EXIT_CODE 125

/* Hard bound on retained process-group registrations. */
#define MAX_REGISTERED_GROUPS 4096

#define CONTROL_FD_ENV "PROCESS_GUARD_FD"
#define PROTOCOL_ENV "PROCESS_GUARD_PROTOCOL"
#define PROTOCOL_VERSION "1"
#define BOOTSTRAP_FILE "bootstrap"

static volatile sig_atomic_t caught_signal = 0;

struct options {
    int control_fd;
    int bootstrap_fd;
    int control_request_timeout_ms;
    int startup_heartbeat_timeout_ms;
    int heartbeat_timeout_ms;
    int term_timeout_ms;
    int kill_timeout_ms;
    const char *lifetime_lock;
    const char *retire_request;
    const char *operation_leases;
    const char *credential_directory;
    char **command;
};

struct child_host_options {
    const char *ready_file;
    int startup_timeout_ms;
    char **command;
};

struct group_registry {
    pid_t values[MAX_REGISTERED_GROUPS];
    size_t size;
};

struct supervisor {
    pid_t guard_pgid;
    pid_t daemon_pid;
    pid_t daemon_pgid;
    int daemon_status;
    bool daemon_reaped;
    int control_fd;
    char control_buffer[CONTROL_BUFFER_SIZE];
    size_t control_size;
    int startup_heartbeat_timeout_ms;
    int heartbeat_timeout_ms;
    int64_t heartbeat_deadline_ms;
    const char *retire_request;
    const char *operation_leases;
    bool invalid_operation_leases_reported;
    struct group_registry groups;
};

enum stop_reason {
    STOP_DAEMON_EXIT,
    STOP_CONTROL_EOF,
    STOP_HEARTBEAT_TIMEOUT,
    STOP_RETIRE_REQUEST,
    STOP_INVALID_RETIRE_REQUEST,
    STOP_PROTOCOL_ERROR,
    STOP_SIGNAL,
    STOP_INTERNAL_ERROR,
};

static void usage(FILE *stream, const char *program) {
    fprintf(
        stream,
        "usage: %s [--control-fd N] [--control-request-timeout-ms N] "
        "[--bootstrap-fd N] "
        "[--startup-heartbeat-timeout-ms N] [--heartbeat-timeout-ms N] "
        "[--term-timeout-ms N] [--kill-timeout-ms N] "
        "[--lifetime-lock PATH] [--retire-request PATH] "
        "[--operation-leases PATH] --credential-directory PATH "
        "-- command [args...]\n",
        program
    );
}

static void child_host_usage(FILE *stream, const char *program) {
    fprintf(
        stream,
        "usage: %s child-host --ready-file PATH [--startup-timeout-ms N] "
        "-- command [args...]\n",
        program
    );
}

static void on_signal(int signal_number) {
    if (caught_signal == 0) {
        caught_signal = signal_number;
    }
}

static int install_signal_handlers(void) {
    const int signals[] = {SIGHUP, SIGINT, SIGQUIT, SIGTERM};
    struct sigaction action;
    memset(&action, 0, sizeof(action));
    action.sa_handler = on_signal;
    sigemptyset(&action.sa_mask);

    for (size_t index = 0; index < sizeof(signals) / sizeof(signals[0]); ++index) {
        if (sigaction(signals[index], &action, NULL) == -1) {
            return -1;
        }
    }

    struct sigaction ignore;
    memset(&ignore, 0, sizeof(ignore));
    ignore.sa_handler = SIG_IGN;
    sigemptyset(&ignore.sa_mask);
    return sigaction(SIGPIPE, &ignore, NULL);
}

static bool parse_integer(const char *text, long minimum, long maximum, long *value) {
    char *end = NULL;
    errno = 0;
    long parsed = strtol(text, &end, 10);
    if (
        errno != 0 ||
        end == text ||
        *end != '\0' ||
        parsed < minimum ||
        parsed > maximum
    ) {
        return false;
    }
    *value = parsed;
    return true;
}

static int parse_options(int argc, char **argv, struct options *options) {
    options->control_fd = DEFAULT_CONTROL_FD;
    options->bootstrap_fd = DEFAULT_BOOTSTRAP_FD;
    options->control_request_timeout_ms = DEFAULT_CONTROL_REQUEST_TIMEOUT_MS;
    options->startup_heartbeat_timeout_ms =
        DEFAULT_STARTUP_HEARTBEAT_TIMEOUT_MS;
    options->heartbeat_timeout_ms = DEFAULT_HEARTBEAT_TIMEOUT_MS;
    options->term_timeout_ms = DEFAULT_TERM_TIMEOUT_MS;
    options->kill_timeout_ms = DEFAULT_KILL_TIMEOUT_MS;
    options->lifetime_lock = NULL;
    options->retire_request = NULL;
    options->operation_leases = NULL;
    options->credential_directory = NULL;
    options->command = NULL;

    int index = 1;
    while (index < argc) {
        if (strcmp(argv[index], "--") == 0) {
            ++index;
            break;
        }
        if (strcmp(argv[index], "--help") == 0) {
            usage(stdout, argv[0]);
            exit(0);
        }
        if (
            strcmp(argv[index], "--lifetime-lock") == 0 ||
            strcmp(argv[index], "--retire-request") == 0 ||
            strcmp(argv[index], "--operation-leases") == 0 ||
            strcmp(argv[index], "--credential-directory") == 0
        ) {
            if (index + 1 >= argc || argv[index + 1][0] == '\0') {
                fprintf(stderr, "%s requires a path\n", argv[index]);
                return -1;
            }
            if (
                strcmp(argv[index], "--lifetime-lock") != 0 &&
                argv[index + 1][0] != '/'
            ) {
                fprintf(stderr, "%s path must be absolute\n", argv[index]);
                return -1;
            }
            if (strcmp(argv[index], "--lifetime-lock") == 0) {
                options->lifetime_lock = argv[index + 1];
            } else if (strcmp(argv[index], "--retire-request") == 0) {
                options->retire_request = argv[index + 1];
            } else if (strcmp(argv[index], "--operation-leases") == 0) {
                options->operation_leases = argv[index + 1];
            } else {
                options->credential_directory = argv[index + 1];
            }
            index += 2;
            continue;
        }
        if (
            strcmp(argv[index], "--control-fd") == 0 ||
            strcmp(argv[index], "--bootstrap-fd") == 0 ||
            strcmp(argv[index], "--control-request-timeout-ms") == 0 ||
            strcmp(argv[index], "--startup-heartbeat-timeout-ms") == 0 ||
            strcmp(argv[index], "--heartbeat-timeout-ms") == 0 ||
            strcmp(argv[index], "--term-timeout-ms") == 0 ||
            strcmp(argv[index], "--kill-timeout-ms") == 0
        ) {
            if (index + 1 >= argc) {
                fprintf(stderr, "%s requires a value\n", argv[index]);
                return -1;
            }
            long parsed = 0;
            if (
                strcmp(argv[index], "--control-fd") == 0 ||
                strcmp(argv[index], "--bootstrap-fd") == 0
            ) {
                if (!parse_integer(argv[index + 1], 0, INT_MAX, &parsed)) {
                    fprintf(stderr, "invalid file descriptor: %s\n", argv[index + 1]);
                    return -1;
                }
                if (strcmp(argv[index], "--control-fd") == 0) {
                    options->control_fd = (int)parsed;
                } else {
                    options->bootstrap_fd = (int)parsed;
                }
            } else {
                if (!parse_integer(argv[index + 1], 1, MAX_TIMEOUT_MS, &parsed)) {
                    fprintf(stderr, "invalid timeout: %s\n", argv[index + 1]);
                    return -1;
                }
                if (strcmp(argv[index], "--control-request-timeout-ms") == 0) {
                    options->control_request_timeout_ms = (int)parsed;
                } else if (
                    strcmp(argv[index], "--startup-heartbeat-timeout-ms") == 0
                ) {
                    options->startup_heartbeat_timeout_ms = (int)parsed;
                } else if (strcmp(argv[index], "--heartbeat-timeout-ms") == 0) {
                    options->heartbeat_timeout_ms = (int)parsed;
                } else if (strcmp(argv[index], "--term-timeout-ms") == 0) {
                    options->term_timeout_ms = (int)parsed;
                } else {
                    options->kill_timeout_ms = (int)parsed;
                }
            }
            index += 2;
            continue;
        }
        fprintf(stderr, "unknown option: %s\n", argv[index]);
        return -1;
    }

    if (index >= argc) {
        fprintf(stderr, "a command is required\n");
        return -1;
    }
    if (
        (options->retire_request == NULL) !=
        (options->operation_leases == NULL)
    ) {
        fprintf(
            stderr,
            "--retire-request and --operation-leases must be used together\n"
        );
        return -1;
    }
    if (options->credential_directory == NULL) {
        fprintf(stderr, "--credential-directory is required\n");
        return -1;
    }
    options->command = &argv[index];
    return 0;
}

static int acquire_lifetime_lock(const char *path) {
    if (path == NULL) {
        return -2;
    }
    int descriptor = open(
        path,
        O_RDWR | O_CREAT | O_NOFOLLOW | O_CLOEXEC,
        0600
    );
    if (descriptor == -1) {
        return -1;
    }
    struct stat information;
    if (
        fstat(descriptor, &information) == -1 ||
        !S_ISREG(information.st_mode) ||
        information.st_uid != geteuid() ||
        fchmod(descriptor, 0600) == -1 ||
        flock(descriptor, LOCK_EX | LOCK_NB) == -1
    ) {
        int saved_errno = errno == 0 ? EPERM : errno;
        close(descriptor);
        errno = saved_errno;
        return -1;
    }
    return descriptor;
}

/*
 * Bind the credential directory itself before the daemon starts. Holding this
 * descriptor prevents a later pathname replacement from redirecting teardown
 * cleanup, and O_NOFOLLOW prevents startup through a symlink.
 */
static int open_private_credential_directory(const char *path) {
    int descriptor = open(
        path,
        O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC
    );
    if (descriptor == -1) {
        return -1;
    }
    struct stat information;
    if (fstat(descriptor, &information) == -1) {
        int saved_errno = errno;
        close(descriptor);
        errno = saved_errno;
        return -1;
    }
    if (
        !S_ISDIR(information.st_mode) ||
        information.st_uid != geteuid() ||
        (information.st_mode & 07777) != 0700
    ) {
        close(descriptor);
        errno = EPERM;
        return -1;
    }
    return descriptor;
}

static int set_socket_timeout(int descriptor, int timeout_ms) {
    struct timeval timeout = {
        .tv_sec = timeout_ms / 1000,
        .tv_usec = (timeout_ms % 1000) * 1000,
    };
    if (
        setsockopt(
            descriptor,
            SOL_SOCKET,
            SO_RCVTIMEO,
            &timeout,
            sizeof(timeout)
        ) == -1
    ) {
        return -1;
    }
    return setsockopt(
        descriptor,
        SOL_SOCKET,
        SO_SNDTIMEO,
        &timeout,
        sizeof(timeout)
    );
}

static int parse_child_host_options(
    int argc,
    char **argv,
    struct child_host_options *options
) {
    options->ready_file = NULL;
    options->startup_timeout_ms = DEFAULT_TERM_TIMEOUT_MS;
    options->command = NULL;

    int index = 2;
    while (index < argc) {
        if (strcmp(argv[index], "--") == 0) {
            ++index;
            break;
        }
        if (
            strcmp(argv[index], "--ready-file") == 0 ||
            strcmp(argv[index], "--startup-timeout-ms") == 0
        ) {
            if (index + 1 >= argc) {
                fprintf(stderr, "%s requires a value\n", argv[index]);
                return -1;
            }
            if (strcmp(argv[index], "--ready-file") == 0) {
                if (argv[index + 1][0] != '/') {
                    fprintf(stderr, "ready file must be an absolute path\n");
                    return -1;
                }
                options->ready_file = argv[index + 1];
            } else {
                long parsed = 0;
                if (!parse_integer(argv[index + 1], 1, MAX_TIMEOUT_MS, &parsed)) {
                    fprintf(stderr, "invalid startup timeout: %s\n", argv[index + 1]);
                    return -1;
                }
                options->startup_timeout_ms = (int)parsed;
            }
            index += 2;
            continue;
        }
        fprintf(stderr, "unknown child-host option: %s\n", argv[index]);
        return -1;
    }
    if (options->ready_file == NULL) {
        fprintf(stderr, "--ready-file is required\n");
        return -1;
    }
    if (index >= argc) {
        fprintf(stderr, "a child command is required\n");
        return -1;
    }
    options->command = &argv[index];
    return 0;
}

static int set_close_on_exec(int descriptor) {
    int flags = fcntl(descriptor, F_GETFD);
    if (flags == -1) {
        return -1;
    }
    return fcntl(descriptor, F_SETFD, flags | FD_CLOEXEC);
}

static int move_away_from(int *descriptor, int reserved) {
    if (*descriptor != reserved) {
        return 0;
    }
    int duplicate = fcntl(*descriptor, F_DUPFD_CLOEXEC, reserved + 1);
    if (duplicate == -1) {
        return -1;
    }
    if (close(*descriptor) == -1) {
        int saved_errno = errno;
        close(duplicate);
        errno = saved_errno;
        return -1;
    }
    *descriptor = duplicate;
    return 0;
}

static int64_t monotonic_milliseconds(void) {
    struct timespec now;
    if (clock_gettime(CLOCK_MONOTONIC, &now) == -1) {
        return -1;
    }
    return (int64_t)now.tv_sec * 1000 + now.tv_nsec / 1000000;
}

static bool group_is_alive(pid_t process_group) {
    if (process_group <= 1) {
        return false;
    }
    if (kill(-process_group, 0) == 0) {
        return true;
    }
    return errno == EPERM;
}

static bool registry_contains(const struct group_registry *registry, pid_t process_group) {
    for (size_t index = 0; index < registry->size; ++index) {
        if (registry->values[index] == process_group) {
            return true;
        }
    }
    return false;
}

static int registry_add(struct group_registry *registry, pid_t process_group) {
    if (registry_contains(registry, process_group)) {
        return 0;
    }
    if (registry->size == MAX_REGISTERED_GROUPS) {
        errno = ENOSPC;
        return -1;
    }
    registry->values[registry->size++] = process_group;
    return 0;
}

static int registry_remove(struct group_registry *registry, pid_t process_group) {
    for (size_t index = 0; index < registry->size; ++index) {
        if (registry->values[index] == process_group) {
            registry->values[index] = registry->values[registry->size - 1];
            --registry->size;
            return 0;
        }
    }
    errno = ENOENT;
    return -1;
}

static int write_all(int descriptor, const char *bytes, size_t size) {
    size_t written = 0;
    while (written < size) {
        ssize_t result = write(descriptor, bytes + written, size - written);
        if (result > 0) {
            written += (size_t)result;
            continue;
        }
        if (result == -1 && errno == EINTR) {
            continue;
        }
        return -1;
    }
    return 0;
}

static int respond_ok(int descriptor) {
    static const char response[] = "OK\n";
    return write_all(descriptor, response, sizeof(response) - 1);
}

static int respond_ok_value(int descriptor, int value) {
    char response[32];
    int length = snprintf(response, sizeof(response), "OK %d\n", value);
    if (length < 0 || (size_t)length >= sizeof(response)) {
        errno = EOVERFLOW;
        return -1;
    }
    return write_all(descriptor, response, (size_t)length);
}

static int respond_error(int descriptor, int error_number) {
    char response[64];
    int length = snprintf(response, sizeof(response), "ERROR %d\n", error_number);
    if (length < 0 || (size_t)length >= sizeof(response)) {
        errno = EOVERFLOW;
        return -1;
    }
    return write_all(descriptor, response, (size_t)length);
}

static int parse_process_group(
    const char *text,
    const struct supervisor *supervisor,
    pid_t *process_group
) {
    long parsed = 0;
    if (!parse_integer(text, 2, INT_MAX, &parsed)) {
        errno = EINVAL;
        return -1;
    }
    pid_t candidate = (pid_t)parsed;
    if (
        candidate == supervisor->guard_pgid ||
        candidate == supervisor->daemon_pgid
    ) {
        errno = EPERM;
        return -1;
    }
    *process_group = candidate;
    return 0;
}

static int handle_control_line(struct supervisor *supervisor, char *line) {
    if (strcmp(line, "PING") == 0) {
        if (respond_ok(supervisor->control_fd) == -1) {
            return -1;
        }
        int64_t now = monotonic_milliseconds();
        if (now < 0) {
            return -1;
        }
        supervisor->heartbeat_deadline_ms =
            now + (int64_t)supervisor->heartbeat_timeout_ms;
        return 0;
    }

    static const char register_prefix[] = "REGISTER ";
    if (strncmp(line, register_prefix, sizeof(register_prefix) - 1) == 0) {
        pid_t process_group = 0;
        if (
            parse_process_group(
                line + sizeof(register_prefix) - 1,
                supervisor,
                &process_group
            ) == -1
        ) {
            int saved_errno = errno;
            return respond_error(supervisor->control_fd, saved_errno);
        }

        /*
         * REGISTER is valid only while the process whose PID supplied the
         * process-group ID is still that group's leader. This is the gate that
         * makes later kill(-pgid, signal) target the intended group rather
         * than an unchecked number.
         */
        pid_t actual_group = getpgid(process_group);
        if (actual_group == -1 || actual_group != process_group) {
            int saved_errno = actual_group == -1 ? errno : EINVAL;
            return respond_error(supervisor->control_fd, saved_errno);
        }
        if (registry_add(&supervisor->groups, process_group) == -1) {
            int saved_errno = errno;
            return respond_error(supervisor->control_fd, saved_errno);
        }
        return respond_ok(supervisor->control_fd);
    }

    static const char unregister_prefix[] = "UNREGISTER ";
    if (strncmp(line, unregister_prefix, sizeof(unregister_prefix) - 1) == 0) {
        pid_t process_group = 0;
        if (
            parse_process_group(
                line + sizeof(unregister_prefix) - 1,
                supervisor,
                &process_group
            ) == -1
        ) {
            int saved_errno = errno;
            return respond_error(supervisor->control_fd, saved_errno);
        }
        if (registry_remove(&supervisor->groups, process_group) == -1) {
            int saved_errno = errno;
            return respond_error(supervisor->control_fd, saved_errno);
        }
        return respond_ok(supervisor->control_fd);
    }

    static const char signal_prefix[] = "SIGNAL ";
    if (strncmp(line, signal_prefix, sizeof(signal_prefix) - 1) == 0) {
        char *argument = line + sizeof(signal_prefix) - 1;
        char *separator = strchr(argument, ' ');
        if (separator == NULL) {
            return respond_error(supervisor->control_fd, EINVAL);
        }
        *separator = '\0';
        pid_t process_group = 0;
        if (parse_process_group(argument, supervisor, &process_group) == -1) {
            int saved_errno = errno;
            return respond_error(supervisor->control_fd, saved_errno);
        }
        if (!registry_contains(&supervisor->groups, process_group)) {
            return respond_error(supervisor->control_fd, ENOENT);
        }
        int signal_number = 0;
        if (strcmp(separator + 1, "TERM") == 0) {
            signal_number = SIGTERM;
        } else if (strcmp(separator + 1, "KILL") == 0) {
            signal_number = SIGKILL;
        } else {
            return respond_error(supervisor->control_fd, EINVAL);
        }
        if (kill(-process_group, signal_number) == -1 && errno != ESRCH) {
            int saved_errno = errno;
            return respond_error(supervisor->control_fd, saved_errno);
        }
        return respond_ok(supervisor->control_fd);
    }

    static const char alive_prefix[] = "ALIVE ";
    if (strncmp(line, alive_prefix, sizeof(alive_prefix) - 1) == 0) {
        pid_t process_group = 0;
        if (
            parse_process_group(
                line + sizeof(alive_prefix) - 1,
                supervisor,
                &process_group
            ) == -1
        ) {
            int saved_errno = errno;
            return respond_error(supervisor->control_fd, saved_errno);
        }
        if (!registry_contains(&supervisor->groups, process_group)) {
            return respond_error(supervisor->control_fd, ENOENT);
        }
        return respond_ok_value(
            supervisor->control_fd,
            group_is_alive(process_group) ? 1 : 0
        );
    }

    return respond_error(supervisor->control_fd, EINVAL);
}

/*
 * Returns 0 after consuming available bytes, 1 on EOF, and -1 on a broken
 * protocol or response channel.
 */
static int consume_control(struct supervisor *supervisor) {
    if (supervisor->control_size == sizeof(supervisor->control_buffer)) {
        (void)respond_error(supervisor->control_fd, EMSGSIZE);
        errno = EMSGSIZE;
        return -1;
    }

    ssize_t count = read(
        supervisor->control_fd,
        supervisor->control_buffer + supervisor->control_size,
        sizeof(supervisor->control_buffer) - supervisor->control_size
    );
    if (count == 0) {
        return 1;
    }
    if (count == -1) {
        if (errno == EINTR) {
            return 0;
        }
        return -1;
    }
    supervisor->control_size += (size_t)count;

    size_t consumed = 0;
    for (size_t index = 0; index < supervisor->control_size; ++index) {
        if (supervisor->control_buffer[index] != '\n') {
            continue;
        }
        supervisor->control_buffer[index] = '\0';
        if (
            index > consumed &&
            supervisor->control_buffer[index - 1] == '\r'
        ) {
            supervisor->control_buffer[index - 1] = '\0';
        }
        if (
            handle_control_line(
                supervisor,
                supervisor->control_buffer + consumed
            ) == -1
        ) {
            return -1;
        }
        consumed = index + 1;
    }

    if (consumed > 0) {
        size_t remaining = supervisor->control_size - consumed;
        memmove(
            supervisor->control_buffer,
            supervisor->control_buffer + consumed,
            remaining
        );
        supervisor->control_size = remaining;
    }
    if (supervisor->control_size == sizeof(supervisor->control_buffer)) {
        (void)respond_error(supervisor->control_fd, EMSGSIZE);
        errno = EMSGSIZE;
        return -1;
    }
    return 0;
}

static int reap_daemon(struct supervisor *supervisor) {
    if (supervisor->daemon_reaped) {
        return 1;
    }
    int status = 0;
    pid_t result = waitpid(supervisor->daemon_pid, &status, WNOHANG);
    if (result == 0) {
        return 0;
    }
    if (result == supervisor->daemon_pid) {
        supervisor->daemon_status = status;
        supervisor->daemon_reaped = true;
        return 1;
    }
    if (result == -1 && errno == EINTR) {
        return 0;
    }
    return -1;
}

static bool all_targets_gone(struct supervisor *supervisor) {
    /*
     * The daemon leader may exit before an ordinary descendant in its process
     * group. Reaping the leader does not dissolve that group, so ownership of
     * the daemon group lasts until the whole group is gone.
     */
    if (group_is_alive(supervisor->daemon_pgid)) {
        return false;
    }
    for (size_t index = 0; index < supervisor->groups.size; ++index) {
        if (group_is_alive(supervisor->groups.values[index])) {
            return false;
        }
    }
    return true;
}

static void signal_targets(struct supervisor *supervisor, int signal_number) {
    if (kill(-supervisor->daemon_pgid, signal_number) == -1 && errno != ESRCH) {
        fprintf(
            stderr,
            "process-guard: could not signal daemon group %ld: %s\n",
            (long)supervisor->daemon_pgid,
            strerror(errno)
        );
    }
    for (size_t index = 0; index < supervisor->groups.size; ++index) {
        pid_t process_group = supervisor->groups.values[index];
        if (kill(-process_group, signal_number) == -1 && errno != ESRCH) {
            fprintf(
                stderr,
                "process-guard: could not signal registered group %ld: %s\n",
                (long)process_group,
                strerror(errno)
            );
        }
    }
}

static void wait_for_targets(struct supervisor *supervisor, int timeout_ms) {
    int64_t started = monotonic_milliseconds();
    int64_t deadline =
        started < 0 ? -1 : started + (int64_t)timeout_ms;

    while (true) {
        int reaped = reap_daemon(supervisor);
        if (reaped == -1 && errno != ECHILD) {
            break;
        }
        if (all_targets_gone(supervisor)) {
            break;
        }
        if (timeout_ms == 0) {
            break;
        }
        int64_t now = monotonic_milliseconds();
        if (now < 0 || deadline < 0 || now >= deadline) {
            break;
        }
        struct timespec delay = {.tv_sec = 0, .tv_nsec = 20 * 1000 * 1000};
        while (nanosleep(&delay, &delay) == -1 && errno == EINTR) {
        }
    }
}

static void terminate_targets(
    struct supervisor *supervisor,
    int term_timeout_ms,
    int kill_timeout_ms
) {
    signal_targets(supervisor, SIGTERM);
    wait_for_targets(supervisor, term_timeout_ms);
    if (!all_targets_gone(supervisor)) {
        signal_targets(supervisor, SIGKILL);
        wait_for_targets(supervisor, kill_timeout_ms);
    }
    (void)reap_daemon(supervisor);
}

/*
 * Remove only flat entries from the directory inode bound at startup.
 * unlinkat(2) removes a symlink itself and never follows its target. A
 * directory or any other cleanup failure is left for the launcher's later
 * generation-tree cleanup; diagnostics are capped so teardown stays bounded.
 */
static void clear_runtime_credentials(int credential_directory) {
    int scan_descriptor = fcntl(
        credential_directory,
        F_DUPFD_CLOEXEC,
        0
    );
    if (scan_descriptor == -1) {
        fprintf(
            stderr,
            "process-guard: could not inspect runtime credentials: %s\n",
            strerror(errno)
        );
        return;
    }
    DIR *directory = fdopendir(scan_descriptor);
    if (directory == NULL) {
        int saved_errno = errno;
        close(scan_descriptor);
        fprintf(
            stderr,
            "process-guard: could not inspect runtime credentials: %s\n",
            strerror(saved_errno)
        );
        return;
    }

    size_t cleanup_errors = 0;
    size_t inspected_entries = 0;
    while (true) {
        errno = 0;
        struct dirent *entry = readdir(directory);
        if (entry == NULL) {
            if (errno != 0) {
                ++cleanup_errors;
                fprintf(
                    stderr,
                    "process-guard: could not enumerate runtime credentials: %s\n",
                    strerror(errno)
                );
            }
            break;
        }
        if (
            strcmp(entry->d_name, ".") == 0 ||
            strcmp(entry->d_name, "..") == 0
        ) {
            continue;
        }
        ++inspected_entries;
        if (inspected_entries > MAX_CREDENTIAL_CLEANUP_ENTRIES) {
            ++cleanup_errors;
            fprintf(
                stderr,
                "process-guard: runtime credential cleanup exceeded "
                "the %d-entry bound\n",
                MAX_CREDENTIAL_CLEANUP_ENTRIES
            );
            break;
        }
        if (
            unlinkat(credential_directory, entry->d_name, 0) == -1 &&
            errno != ENOENT
        ) {
            if (cleanup_errors < MAX_CREDENTIAL_CLEANUP_ERROR_LOGS) {
                fprintf(
                    stderr,
                    "process-guard: could not remove runtime credential %s: %s\n",
                    entry->d_name,
                    strerror(errno)
                );
            }
            ++cleanup_errors;
        }
    }
    if (closedir(directory) == -1) {
        ++cleanup_errors;
        fprintf(
            stderr,
            "process-guard: could not close runtime credential scan: %s\n",
            strerror(errno)
        );
    }
    if (cleanup_errors > MAX_CREDENTIAL_CLEANUP_ERROR_LOGS) {
        fprintf(
            stderr,
            "process-guard: runtime credential cleanup had %zu errors "
            "(only the first %d removal errors were logged)\n",
            cleanup_errors,
            MAX_CREDENTIAL_CLEANUP_ERROR_LOGS
        );
    }
}

/*
 * The lifetime lock is the generation reclamation boundary. Once this guard
 * owns it, every exit path must clear credentials through the bound directory
 * descriptor before making that lock acquirable.
 */
static void release_generation_resources(
    int credential_directory,
    int lifetime_lock
) {
    clear_runtime_credentials(credential_directory);
    if (close(credential_directory) == -1) {
        fprintf(
            stderr,
            "process-guard: could not close private credential directory: %s\n",
            strerror(errno)
        );
    }
    if (lifetime_lock >= 0 && close(lifetime_lock) == -1) {
        fprintf(
            stderr,
            "process-guard: could not release lifetime lock: %s\n",
            strerror(errno)
        );
    }
}

/*
 * The launcher supplies bootstrap bytes through an unlinked private
 * regular file. Materialize the fixed pathname only after the guard owns the
 * generation lifetime lock, so no launcher-death window can strand secrets
 * without a live cleanup owner.
 */
static int materialize_bootstrap(
    int bootstrap_source,
    int credential_directory
) {
    struct stat source_information;
    if (fstat(bootstrap_source, &source_information) == -1) {
        return -1;
    }
    if (
        !S_ISREG(source_information.st_mode) ||
        source_information.st_uid != geteuid() ||
        (source_information.st_mode & 07777) != 0600 ||
        source_information.st_nlink != 0 ||
        source_information.st_size <= 0 ||
        source_information.st_size > MAX_BOOTSTRAP_BYTES
    ) {
        errno = EINVAL;
        return -1;
    }
    if (lseek(bootstrap_source, 0, SEEK_SET) == (off_t)-1) {
        return -1;
    }

    int output = openat(
        credential_directory,
        BOOTSTRAP_FILE,
        O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW | O_CLOEXEC,
        0600
    );
    if (output == -1) {
        return -1;
    }

    int result = -1;
    off_t remaining = source_information.st_size;
    char buffer[4096];
    while (remaining > 0) {
        size_t requested =
            remaining < (off_t)sizeof(buffer) ?
            (size_t)remaining :
            sizeof(buffer);
        ssize_t count = read(bootstrap_source, buffer, requested);
        if (count == -1 && errno == EINTR) {
            continue;
        }
        if (count <= 0) {
            errno = count == 0 ? EIO : errno;
            goto done;
        }
        if (write_all(output, buffer, (size_t)count) == -1) {
            goto done;
        }
        remaining -= count;
    }

    char extra;
    while (true) {
        ssize_t count = read(bootstrap_source, &extra, 1);
        if (count == -1 && errno == EINTR) {
            continue;
        }
        if (count == -1) {
            goto done;
        }
        if (count != 0) {
            errno = EFBIG;
            goto done;
        }
        break;
    }
    if (fchmod(output, 0600) == -1 || fsync(output) == -1) {
        goto done;
    }
    result = 0;

done:
    {
        int saved_errno = errno == 0 ? EIO : errno;
        if (close(output) == -1 && result == 0) {
            saved_errno = errno;
            result = -1;
        }
        if (result == -1) {
            (void)unlinkat(credential_directory, BOOTSTRAP_FILE, 0);
            errno = saved_errno;
        }
    }
    return result;
}

/*
 * Gives an already queued heartbeat one non-blocking opportunity to renew an
 * expired lease. This avoids retiring a responsive daemon merely because the
 * guard was descheduled at the exact boundary.
 */
static int heartbeat_poll_timeout(
    const struct supervisor *supervisor,
    bool *deadline_reached
) {
    int64_t now = monotonic_milliseconds();
    if (now < 0) {
        return -1;
    }
    int64_t remaining = supervisor->heartbeat_deadline_ms - now;
    if (remaining <= 0) {
        *deadline_reached = true;
        return 0;
    }
    *deadline_reached = false;
    return remaining < POLL_INTERVAL_MS ? (int)remaining : POLL_INTERVAL_MS;
}

enum retire_request_state {
    RETIRE_REQUEST_ABSENT,
    RETIRE_REQUEST_VALID,
    RETIRE_REQUEST_INVALID,
};

/*
 * lstat(2) observes only the fixed directory entry. The guard never opens the
 * request, so even an invalid symlink cannot redirect it outside the private
 * generation directory. A malformed entry still requests retirement, but the
 * operation-lease gate below remains authoritative.
 */
static enum retire_request_state inspect_retire_request(const char *path) {
    if (path == NULL) {
        return RETIRE_REQUEST_ABSENT;
    }
    struct stat information;
    if (lstat(path, &information) == -1) {
        return errno == ENOENT ?
            RETIRE_REQUEST_ABSENT :
            RETIRE_REQUEST_INVALID;
    }
    if (
        !S_ISREG(information.st_mode) ||
        information.st_uid != geteuid() ||
        (information.st_mode & 0777) != 0600 ||
        information.st_nlink != 1
    ) {
        return RETIRE_REQUEST_INVALID;
    }
    return RETIRE_REQUEST_VALID;
}

enum operation_lease_state {
    OPERATION_LEASES_EMPTY,
    OPERATION_LEASES_BUSY,
    OPERATION_LEASES_INVALID,
};

/*
 * Retirement is authorized only by a validated empty directory. Any entry,
 * including an unexpected file type, is conservatively treated as an active
 * lease. An unreadable, replaced, symlinked, or incorrectly permissioned
 * directory is invalid and also blocks retirement.
 */
static enum operation_lease_state inspect_operation_leases(const char *path) {
    int descriptor = open(
        path,
        O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC
    );
    if (descriptor == -1) {
        return OPERATION_LEASES_INVALID;
    }
    struct stat information;
    if (
        fstat(descriptor, &information) == -1 ||
        !S_ISDIR(information.st_mode) ||
        information.st_uid != geteuid() ||
        (information.st_mode & 0777) != 0700
    ) {
        close(descriptor);
        return OPERATION_LEASES_INVALID;
    }

    DIR *directory = fdopendir(descriptor);
    if (directory == NULL) {
        close(descriptor);
        return OPERATION_LEASES_INVALID;
    }
    enum operation_lease_state state = OPERATION_LEASES_EMPTY;
    errno = 0;
    while (true) {
        struct dirent *entry = readdir(directory);
        if (entry == NULL) {
            if (errno != 0) {
                state = OPERATION_LEASES_INVALID;
            }
            break;
        }
        if (
            strcmp(entry->d_name, ".") != 0 &&
            strcmp(entry->d_name, "..") != 0
        ) {
            state = OPERATION_LEASES_BUSY;
            break;
        }
        errno = 0;
    }
    if (closedir(directory) == -1) {
        return OPERATION_LEASES_INVALID;
    }
    return state;
}

static enum stop_reason supervise(struct supervisor *supervisor) {
    int64_t started = monotonic_milliseconds();
    if (started < 0) {
        return STOP_INTERNAL_ERROR;
    }
    supervisor->heartbeat_deadline_ms =
        started + (int64_t)supervisor->startup_heartbeat_timeout_ms;

    while (true) {
        if (caught_signal != 0) {
            return STOP_SIGNAL;
        }
        int reaped = reap_daemon(supervisor);
        if (reaped == 1) {
            return STOP_DAEMON_EXIT;
        }
        if (reaped == -1) {
            return STOP_INTERNAL_ERROR;
        }
        enum retire_request_state retire_request =
            inspect_retire_request(supervisor->retire_request);
        if (retire_request != RETIRE_REQUEST_ABSENT) {
            enum operation_lease_state operation_leases =
                inspect_operation_leases(supervisor->operation_leases);
            if (operation_leases == OPERATION_LEASES_EMPTY) {
                return retire_request == RETIRE_REQUEST_VALID ?
                    STOP_RETIRE_REQUEST :
                    STOP_INVALID_RETIRE_REQUEST;
            }
            if (
                operation_leases == OPERATION_LEASES_INVALID &&
                !supervisor->invalid_operation_leases_reported
            ) {
                fprintf(
                    stderr,
                    "process-guard: invalid operation lease directory; "
                    "retirement remains pending\n"
                );
                supervisor->invalid_operation_leases_reported = true;
            } else if (operation_leases != OPERATION_LEASES_INVALID) {
                supervisor->invalid_operation_leases_reported = false;
            }
        }

        struct pollfd descriptor = {
            .fd = supervisor->control_fd,
            .events = POLLIN | POLLHUP,
            .revents = 0,
        };
        bool heartbeat_deadline_reached = false;
        int poll_timeout = heartbeat_poll_timeout(
            supervisor,
            &heartbeat_deadline_reached
        );
        if (poll_timeout < 0) {
            return STOP_INTERNAL_ERROR;
        }
        int64_t heartbeat_deadline_before_poll =
            supervisor->heartbeat_deadline_ms;
        int result = poll(&descriptor, 1, poll_timeout);
        if (result == -1) {
            if (errno == EINTR) {
                continue;
            }
            return STOP_INTERNAL_ERROR;
        }
        if (result == 0) {
            if (heartbeat_deadline_reached) {
                return STOP_HEARTBEAT_TIMEOUT;
            }
            continue;
        }
        if ((descriptor.revents & (POLLERR | POLLNVAL)) != 0) {
            return STOP_PROTOCOL_ERROR;
        }
        if ((descriptor.revents & (POLLIN | POLLHUP)) != 0) {
            int consumed = consume_control(supervisor);
            if (consumed == -1) {
                return STOP_PROTOCOL_ERROR;
            }
            if (consumed == 1) {
                /*
                 * Normal process exit closes the socket just before waitpid
                 * becomes observable. Give that status a short opportunity to
                 * win so an ordinary daemon exit retains its exit code.
                 */
                for (int attempts = 0; attempts < 5; ++attempts) {
                    int after_eof = reap_daemon(supervisor);
                    if (after_eof == 1) {
                        return STOP_DAEMON_EXIT;
                    }
                    if (after_eof == -1) {
                        return STOP_INTERNAL_ERROR;
                    }
                    struct timespec delay = {
                        .tv_sec = 0,
                        .tv_nsec = 10 * 1000 * 1000,
                    };
                    while (nanosleep(&delay, &delay) == -1 && errno == EINTR) {
                    }
                }
                return STOP_CONTROL_EOF;
            }
            if (
                heartbeat_deadline_reached &&
                supervisor->heartbeat_deadline_ms ==
                    heartbeat_deadline_before_poll
            ) {
                return STOP_HEARTBEAT_TIMEOUT;
            }
        }
    }
}

static int daemon_exit_code(int status) {
    if (WIFEXITED(status)) {
        return WEXITSTATUS(status);
    }
    if (WIFSIGNALED(status)) {
        return 128 + WTERMSIG(status);
    }
    return EOF_EXIT_CODE;
}

static char **current_environment(void) {
#ifdef __APPLE__
    return *_NSGetEnviron();
#else
    return environ;
#endif
}

static bool environment_entry_has_name(const char *entry, const char *name) {
    size_t name_size = strlen(name);
    return strncmp(entry, name, name_size) == 0 && entry[name_size] == '=';
}

static int build_daemon_environment(
    int control_fd,
    char *control_fd_entry,
    size_t control_fd_entry_size,
    char ***daemon_environment
) {
    int length = snprintf(
        control_fd_entry,
        control_fd_entry_size,
        "%s=%d",
        CONTROL_FD_ENV,
        control_fd
    );
    if (length < 0 || (size_t)length >= control_fd_entry_size) {
        errno = EOVERFLOW;
        return -1;
    }

    char **inherited = current_environment();
    size_t retained = 0;
    for (size_t index = 0; inherited[index] != NULL; ++index) {
        if (
            !environment_entry_has_name(inherited[index], CONTROL_FD_ENV) &&
            !environment_entry_has_name(inherited[index], PROTOCOL_ENV)
        ) {
            ++retained;
        }
    }
    if (retained > SIZE_MAX / sizeof(char *) - 3) {
        errno = EOVERFLOW;
        return -1;
    }

    char **environment = malloc((retained + 3) * sizeof(char *));
    if (environment == NULL) {
        return -1;
    }
    size_t target = 0;
    for (size_t index = 0; inherited[index] != NULL; ++index) {
        if (
            !environment_entry_has_name(inherited[index], CONTROL_FD_ENV) &&
            !environment_entry_has_name(inherited[index], PROTOCOL_ENV)
        ) {
            environment[target++] = inherited[index];
        }
    }
    static char protocol_entry[] = PROTOCOL_ENV "=" PROTOCOL_VERSION;
    environment[target++] = control_fd_entry;
    environment[target++] = protocol_entry;
    environment[target] = NULL;
    *daemon_environment = environment;
    return 0;
}

static int launch_daemon(
    const struct options *options,
    int child_control,
    int guard_control,
    pid_t *daemon_pid
) {
    if (
        child_control == options->control_fd ||
        guard_control == options->control_fd ||
        child_control == guard_control
    ) {
        errno = EINVAL;
        return -1;
    }

    char control_fd_entry[sizeof(CONTROL_FD_ENV) + 32];
    char **daemon_environment = NULL;
    if (
        build_daemon_environment(
            options->control_fd,
            control_fd_entry,
            sizeof(control_fd_entry),
            &daemon_environment
        ) == -1
    ) {
        return -1;
    }

    int result = 0;
    posix_spawn_file_actions_t file_actions;
    result = posix_spawn_file_actions_init(&file_actions);
    if (result != 0) {
        goto release_environment;
    }
    result = posix_spawn_file_actions_addclose(&file_actions, guard_control);
    if (result != 0) {
        goto destroy_file_actions;
    }
    result = posix_spawn_file_actions_adddup2(
        &file_actions,
        child_control,
        options->control_fd
    );
    if (result != 0) {
        goto destroy_file_actions;
    }
    result = posix_spawn_file_actions_addclose(&file_actions, child_control);
    if (result != 0) {
        goto destroy_file_actions;
    }

    posix_spawnattr_t attributes;
    result = posix_spawnattr_init(&attributes);
    if (result != 0) {
        goto destroy_file_actions;
    }
    result = posix_spawnattr_setpgroup(&attributes, 0);
    if (result != 0) {
        goto destroy_attributes;
    }

    sigset_t default_signals;
    if (sigemptyset(&default_signals) == -1) {
        result = errno;
        goto destroy_attributes;
    }
    const int child_default_signals[] = {
        SIGHUP,
        SIGINT,
        SIGQUIT,
        SIGTERM,
        SIGPIPE,
    };
    for (
        size_t index = 0;
        index < sizeof(child_default_signals) / sizeof(child_default_signals[0]);
        ++index
    ) {
        if (sigaddset(&default_signals, child_default_signals[index]) == -1) {
            result = errno;
            goto destroy_attributes;
        }
    }
    result = posix_spawnattr_setsigdefault(&attributes, &default_signals);
    if (result != 0) {
        goto destroy_attributes;
    }
    const short flags = POSIX_SPAWN_SETPGROUP | POSIX_SPAWN_SETSIGDEF;
    result = posix_spawnattr_setflags(&attributes, flags);
    if (result != 0) {
        goto destroy_attributes;
    }
    result = posix_spawnp(
        daemon_pid,
        options->command[0],
        &file_actions,
        &attributes,
        options->command,
        daemon_environment
    );

destroy_attributes:
    (void)posix_spawnattr_destroy(&attributes);
destroy_file_actions:
    (void)posix_spawn_file_actions_destroy(&file_actions);
release_environment:
    free(daemon_environment);
    if (result != 0) {
        errno = result;
        return -1;
    }
    return 0;
}

static int publish_child_host_ready(const char *path, pid_t process_id) {
    int descriptor = open(
        path,
        O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW | O_CLOEXEC,
        0600
    );
    if (descriptor == -1) {
        return -1;
    }

    char payload[64];
    int length = snprintf(
        payload,
        sizeof(payload),
        "READY %s %ld\n",
        PROTOCOL_VERSION,
        (long)process_id
    );
    if (
        length < 0 ||
        (size_t)length >= sizeof(payload) ||
        write_all(descriptor, payload, (size_t)length) == -1 ||
        fsync(descriptor) == -1
    ) {
        int saved_errno = errno == 0 ? EIO : errno;
        close(descriptor);
        unlink(path);
        errno = saved_errno;
        return -1;
    }
    if (close(descriptor) == -1) {
        int saved_errno = errno;
        unlink(path);
        errno = saved_errno;
        return -1;
    }
    return 0;
}

static int await_child_host_gate(int timeout_ms) {
    int64_t started = monotonic_milliseconds();
    if (started < 0) {
        return -1;
    }
    int64_t deadline = started + (int64_t)timeout_ms;

    while (true) {
        int64_t now = monotonic_milliseconds();
        if (now < 0) {
            return -1;
        }
        if (now >= deadline) {
            errno = ETIMEDOUT;
            return -1;
        }
        int64_t remaining = deadline - now;
        int wait_ms = remaining > INT_MAX ? INT_MAX : (int)remaining;
        struct pollfd gate = {
            .fd = STDIN_FILENO,
            .events = POLLIN | POLLHUP,
            .revents = 0,
        };
        int result = poll(&gate, 1, wait_ms);
        if (result == -1) {
            if (errno == EINTR) {
                continue;
            }
            return -1;
        }
        if (result == 0) {
            errno = ETIMEDOUT;
            return -1;
        }
        if ((gate.revents & (POLLERR | POLLNVAL)) != 0) {
            errno = EPIPE;
            return -1;
        }
        if ((gate.revents & (POLLIN | POLLHUP)) != 0) {
            unsigned char byte = 0;
            ssize_t count = read(STDIN_FILENO, &byte, 1);
            if (count == 1) {
                if (byte != CHILD_HOST_GATE_BYTE) {
                    errno = EPROTO;
                    return -1;
                }
                return 0;
            }
            if (count == 0) {
                errno = EPIPE;
                return -1;
            }
            if (errno != EINTR) {
                return -1;
            }
        }
    }
}

static int child_host_main(int argc, char **argv) {
    struct child_host_options options;
    if (parse_child_host_options(argc, argv, &options) == -1) {
        child_host_usage(stderr, argv[0]);
        return 2;
    }
    umask(0077);

    pid_t process_id = getpid();
    if (
        setpgid(0, 0) == -1 &&
        !(errno == EPERM && getpgrp() == process_id)
    ) {
        fprintf(
            stderr,
            "process-guard child-host: could not create process group: %s\n",
            strerror(errno)
        );
        return CHILD_HOST_GATE_FAILURE_EXIT_CODE;
    }
    if (getpgrp() != process_id) {
        fprintf(
            stderr,
            "process-guard child-host: process is not its group leader\n"
        );
        return CHILD_HOST_GATE_FAILURE_EXIT_CODE;
    }
    if (publish_child_host_ready(options.ready_file, process_id) == -1) {
        fprintf(
            stderr,
            "process-guard child-host: could not publish readiness: %s\n",
            strerror(errno)
        );
        return CHILD_HOST_GATE_FAILURE_EXIT_CODE;
    }
    if (await_child_host_gate(options.startup_timeout_ms) == -1) {
        int saved_errno = errno;
        unlink(options.ready_file);
        fprintf(
            stderr,
            "process-guard child-host: startup gate failed: %s\n",
            strerror(saved_errno)
        );
        return CHILD_HOST_GATE_FAILURE_EXIT_CODE;
    }
    if (unlink(options.ready_file) == -1 && errno != ENOENT) {
        fprintf(
            stderr,
            "process-guard child-host: could not remove readiness: %s\n",
            strerror(errno)
        );
        return CHILD_HOST_GATE_FAILURE_EXIT_CODE;
    }

    unsetenv(CONTROL_FD_ENV);
    unsetenv(PROTOCOL_ENV);
    execvp(options.command[0], options.command);
    fprintf(
        stderr,
        "process-guard child-host: could not execute %s: %s\n",
        options.command[0],
        strerror(errno)
    );
    return 127;
}

int main(int argc, char **argv) {
    if (argc > 1 && strcmp(argv[1], "child-host") == 0) {
        return child_host_main(argc, argv);
    }

    struct options options;
    if (parse_options(argc, argv, &options) == -1) {
        usage(stderr, argv[0]);
        return 2;
    }

    umask(0077);
    if (install_signal_handlers() == -1) {
        fprintf(
            stderr,
            "process-guard: could not install signal handlers: %s\n",
            strerror(errno)
        );
        return EOF_EXIT_CODE;
    }

    /*
     * The guard remains in the foreground from its launcher's perspective,
     * but starts a new session so terminal hangup and job-control signals do
     * not couple it to that launcher. A Python launcher can safely redirect
     * stdio and forget the resulting process after readiness is published.
     */
    if (getsid(0) != getpid() && setsid() == -1) {
        fprintf(
            stderr,
            "process-guard: could not detach into a new session: %s\n",
            strerror(errno)
        );
        return EOF_EXIT_CODE;
    }

    int credential_directory = open_private_credential_directory(
        options.credential_directory
    );
    if (credential_directory == -1) {
        fprintf(
            stderr,
            "process-guard: could not bind private credential directory: %s\n",
            strerror(errno)
        );
        close(options.bootstrap_fd);
        return EOF_EXIT_CODE;
    }

    int lifetime_lock = acquire_lifetime_lock(options.lifetime_lock);
    if (lifetime_lock == -1) {
        fprintf(
            stderr,
            "process-guard: could not acquire lifetime lock: %s\n",
            strerror(errno)
        );
        close(options.bootstrap_fd);
        close(credential_directory);
        return EOF_EXIT_CODE;
    }

    if (
        materialize_bootstrap(
            options.bootstrap_fd,
            credential_directory
        ) == -1
    ) {
        fprintf(
            stderr,
            "process-guard: could not materialize daemon bootstrap: %s\n",
            strerror(errno)
        );
        close(options.bootstrap_fd);
        release_generation_resources(credential_directory, lifetime_lock);
        return EOF_EXIT_CODE;
    }
    if (close(options.bootstrap_fd) == -1) {
        fprintf(
            stderr,
            "process-guard: could not close daemon bootstrap source: %s\n",
            strerror(errno)
        );
        release_generation_resources(credential_directory, lifetime_lock);
        return EOF_EXIT_CODE;
    }

    int control[2];
    if (socketpair(AF_UNIX, SOCK_STREAM, 0, control) == -1) {
        fprintf(
            stderr,
            "process-guard: could not create control socket: %s\n",
            strerror(errno)
        );
        release_generation_resources(credential_directory, lifetime_lock);
        return EOF_EXIT_CODE;
    }
    if (
        set_close_on_exec(control[0]) == -1 ||
        set_close_on_exec(control[1]) == -1 ||
        set_socket_timeout(
            control[0],
            options.control_request_timeout_ms
        ) == -1 ||
        set_socket_timeout(
            control[1],
            options.control_request_timeout_ms
        ) == -1
    ) {
        fprintf(
            stderr,
            "process-guard: could not configure control socket: %s\n",
            strerror(errno)
        );
        close(control[0]);
        close(control[1]);
        release_generation_resources(credential_directory, lifetime_lock);
        return EOF_EXIT_CODE;
    }

    /*
     * Keep both endpoints away from the descriptor selected for the daemon.
     * The spawn dup2 action must use distinct descriptors so it clears
     * FD_CLOEXEC portably before closing the original child endpoint.
     */
    if (
        move_away_from(&control[0], options.control_fd) == -1 ||
        move_away_from(&control[1], options.control_fd) == -1
    ) {
        fprintf(
            stderr,
            "process-guard: could not reserve daemon control fd: %s\n",
            strerror(errno)
        );
        close(control[0]);
        close(control[1]);
        release_generation_resources(credential_directory, lifetime_lock);
        return EOF_EXIT_CODE;
    }

    pid_t daemon_pid = 0;
    if (launch_daemon(&options, control[1], control[0], &daemon_pid) == -1) {
        fprintf(
            stderr,
            "process-guard: could not start daemon: %s\n",
            strerror(errno)
        );
        close(control[0]);
        close(control[1]);
        release_generation_resources(credential_directory, lifetime_lock);
        return EOF_EXIT_CODE;
    }
    close(control[1]);

    struct supervisor supervisor;
    memset(&supervisor, 0, sizeof(supervisor));
    supervisor.guard_pgid = getpgrp();
    supervisor.daemon_pid = daemon_pid;
    supervisor.daemon_pgid = daemon_pid;
    supervisor.control_fd = control[0];
    supervisor.startup_heartbeat_timeout_ms =
        options.startup_heartbeat_timeout_ms;
    supervisor.heartbeat_timeout_ms = options.heartbeat_timeout_ms;
    supervisor.retire_request = options.retire_request;
    supervisor.operation_leases = options.operation_leases;

    enum stop_reason reason = supervise(&supervisor);
    close(supervisor.control_fd);
    if (reason == STOP_HEARTBEAT_TIMEOUT) {
        fprintf(
            stderr,
            "process-guard: daemon heartbeat timed out; retiring generation\n"
        );
    } else if (reason == STOP_RETIRE_REQUEST) {
        fprintf(
            stderr,
            "process-guard: generation retirement requested\n"
        );
    } else if (reason == STOP_INVALID_RETIRE_REQUEST) {
        fprintf(
            stderr,
            "process-guard: invalid retire request; retiring generation\n"
        );
    }

    /*
     * A successfully reaped daemon leader can still have descendants in its
     * process group. Always retire every owned group before releasing the
     * lifetime lock and reporting the daemon's status.
     */
    terminate_targets(
        &supervisor,
        options.term_timeout_ms,
        options.kill_timeout_ms
    );
    release_generation_resources(credential_directory, lifetime_lock);

    if (reason == STOP_DAEMON_EXIT && supervisor.daemon_reaped) {
        return daemon_exit_code(supervisor.daemon_status);
    }
    if (reason == STOP_SIGNAL) {
        return 128 + caught_signal;
    }
    return EOF_EXIT_CODE;
}

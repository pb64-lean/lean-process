#define _GNU_SOURCE
#define _DARWIN_C_SOURCE
#define _POSIX_C_SOURCE 200809L

#include "process_guard_posix.h"

#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <spawn.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/random.h>
#include <sys/resource.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/time.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>

#ifdef __APPLE__
#include <crt_externs.h>
#else
#include <sys/syscall.h>
#endif

#if defined(__linux__) && defined(__GLIBC__)
extern char *program_invocation_name;
#endif

_Static_assert(sizeof(int) == sizeof(int32_t), "Lean Int32 requires a 32-bit int");
_Static_assert(sizeof(pid_t) == sizeof(int32_t), "Lean Pid requires a 32-bit pid_t");
/* Keep the hard-coded Lean ABI constant tied to each supported system header. */
#ifdef __APPLE__
_Static_assert(O_NONBLOCK == 0x00000004, "Darwin O_NONBLOCK ABI changed");
#elif defined(__linux__)
_Static_assert(O_NONBLOCK == 0x00000800, "Linux O_NONBLOCK ABI changed");
#endif

LEAN_EXPORT uint32_t lean_process_guard_o_nofollow_raw(b_lean_obj_arg unit) {
    (void)unit;
    return O_NOFOLLOW;
}

LEAN_EXPORT uint32_t lean_process_guard_o_directory_raw(b_lean_obj_arg unit) {
    (void)unit;
    return O_DIRECTORY;
}

LEAN_EXPORT uint32_t lean_process_guard_o_noctty_raw(b_lean_obj_arg unit) {
    (void)unit;
    return O_NOCTTY;
}

LEAN_EXPORT uint32_t lean_process_guard_sock_cloexec_raw(b_lean_obj_arg unit) {
    (void)unit;
#ifdef SOCK_CLOEXEC
    return SOCK_CLOEXEC;
#else
    return 0;
#endif
}

static lean_obj_res raw_except_error(int error_number) {
    lean_object *result = lean_alloc_ctor(0, 1, 0);
    lean_ctor_set(result, 0, lean_box_uint32((uint32_t)error_number));
    return result;
}

static lean_obj_res raw_except_ok(lean_obj_arg value) {
    lean_object *result = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(result, 0, value);
    return result;
}

static lean_obj_res raw_sys_error(int error_number) {
    return lean_io_result_mk_ok(raw_except_error(error_number));
}

static lean_obj_res raw_sys_ok(lean_obj_arg value) {
    return lean_io_result_mk_ok(raw_except_ok(value));
}

static lean_obj_res raw_sys_ok_unit(void) {
    return raw_sys_ok(lean_box(0));
}

static lean_obj_res raw_sys_ok_uint32_pair(uint32_t first, uint32_t second) {
    lean_object *pair = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pair, 0, lean_box_uint32(first));
    lean_ctor_set(pair, 1, lean_box_uint32(second));
    return raw_sys_ok(pair);
}

static lean_obj_res raw_sys_ok_uint64_pair(uint64_t first, uint64_t second) {
    lean_object *pair = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pair, 0, lean_box_uint64(first));
    lean_ctor_set(pair, 1, lean_box_uint64(second));
    return raw_sys_ok(pair);
}

static lean_obj_res raw_status(int status) {
    return status == 0 ? raw_sys_ok_unit() : raw_sys_error(status);
}

static uint64_t raw_timespec_nanoseconds(struct timespec value) {
    return (uint64_t)value.tv_sec * UINT64_C(1000000000) + (uint64_t)value.tv_nsec;
}

static lean_obj_res raw_stat_result(const struct stat *information) {
#ifdef __APPLE__
    struct timespec modified = information->st_mtimespec;
    struct timespec changed = information->st_ctimespec;
#else
    struct timespec modified = information->st_mtim;
    struct timespec changed = information->st_ctim;
#endif
    lean_object *fields = lean_alloc_array(9, 9);
    lean_array_set_core(fields, 0, lean_box_uint64((uint64_t)information->st_mode));
    lean_array_set_core(fields, 1, lean_box_uint64((uint64_t)information->st_uid));
    lean_array_set_core(fields, 2, lean_box_uint64((uint64_t)information->st_nlink));
    lean_array_set_core(fields, 3, lean_box_uint64((uint64_t)information->st_size));
    lean_array_set_core(fields, 4, lean_box_uint64((uint64_t)information->st_dev));
    lean_array_set_core(fields, 5, lean_box_uint64((uint64_t)information->st_ino));
    lean_array_set_core(fields, 6, lean_box_uint64((uint64_t)information->st_gid));
    lean_array_set_core(fields, 7, lean_box_uint64(raw_timespec_nanoseconds(modified)));
    lean_array_set_core(fields, 8, lean_box_uint64(raw_timespec_nanoseconds(changed)));
    return raw_sys_ok(fields);
}

LEAN_EXPORT lean_obj_res lean_process_guard_program_name_raw(void) {
#ifdef __APPLE__
    char ***arguments = _NSGetArgv();
    const char *program =
        arguments != NULL && *arguments != NULL && (*arguments)[0] != NULL
            ? (*arguments)[0]
            : "process_guard";
    return lean_io_result_mk_ok(lean_mk_string(program));
#elif defined(__linux__)
    /*
     * Lean's main receives argv without argv[0]. Read Linux's NUL-framed
     * process argument vector when the libc does not expose it directly.
     */
#ifdef __GLIBC__
    if (program_invocation_name != NULL) {
        return lean_io_result_mk_ok(lean_mk_string(program_invocation_name));
    }
#endif
    FILE *arguments = fopen("/proc/self/cmdline", "rb");
    if (arguments == NULL) {
        return lean_io_result_mk_ok(lean_mk_string("process_guard"));
    }
    char *program = NULL;
    size_t capacity = 0;
    ssize_t length = getdelim(&program, &capacity, '\0', arguments);
    (void)fclose(arguments);
    lean_object *result = lean_mk_string(
        length >= 1 && program != NULL ? program : "process_guard");
    free(program);
    return lean_io_result_mk_ok(result);
#else
    return lean_io_result_mk_ok(lean_mk_string("process_guard"));
#endif
}

LEAN_EXPORT lean_obj_res lean_process_guard_strerror_raw(uint32_t error) {
    return lean_mk_string(strerror((int32_t)error));
}

LEAN_EXPORT lean_obj_res lean_process_guard_umask_raw(uint32_t mode) {
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)umask((mode_t)mode)));
}

LEAN_EXPORT lean_obj_res lean_process_guard_getrlimit_raw(uint32_t resource) {
    struct rlimit limit;
    int result = getrlimit((int)resource, &limit);
    return result == -1
        ? raw_sys_error(errno)
        : raw_sys_ok_uint64_pair(
            (uint64_t)limit.rlim_cur,
            (uint64_t)limit.rlim_max
        );
}

LEAN_EXPORT lean_obj_res lean_process_guard_setrlimit_raw(
    uint32_t resource,
    uint64_t soft,
    uint64_t hard
) {
    struct rlimit limit = {
        .rlim_cur = (rlim_t)soft,
        .rlim_max = (rlim_t)hard,
    };
    int result = setrlimit((int)resource, &limit);
    return result == -1 ? raw_sys_error(errno) : raw_sys_ok_unit();
}

LEAN_EXPORT lean_obj_res lean_process_guard_getpgrp_raw(void) {
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)getpgrp()));
}

LEAN_EXPORT lean_obj_res lean_process_guard_getsid_raw(uint32_t pid) {
    pid_t result = getsid((pid_t)pid);
    return result == (pid_t)-1
        ? raw_sys_error(errno)
        : raw_sys_ok(lean_box_uint32((uint32_t)result));
}

LEAN_EXPORT lean_obj_res lean_process_guard_setsid_raw(void) {
    pid_t result = setsid();
    return result == (pid_t)-1
        ? raw_sys_error(errno)
        : raw_sys_ok(lean_box_uint32((uint32_t)result));
}

LEAN_EXPORT lean_obj_res lean_process_guard_setpgid_raw(uint32_t pid, uint32_t group) {
    int result = setpgid((pid_t)pid, (pid_t)group);
    return result == -1 ? raw_sys_error(errno) : raw_sys_ok_unit();
}

LEAN_EXPORT lean_obj_res lean_process_guard_getpgid_raw(uint32_t pid) {
    pid_t result = getpgid((pid_t)pid);
    return result == (pid_t)-1
        ? raw_sys_error(errno)
        : raw_sys_ok(lean_box_uint32((uint32_t)result));
}

LEAN_EXPORT lean_obj_res lean_process_guard_kill_raw(uint32_t target, uint32_t signal) {
    int result = kill((pid_t)(int32_t)target, (int)(int32_t)signal);
    return result == -1 ? raw_sys_error(errno) : raw_sys_ok_unit();
}

LEAN_EXPORT lean_obj_res lean_process_guard_signal_default_raw(uint32_t signal) {
    struct sigaction action;
    memset(&action, 0, sizeof(action));
    action.sa_handler = SIG_DFL;
    if (sigemptyset(&action.sa_mask) == -1) {
        return raw_sys_error(errno);
    }
    int result = sigaction((int)(int32_t)signal, &action, NULL);
    return result == -1 ? raw_sys_error(errno) : raw_sys_ok_unit();
}

/*
 * Keep pidfd policy in Lean.  These adapters perform exactly one Linux
 * syscall and deliberately return ENOTSUP when the platform headers cannot
 * name it.  There is no kill(2) fallback: a caller on a kernel predating the
 * process-group pidfd scope must fail closed.
 */
LEAN_EXPORT lean_obj_res lean_process_guard_pidfd_open_raw(
    uint32_t pid,
    uint32_t flags
) {
#if defined(__linux__) && defined(SYS_pidfd_open)
    long result = syscall(SYS_pidfd_open, (pid_t)pid, (unsigned int)flags);
    return result == -1
        ? raw_sys_error(errno)
        : raw_sys_ok(lean_box_uint32((uint32_t)result));
#else
    (void)pid;
    (void)flags;
    return raw_sys_error(ENOTSUP);
#endif
}

LEAN_EXPORT lean_obj_res lean_process_guard_pidfd_send_signal_raw(
    uint32_t descriptor,
    uint32_t signal,
    uint32_t flags
) {
#if defined(__linux__) && defined(SYS_pidfd_send_signal)
    long result = syscall(
        SYS_pidfd_send_signal,
        (int32_t)descriptor,
        (int)(int32_t)signal,
        NULL,
        (unsigned int)flags
    );
    return result == -1 ? raw_sys_error(errno) : raw_sys_ok_unit();
#else
    (void)descriptor;
    (void)signal;
    (void)flags;
    return raw_sys_error(ENOTSUP);
#endif
}

/* WNOWAIT keeps a child PID reserved until the supervisor has sent its last signal. */
LEAN_EXPORT lean_obj_res lean_process_guard_observe_child_exit_raw(uint32_t pid) {
    siginfo_t information;
    memset(&information, 0, sizeof(information));
    int result = waitid(P_PID, (id_t)pid, &information, WEXITED | WNOWAIT);
    return result == -1 ? raw_sys_error(errno) : raw_sys_ok_unit();
}

LEAN_EXPORT lean_obj_res lean_process_guard_close_raw(uint32_t descriptor) {
    int result = close((int32_t)descriptor);
    return result == -1 ? raw_sys_error(errno) : raw_sys_ok_unit();
}

LEAN_EXPORT lean_obj_res lean_process_guard_lseek_raw(
    uint32_t descriptor,
    uint64_t offset,
    uint32_t whence
) {
    off_t result = lseek(
        (int32_t)descriptor,
        (off_t)(int64_t)offset,
        (int)(int32_t)whence
    );
    return result == (off_t)-1
        ? raw_sys_error(errno)
        : raw_sys_ok(lean_box_uint64((uint64_t)(int64_t)result));
}

LEAN_EXPORT lean_obj_res lean_process_guard_ftruncate_raw(
    uint32_t descriptor,
    uint64_t length
) {
    int result = ftruncate((int32_t)descriptor, (off_t)length);
    return result == -1 ? raw_sys_error(errno) : raw_sys_ok_unit();
}

LEAN_EXPORT lean_obj_res lean_process_guard_read_raw(
    uint32_t descriptor,
    uint32_t maximum_bytes
) {
    size_t capacity = (size_t)maximum_bytes;
    lean_object *bytes = lean_alloc_sarray(1, capacity, capacity);
    ssize_t result = read((int32_t)descriptor, lean_sarray_cptr(bytes), capacity);
    if (result == -1) {
        int error_number = errno;
        lean_dec(bytes);
        return raw_sys_error(error_number);
    }
    lean_sarray_set_size(bytes, (size_t)result);
    return raw_sys_ok(bytes);
}

/*
 * Lean's Handle.read is implemented with buffered fread(3), which may keep
 * reading a live pipe until the requested count is full.  Managed interactive
 * children need one read(2) result as soon as it is available.  The Handle is
 * borrowed, and no buffered Handle operation is mixed with this adapter.
 */
LEAN_EXPORT lean_obj_res lean_process_guard_handle_read_some_raw(
    b_lean_obj_arg handle,
    uint32_t maximum_bytes
) {
    FILE *stream = (FILE *)lean_get_external_data(handle);
    int descriptor = fileno(stream);
    if (descriptor == -1) {
        return raw_sys_error(errno);
    }
    size_t capacity = (size_t)maximum_bytes;
    lean_object *bytes = lean_alloc_sarray(1, capacity, capacity);
    ssize_t result = read(descriptor, lean_sarray_cptr(bytes), capacity);
    if (result == -1) {
        int error_number = errno;
        lean_dec(bytes);
        return raw_sys_error(error_number);
    }
    lean_sarray_set_size(bytes, (size_t)result);
    return raw_sys_ok(bytes);
}

/* Replace the descriptor owned by the borrowed FILE in one operation. */
/* No buffered FILE operation may race this borrowed descriptor duplication. */
LEAN_EXPORT lean_obj_res lean_process_guard_handle_duplicate_raw(b_lean_obj_arg handle) {
    FILE *stream = (FILE *)lean_get_external_data(handle);
    int descriptor = fileno(stream);
    if (descriptor == -1) {
        return raw_sys_error(errno);
    }
    int result = fcntl(descriptor, F_DUPFD_CLOEXEC, 0);
    return result == -1
        ? raw_sys_error(errno)
        : raw_sys_ok(lean_box_uint32((uint32_t)result));
}

LEAN_EXPORT lean_obj_res lean_process_guard_handle_dup_raw(
    b_lean_obj_arg handle,
    uint32_t replacement
) {
    FILE *stream = (FILE *)lean_get_external_data(handle);
    int descriptor = fileno(stream);
    if (descriptor == -1) {
        return raw_sys_error(errno);
    }
#ifdef __linux__
    int result = dup3((int32_t)replacement, descriptor, O_CLOEXEC);
#else
    int result = dup2((int32_t)replacement, descriptor);
#endif
    return result == -1
        ? raw_sys_error(errno)
        : raw_sys_ok(lean_box_uint32((uint32_t)result));
}

LEAN_EXPORT lean_obj_res lean_process_guard_write_raw(
    uint32_t descriptor,
    b_lean_obj_arg bytes,
    size_t offset,
    size_t count
) {
    size_t size = lean_sarray_size(bytes);
    if (offset > size || count > size - offset) {
        return raw_sys_error(EINVAL);
    }
    ssize_t result = write(
        (int32_t)descriptor,
        lean_sarray_cptr(bytes) + offset,
        count
    );
    return result == -1
        ? raw_sys_error(errno)
        : raw_sys_ok(lean_box_usize((size_t)result));
}

LEAN_EXPORT lean_obj_res lean_process_guard_fsync_raw(uint32_t descriptor) {
    int result = fsync((int32_t)descriptor);
    return result == -1 ? raw_sys_error(errno) : raw_sys_ok_unit();
}

LEAN_EXPORT lean_obj_res lean_process_guard_fchmod_raw(uint32_t descriptor, uint32_t mode) {
    int result = fchmod((int32_t)descriptor, (mode_t)mode);
    return result == -1 ? raw_sys_error(errno) : raw_sys_ok_unit();
}

LEAN_EXPORT lean_obj_res lean_process_guard_flock_raw(uint32_t descriptor, uint32_t operation) {
    int result = flock((int32_t)descriptor, (int)(int32_t)operation);
    return result == -1 ? raw_sys_error(errno) : raw_sys_ok_unit();
}

LEAN_EXPORT lean_obj_res lean_process_guard_open_raw(
    b_lean_obj_arg path,
    uint32_t flags,
    uint32_t mode
) {
    int result = open(
        lean_string_cstr(path),
        (int)(int32_t)flags,
        (mode_t)mode
    );
    return result == -1
        ? raw_sys_error(errno)
        : raw_sys_ok(lean_box_uint32((uint32_t)result));
}

LEAN_EXPORT lean_obj_res lean_process_guard_access_raw(
    b_lean_obj_arg path,
    uint32_t mode
) {
    int result = access(lean_string_cstr(path), (int)(int32_t)mode);
    return result == -1 ? raw_sys_error(errno) : raw_sys_ok_unit();
}

/* The kernel must never scan beyond a borrowed byte path. */
static int terminated_path(b_lean_obj_arg bytes) {
    size_t size = lean_sarray_size(bytes);
    return size != 0 && lean_sarray_cptr(bytes)[size - 1] == 0;
}

LEAN_EXPORT lean_obj_res lean_process_guard_openat_raw(
    uint32_t directory,
    b_lean_obj_arg name,
    uint32_t flags,
    uint32_t mode
) {
    if (!terminated_path(name)) {
        return raw_sys_error(EINVAL);
    }
    int result = openat(
        (int32_t)directory,
        (const char *)lean_sarray_cptr(name),
        (int)(int32_t)flags,
        (mode_t)mode
    );
    return result == -1
        ? raw_sys_error(errno)
        : raw_sys_ok(lean_box_uint32((uint32_t)result));
}

LEAN_EXPORT lean_obj_res lean_process_guard_mkdirat_raw(
    uint32_t directory,
    b_lean_obj_arg name,
    uint32_t mode
) {
    if (!terminated_path(name)) {
        return raw_sys_error(EINVAL);
    }
    int result = mkdirat(
        (int32_t)directory,
        (const char *)lean_sarray_cptr(name),
        (mode_t)mode
    );
    return result == -1 ? raw_sys_error(errno) : raw_sys_ok_unit();
}

LEAN_EXPORT lean_obj_res lean_process_guard_fstat_raw(uint32_t descriptor) {
    struct stat information;
    int result = fstat((int32_t)descriptor, &information);
    return result == -1 ? raw_sys_error(errno) : raw_stat_result(&information);
}

LEAN_EXPORT lean_obj_res lean_process_guard_fstatat_raw(
    uint32_t directory,
    b_lean_obj_arg name,
    uint32_t flags
) {
    if (!terminated_path(name)) {
        return raw_sys_error(EINVAL);
    }
    struct stat information;
    int result = fstatat(
        (int32_t)directory,
        (const char *)lean_sarray_cptr(name),
        &information,
        (int)(int32_t)flags
    );
    return result == -1 ? raw_sys_error(errno) : raw_stat_result(&information);
}

LEAN_EXPORT lean_obj_res lean_process_guard_lstat_raw(b_lean_obj_arg path) {
    struct stat information;
    int result = lstat(lean_string_cstr(path), &information);
    return result == -1 ? raw_sys_error(errno) : raw_stat_result(&information);
}

LEAN_EXPORT lean_obj_res lean_process_guard_readlink_raw(
    b_lean_obj_arg path,
    uint32_t maximum_bytes
) {
    size_t capacity = (size_t)maximum_bytes;
    lean_object *bytes = lean_alloc_sarray(1, capacity, capacity);
    ssize_t result = readlink(
        lean_string_cstr(path),
        (char *)lean_sarray_cptr(bytes),
        capacity
    );
    if (result == -1) {
        int error_number = errno;
        lean_dec(bytes);
        return raw_sys_error(error_number);
    }
    lean_sarray_set_size(bytes, (size_t)result);
    return raw_sys_ok(bytes);
}

LEAN_EXPORT lean_obj_res lean_process_guard_random_bytes_raw(uint32_t maximum_bytes) {
    size_t capacity = (size_t)maximum_bytes;
    lean_object *bytes = lean_alloc_sarray(1, capacity, capacity);
#ifdef __APPLE__
    int result = getentropy(lean_sarray_cptr(bytes), capacity);
    if (result == -1) {
        int error_number = errno;
        lean_dec(bytes);
        return raw_sys_error(error_number);
    }
    return raw_sys_ok(bytes);
#else
    ssize_t result = getrandom(lean_sarray_cptr(bytes), capacity, 0);
    if (result == -1) {
        int error_number = errno;
        lean_dec(bytes);
        return raw_sys_error(error_number);
    }
    lean_sarray_set_size(bytes, (size_t)result);
    return raw_sys_ok(bytes);
#endif
}

LEAN_EXPORT lean_obj_res lean_process_guard_geteuid_raw(void) {
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)geteuid()));
}

LEAN_EXPORT lean_obj_res lean_process_guard_unlink_raw(b_lean_obj_arg path) {
    int result = unlink(lean_string_cstr(path));
    return result == -1 ? raw_sys_error(errno) : raw_sys_ok_unit();
}

LEAN_EXPORT lean_obj_res lean_process_guard_unlinkat_raw(
    uint32_t directory,
    b_lean_obj_arg name,
    uint32_t flags
) {
    if (!terminated_path(name)) {
        return raw_sys_error(EINVAL);
    }
    int result = unlinkat(
        (int32_t)directory,
        (const char *)lean_sarray_cptr(name),
        (int)(int32_t)flags
    );
    return result == -1 ? raw_sys_error(errno) : raw_sys_ok_unit();
}

LEAN_EXPORT lean_obj_res lean_process_guard_renameat_raw(
    uint32_t old_directory,
    b_lean_obj_arg old_name,
    uint32_t new_directory,
    b_lean_obj_arg new_name
) {
    if (!terminated_path(old_name) || !terminated_path(new_name)) {
        return raw_sys_error(EINVAL);
    }
    int result = renameat(
        (int32_t)old_directory,
        (const char *)lean_sarray_cptr(old_name),
        (int32_t)new_directory,
        (const char *)lean_sarray_cptr(new_name)
    );
    return result == -1 ? raw_sys_error(errno) : raw_sys_ok_unit();
}

LEAN_EXPORT lean_obj_res lean_process_guard_linkat_raw(
    uint32_t old_directory,
    b_lean_obj_arg old_name,
    uint32_t new_directory,
    b_lean_obj_arg new_name,
    uint32_t flags
) {
    if (!terminated_path(old_name) || !terminated_path(new_name)) {
        return raw_sys_error(EINVAL);
    }
    int result = linkat(
        (int32_t)old_directory,
        (const char *)lean_sarray_cptr(old_name),
        (int32_t)new_directory,
        (const char *)lean_sarray_cptr(new_name),
        (int)(int32_t)flags
    );
    return result == -1 ? raw_sys_error(errno) : raw_sys_ok_unit();
}

/*
 * Every use borrows the external object, so its finalizer cannot run until
 * all calls return. Aliases can still be used on different Lean tasks: lock
 * through each operation (including copying a dirent), and consume the
 * resource exactly once even if the native close reports an error.
 */
enum handle_kind { CLOSED, DIRECTORY, FILE_ACTIONS, ATTRIBUTES, SIGNAL_SET };

struct native_handle {
    pthread_mutex_t mutex;
    enum handle_kind kind;
    union {
        DIR *directory;
        posix_spawn_file_actions_t actions;
        posix_spawnattr_t attributes;
        sigset_t signals;
    };
};

static int destroy_resource(struct native_handle *handle) {
    int status = 0;
    switch (handle->kind) {
        case DIRECTORY:
            if (closedir(handle->directory) == -1) {
                status = errno;
            }
            break;
        case FILE_ACTIONS:
            status = posix_spawn_file_actions_destroy(&handle->actions);
            break;
        case ATTRIBUTES:
            status = posix_spawnattr_destroy(&handle->attributes);
            break;
        case SIGNAL_SET:
        case CLOSED:
            break;
    }
    handle->kind = CLOSED;
    return status;
}

static void finalize_handle(void *data) {
    struct native_handle *handle = data;
    (void)destroy_resource(handle);
    pthread_mutex_destroy(&handle->mutex);
    free(handle);
}

static void visit_handle(void *data, b_lean_obj_arg visitor) {
    /* The payload contains no Lean references. */
    (void)data;
    (void)visitor;
}

static lean_external_class *handle_class;
static pthread_once_t handle_once = PTHREAD_ONCE_INIT;

static void register_handle_class(void) {
    handle_class = lean_register_external_class(finalize_handle, visit_handle);
}

static struct native_handle *new_handle(void) {
    struct native_handle *handle = calloc(1, sizeof(*handle));
    if (handle == NULL) {
        return NULL;
    }
    int status = pthread_mutex_init(&handle->mutex, NULL);
    if (status != 0) {
        free(handle);
        errno = status;
        return NULL;
    }
    return handle;
}

static lean_obj_res wrap_handle(
    struct native_handle *handle, enum handle_kind kind, int status
) {
    if (status != 0) {
        finalize_handle(handle); /* still CLOSED */
        return raw_sys_error(status);
    }
    handle->kind = kind;
    pthread_once(&handle_once, register_handle_class);
    return raw_sys_ok(lean_alloc_external(handle_class, handle));
}

/* A call borrowing two objects locks FILE_ACTIONS before ATTRIBUTES before SIGNAL_SET. */
static struct native_handle *lock_handle(b_lean_obj_arg object, enum handle_kind kind) {
    if (lean_is_scalar(object) || !lean_is_external(object) ||
        lean_get_external_class(object) != handle_class) {
        return NULL;
    }
    struct native_handle *handle = lean_get_external_data(object);
    if (pthread_mutex_lock(&handle->mutex) != 0) {
        return NULL;
    }
    if (handle->kind != kind) {
        pthread_mutex_unlock(&handle->mutex);
        return NULL;
    }
    return handle;
}

static lean_obj_res unlock_status(struct native_handle *handle, int status) {
    pthread_mutex_unlock(&handle->mutex);
    return raw_status(status);
}

static lean_obj_res close_handle(b_lean_obj_arg object, enum handle_kind kind) {
    struct native_handle *handle = lock_handle(object, kind);
    if (handle == NULL) {
        return raw_sys_error(EINVAL);
    }
    return unlock_status(handle, destroy_resource(handle));
}

LEAN_EXPORT lean_obj_res lean_process_guard_fdopendir_raw(uint32_t descriptor) {
    struct native_handle *handle = new_handle();
    if (handle == NULL) {
        return raw_sys_error(errno);
    }
    handle->directory = fdopendir((int32_t)descriptor);
    return wrap_handle(handle, DIRECTORY, handle->directory == NULL ? errno : 0);
}

LEAN_EXPORT lean_obj_res lean_process_guard_readdir_raw(b_lean_obj_arg directory) {
    struct native_handle *handle = lock_handle(directory, DIRECTORY);
    if (handle == NULL) {
        return raw_sys_error(EINVAL);
    }
    errno = 0;
    struct dirent *entry = readdir(handle->directory);
    if (entry == NULL) {
        int status = errno;
        pthread_mutex_unlock(&handle->mutex);
        return status == 0 ? raw_sys_ok(lean_box(0)) : raw_sys_error(status);
    }
    size_t length = strlen(entry->d_name);
    lean_object *bytes = lean_alloc_sarray(1, length, length);
    memcpy(lean_sarray_cptr(bytes), entry->d_name, length);
    pthread_mutex_unlock(&handle->mutex);
    lean_object *some = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(some, 0, bytes);
    return raw_sys_ok(some);
}

LEAN_EXPORT lean_obj_res lean_process_guard_closedir_raw(b_lean_obj_arg directory) {
    return close_handle(directory, DIRECTORY);
}

LEAN_EXPORT lean_obj_res lean_process_guard_socketpair_raw(
    uint32_t domain,
    uint32_t type,
    uint32_t protocol
) {
    int descriptors[2];
    int result = socketpair(
        (int)(int32_t)domain,
        (int)(int32_t)type,
        (int)(int32_t)protocol,
        descriptors
    );
    if (result == -1) {
        return raw_sys_error(errno);
    }
    return raw_sys_ok_uint32_pair(
        (uint32_t)descriptors[0],
        (uint32_t)descriptors[1]
    );
}

LEAN_EXPORT lean_obj_res lean_process_guard_fcntl_raw(
    uint32_t descriptor,
    uint32_t command,
    uint32_t argument
) {
    /* Other commands may interpret the variadic argument as a pointer. */
    if (command != F_GETFD && command != F_SETFD &&
        command != F_GETFL && command != F_SETFL && command != F_DUPFD_CLOEXEC) {
        return raw_sys_error(EINVAL);
    }
    int result = fcntl(
        (int32_t)descriptor,
        (int)(int32_t)command,
        (int)(int32_t)argument
    );
    return result == -1
        ? raw_sys_error(errno)
        : raw_sys_ok(lean_box_uint32((uint32_t)result));
}

LEAN_EXPORT lean_obj_res lean_process_guard_setsockopt_timeval_raw(
    uint32_t descriptor,
    uint32_t level,
    uint32_t option,
    uint64_t seconds,
    uint32_t microseconds
) {
    /* The option selects the payload type. Only accept timeval options. */
    if (level != SOL_SOCKET || (option != SO_RCVTIMEO && option != SO_SNDTIMEO)) {
        return raw_sys_error(EINVAL);
    }
    struct timeval value = {
        .tv_sec = (time_t)(int64_t)seconds,
        .tv_usec = (suseconds_t)(int32_t)microseconds,
    };
    int result = setsockopt(
        (int32_t)descriptor,
        (int)(int32_t)level,
        (int)(int32_t)option,
        &value,
        sizeof(value)
    );
    return result == -1 ? raw_sys_error(errno) : raw_sys_ok_unit();
}

LEAN_EXPORT lean_obj_res lean_process_guard_poll_raw(
    uint32_t descriptor,
    uint32_t events,
    uint32_t timeout_milliseconds
) {
    struct pollfd item = {
        .fd = (int32_t)descriptor,
        .events = (short)(int32_t)events,
        .revents = 0,
    };
    int result = poll(&item, 1, (int)(int32_t)timeout_milliseconds);
    return result == -1
        ? raw_sys_error(errno)
        : raw_sys_ok(lean_box_uint32((uint32_t)(uint16_t)item.revents));
}

LEAN_EXPORT lean_obj_res lean_process_guard_waitpid_raw(uint32_t pid, uint32_t options) {
    int status = 0;
    pid_t result = waitpid(
        (pid_t)(int32_t)pid,
        &status,
        (int)(int32_t)options
    );
    if (result == (pid_t)-1) {
        return raw_sys_error(errno);
    }
    return raw_sys_ok_uint32_pair((uint32_t)result, (uint32_t)status);
}

LEAN_EXPORT uint8_t lean_process_guard_wait_status_terminated_raw(uint32_t status) {
    int wait_status = (int)status;
    return WIFEXITED(wait_status) || WIFSIGNALED(wait_status);
}

LEAN_EXPORT lean_obj_res lean_process_guard_spawn_file_actions_init(void) {
    struct native_handle *handle = new_handle();
    if (handle == NULL) {
        return raw_sys_error(errno);
    }
    return wrap_handle(handle, FILE_ACTIONS, posix_spawn_file_actions_init(&handle->actions));
}

LEAN_EXPORT lean_obj_res lean_process_guard_spawn_file_actions_addclose(
    b_lean_obj_arg actions,
    uint32_t descriptor
) {
    struct native_handle *handle = lock_handle(actions, FILE_ACTIONS);
    if (handle == NULL) {
        return raw_sys_error(EINVAL);
    }
    return unlock_status(handle, posix_spawn_file_actions_addclose(
        &handle->actions, (int32_t)descriptor
    ));
}

LEAN_EXPORT lean_obj_res lean_process_guard_spawn_file_actions_adddup2(
    b_lean_obj_arg actions,
    uint32_t descriptor,
    uint32_t new_descriptor
) {
    struct native_handle *handle = lock_handle(actions, FILE_ACTIONS);
    if (handle == NULL) {
        return raw_sys_error(EINVAL);
    }
    return unlock_status(handle, posix_spawn_file_actions_adddup2(
        &handle->actions, (int32_t)descriptor, (int32_t)new_descriptor
    ));
}

LEAN_EXPORT lean_obj_res lean_process_guard_spawn_file_actions_destroy(b_lean_obj_arg actions) {
    return close_handle(actions, FILE_ACTIONS);
}

LEAN_EXPORT lean_obj_res lean_process_guard_spawn_attributes_init(void) {
    struct native_handle *handle = new_handle();
    if (handle == NULL) {
        return raw_sys_error(errno);
    }
    return wrap_handle(handle, ATTRIBUTES, posix_spawnattr_init(&handle->attributes));
}

LEAN_EXPORT lean_obj_res lean_process_guard_spawn_attributes_setpgroup(
    b_lean_obj_arg attributes,
    uint32_t group
) {
    struct native_handle *handle = lock_handle(attributes, ATTRIBUTES);
    if (handle == NULL) {
        return raw_sys_error(EINVAL);
    }
    return unlock_status(handle, posix_spawnattr_setpgroup(&handle->attributes, (pid_t)group));
}

LEAN_EXPORT lean_obj_res lean_process_guard_spawn_attributes_setsigdefault(
    b_lean_obj_arg attributes,
    b_lean_obj_arg signal_set
) {
    struct native_handle *handle = lock_handle(attributes, ATTRIBUTES);
    if (handle == NULL) {
        return raw_sys_error(EINVAL);
    }
    struct native_handle *signals = lock_handle(signal_set, SIGNAL_SET);
    if (signals == NULL) {
        return unlock_status(handle, EINVAL);
    }
    int status = posix_spawnattr_setsigdefault(&handle->attributes, &signals->signals);
    pthread_mutex_unlock(&signals->mutex);
    return unlock_status(handle, status);
}

LEAN_EXPORT lean_obj_res lean_process_guard_spawn_attributes_setflags(
    b_lean_obj_arg attributes,
    uint32_t flags
) {
    struct native_handle *handle = lock_handle(attributes, ATTRIBUTES);
    if (handle == NULL) {
        return raw_sys_error(EINVAL);
    }
    return unlock_status(handle, posix_spawnattr_setflags(&handle->attributes, (short)flags));
}

LEAN_EXPORT lean_obj_res lean_process_guard_spawn_attributes_destroy(b_lean_obj_arg attributes) {
    return close_handle(attributes, ATTRIBUTES);
}

LEAN_EXPORT lean_obj_res lean_process_guard_signal_set_init(void) {
    struct native_handle *handle = new_handle();
    if (handle == NULL) {
        return raw_sys_error(errno);
    }
    int result = sigemptyset(&handle->signals);
    return wrap_handle(handle, SIGNAL_SET, result == -1 ? errno : 0);
}

LEAN_EXPORT lean_obj_res lean_process_guard_signal_set_empty(b_lean_obj_arg signal_set) {
    struct native_handle *handle = lock_handle(signal_set, SIGNAL_SET);
    if (handle == NULL) {
        return raw_sys_error(EINVAL);
    }
    int result = sigemptyset(&handle->signals);
    return unlock_status(handle, result == -1 ? errno : 0);
}

LEAN_EXPORT lean_obj_res lean_process_guard_signal_set_add(
    b_lean_obj_arg signal_set,
    uint32_t signal
) {
    struct native_handle *handle = lock_handle(signal_set, SIGNAL_SET);
    if (handle == NULL) {
        return raw_sys_error(EINVAL);
    }
    int result = sigaddset(&handle->signals, (int)(int32_t)signal);
    return unlock_status(handle, result == -1 ? errno : 0);
}

LEAN_EXPORT lean_obj_res lean_process_guard_signal_set_destroy(b_lean_obj_arg signal_set) {
    return close_handle(signal_set, SIGNAL_SET);
}

/* Borrow strings only for the duration of the call borrowing the Lean array. */
static char **cstring_vector(b_lean_obj_arg array) {
    size_t count = lean_array_size(array);
    if (count >= SIZE_MAX / sizeof(char *)) {
        errno = EOVERFLOW;
        return NULL;
    }
    char **vector = malloc((count + 1) * sizeof(*vector));
    if (vector != NULL) {
        for (size_t i = 0; i < count; i++) {
            vector[i] = (char *)lean_string_cstr(lean_array_get_core(array, i));
        }
        vector[count] = NULL;
    }
    return vector;
}

LEAN_EXPORT lean_obj_res lean_process_guard_posix_spawnp_raw(
    b_lean_obj_arg file,
    b_lean_obj_arg actions,
    b_lean_obj_arg attributes,
    b_lean_obj_arg arguments,
    b_lean_obj_arg environment
) {
    if (lean_array_size(arguments) == 0) {
        return raw_sys_error(EINVAL);
    }
    struct native_handle *files = lock_handle(actions, FILE_ACTIONS);
    if (files == NULL) {
        return raw_sys_error(EINVAL);
    }
    struct native_handle *attrs = lock_handle(attributes, ATTRIBUTES);
    if (attrs == NULL) {
        return unlock_status(files, EINVAL);
    }
    char **argv = cstring_vector(arguments);
    char **envp = argv == NULL ? NULL : cstring_vector(environment);
    pid_t pid;
    int result = envp == NULL ? errno : posix_spawnp(
        &pid, lean_string_cstr(file), &files->actions, &attrs->attributes, argv, envp
    );
    free(envp);
    free(argv);
    pthread_mutex_unlock(&attrs->mutex);
    pthread_mutex_unlock(&files->mutex);
    return result == 0
        ? raw_sys_ok(lean_box_uint32((uint32_t)pid))
        : raw_sys_error(result);
}

LEAN_EXPORT lean_obj_res lean_process_guard_execvp_raw(
    b_lean_obj_arg file,
    b_lean_obj_arg arguments
) {
    if (lean_array_size(arguments) == 0) {
        return raw_sys_error(EINVAL);
    }
    char **argv = cstring_vector(arguments);
    if (argv == NULL) {
        return raw_sys_error(errno);
    }
    execvp(lean_string_cstr(file), argv);
    int status = errno;
    free(argv);
    return raw_sys_error(status);
}

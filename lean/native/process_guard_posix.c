#define _GNU_SOURCE
#define _DARWIN_C_SOURCE
#define _POSIX_C_SOURCE 200809L

#include "process_guard_posix.h"

#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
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

static size_t raw_handle(const void *pointer) {
    return (size_t)(uintptr_t)pointer;
}

static void *raw_pointer(size_t handle) {
    return (void *)(uintptr_t)handle;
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

LEAN_EXPORT lean_obj_res lean_process_guard_openat_raw(
    uint32_t directory,
    b_lean_obj_arg name,
    uint32_t flags,
    uint32_t mode
) {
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
    int result = linkat(
        (int32_t)old_directory,
        (const char *)lean_sarray_cptr(old_name),
        (int32_t)new_directory,
        (const char *)lean_sarray_cptr(new_name),
        (int)(int32_t)flags
    );
    return result == -1 ? raw_sys_error(errno) : raw_sys_ok_unit();
}

LEAN_EXPORT lean_obj_res lean_process_guard_fdopendir_raw(uint32_t descriptor) {
    DIR *result = fdopendir((int32_t)descriptor);
    return result == NULL
        ? raw_sys_error(errno)
        : raw_sys_ok(lean_box_usize(raw_handle(result)));
}

LEAN_EXPORT lean_obj_res lean_process_guard_readdir_raw(size_t directory) {
    errno = 0;
    struct dirent *entry = readdir((DIR *)raw_pointer(directory));
    if (entry == NULL) {
        return errno == 0
            ? raw_sys_ok(lean_box(0))
            : raw_sys_error(errno);
    }
    size_t length = strlen(entry->d_name);
    lean_object *bytes = lean_alloc_sarray(1, length, length);
    memcpy(lean_sarray_cptr(bytes), entry->d_name, length);
    lean_object *some = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(some, 0, bytes);
    return raw_sys_ok(some);
}

LEAN_EXPORT lean_obj_res lean_process_guard_closedir_raw(size_t directory) {
    int result = closedir((DIR *)raw_pointer(directory));
    return result == -1 ? raw_sys_error(errno) : raw_sys_ok_unit();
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
    return WIFEXITED((int)status) || WIFSIGNALED((int)status);
}

LEAN_EXPORT lean_obj_res lean_process_guard_cstring_vector_alloc(size_t count) {
    char **vector = calloc(count + 1, sizeof(char *));
    return vector == NULL
        ? raw_sys_error(errno)
        : raw_sys_ok(lean_box_usize(raw_handle(vector)));
}

LEAN_EXPORT lean_obj_res lean_process_guard_cstring_vector_set(
    size_t vector,
    size_t index,
    b_lean_obj_arg value
) {
    ((char **)raw_pointer(vector))[index] = (char *)lean_string_cstr(value);
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res lean_process_guard_native_free(size_t handle) {
    free(raw_pointer(handle));
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res lean_process_guard_spawn_file_actions_init(void) {
    posix_spawn_file_actions_t *actions = malloc(sizeof(*actions));
    if (actions == NULL) {
        return raw_sys_error(errno);
    }
    int result = posix_spawn_file_actions_init(actions);
    if (result != 0) {
        free(actions);
        return raw_sys_error(result);
    }
    return raw_sys_ok(lean_box_usize(raw_handle(actions)));
}

LEAN_EXPORT lean_obj_res lean_process_guard_spawn_file_actions_addclose(
    size_t actions,
    uint32_t descriptor
) {
    return raw_status(posix_spawn_file_actions_addclose(
        (posix_spawn_file_actions_t *)raw_pointer(actions),
        (int32_t)descriptor
    ));
}

LEAN_EXPORT lean_obj_res lean_process_guard_spawn_file_actions_adddup2(
    size_t actions,
    uint32_t descriptor,
    uint32_t new_descriptor
) {
    return raw_status(posix_spawn_file_actions_adddup2(
        (posix_spawn_file_actions_t *)raw_pointer(actions),
        (int32_t)descriptor,
        (int32_t)new_descriptor
    ));
}

LEAN_EXPORT lean_obj_res lean_process_guard_spawn_file_actions_destroy(size_t actions) {
    posix_spawn_file_actions_t *pointer =
        (posix_spawn_file_actions_t *)raw_pointer(actions);
    int result = posix_spawn_file_actions_destroy(pointer);
    free(pointer);
    return raw_status(result);
}

LEAN_EXPORT lean_obj_res lean_process_guard_spawn_attributes_init(void) {
    posix_spawnattr_t *attributes = malloc(sizeof(*attributes));
    if (attributes == NULL) {
        return raw_sys_error(errno);
    }
    int result = posix_spawnattr_init(attributes);
    if (result != 0) {
        free(attributes);
        return raw_sys_error(result);
    }
    return raw_sys_ok(lean_box_usize(raw_handle(attributes)));
}

LEAN_EXPORT lean_obj_res lean_process_guard_spawn_attributes_setpgroup(
    size_t attributes,
    uint32_t group
) {
    return raw_status(posix_spawnattr_setpgroup(
        (posix_spawnattr_t *)raw_pointer(attributes),
        (pid_t)group
    ));
}

LEAN_EXPORT lean_obj_res lean_process_guard_spawn_attributes_setsigdefault(
    size_t attributes,
    size_t signal_set
) {
    return raw_status(posix_spawnattr_setsigdefault(
        (posix_spawnattr_t *)raw_pointer(attributes),
        (const sigset_t *)raw_pointer(signal_set)
    ));
}

LEAN_EXPORT lean_obj_res lean_process_guard_spawn_attributes_setflags(
    size_t attributes,
    uint32_t flags
) {
    return raw_status(posix_spawnattr_setflags(
        (posix_spawnattr_t *)raw_pointer(attributes),
        (short)flags
    ));
}

LEAN_EXPORT lean_obj_res lean_process_guard_spawn_attributes_destroy(size_t attributes) {
    posix_spawnattr_t *pointer = (posix_spawnattr_t *)raw_pointer(attributes);
    int result = posix_spawnattr_destroy(pointer);
    free(pointer);
    return raw_status(result);
}

LEAN_EXPORT lean_obj_res lean_process_guard_signal_set_init(void) {
    sigset_t *signal_set = calloc(1, sizeof(*signal_set));
    return signal_set == NULL
        ? raw_sys_error(errno)
        : raw_sys_ok(lean_box_usize(raw_handle(signal_set)));
}

LEAN_EXPORT lean_obj_res lean_process_guard_signal_set_empty(size_t signal_set) {
    int result = sigemptyset((sigset_t *)raw_pointer(signal_set));
    return result == -1 ? raw_sys_error(errno) : raw_sys_ok_unit();
}

LEAN_EXPORT lean_obj_res lean_process_guard_signal_set_add(
    size_t signal_set,
    uint32_t signal
) {
    int result = sigaddset(
        (sigset_t *)raw_pointer(signal_set),
        (int)(int32_t)signal
    );
    return result == -1 ? raw_sys_error(errno) : raw_sys_ok_unit();
}

LEAN_EXPORT lean_obj_res lean_process_guard_posix_spawnp_raw(
    b_lean_obj_arg file,
    size_t actions,
    size_t attributes,
    size_t arguments,
    size_t environment,
    b_lean_obj_arg borrowed_arguments,
    b_lean_obj_arg borrowed_environment
) {
    (void)borrowed_arguments;
    (void)borrowed_environment;
    pid_t pid;
    int result = posix_spawnp(
        &pid,
        lean_string_cstr(file),
        (const posix_spawn_file_actions_t *)raw_pointer(actions),
        (const posix_spawnattr_t *)raw_pointer(attributes),
        (char *const *)raw_pointer(arguments),
        (char *const *)raw_pointer(environment)
    );
    return result == 0
        ? raw_sys_ok(lean_box_uint32((uint32_t)pid))
        : raw_sys_error(result);
}

LEAN_EXPORT lean_obj_res lean_process_guard_execvp_raw(
    b_lean_obj_arg file,
    size_t arguments,
    b_lean_obj_arg borrowed_arguments
) {
    (void)borrowed_arguments;
    char **vector = (char **)raw_pointer(arguments);
    execvp(lean_string_cstr(file), vector);
    return raw_sys_error(errno);
}

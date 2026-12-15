#ifndef LEAN_PROCESS_GUARD_POSIX_H
#define LEAN_PROCESS_GUARD_POSIX_H

#include <lean/lean.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

LEAN_EXPORT uint32_t lean_process_guard_o_nofollow_raw(b_lean_obj_arg unit);
LEAN_EXPORT uint32_t lean_process_guard_o_directory_raw(b_lean_obj_arg unit);
LEAN_EXPORT uint32_t lean_process_guard_o_noctty_raw(b_lean_obj_arg unit);
LEAN_EXPORT uint32_t lean_process_guard_sock_cloexec_raw(b_lean_obj_arg unit);

/* Lean erases IO's world token at an extern call. */
LEAN_EXPORT lean_obj_res lean_process_guard_program_name_raw(void);
LEAN_EXPORT lean_obj_res lean_process_guard_strerror_raw(uint32_t error);
LEAN_EXPORT lean_obj_res lean_process_guard_umask_raw(uint32_t mode);
LEAN_EXPORT lean_obj_res lean_process_guard_getrlimit_raw(uint32_t resource);
LEAN_EXPORT lean_obj_res lean_process_guard_setrlimit_raw(
    uint32_t resource,
    uint64_t soft,
    uint64_t hard
);
LEAN_EXPORT lean_obj_res lean_process_guard_getpgrp_raw(void);
LEAN_EXPORT lean_obj_res lean_process_guard_getsid_raw(uint32_t pid);
LEAN_EXPORT lean_obj_res lean_process_guard_setsid_raw(void);
LEAN_EXPORT lean_obj_res lean_process_guard_setpgid_raw(uint32_t pid, uint32_t group);
LEAN_EXPORT lean_obj_res lean_process_guard_getpgid_raw(uint32_t pid);
LEAN_EXPORT lean_obj_res lean_process_guard_kill_raw(uint32_t target, uint32_t signal);
LEAN_EXPORT lean_obj_res lean_process_guard_signal_default_raw(uint32_t signal);
LEAN_EXPORT lean_obj_res lean_process_guard_pidfd_open_raw(
    uint32_t pid,
    uint32_t flags
);
LEAN_EXPORT lean_obj_res lean_process_guard_pidfd_send_signal_raw(
    uint32_t descriptor,
    uint32_t signal,
    uint32_t flags
);

LEAN_EXPORT lean_obj_res lean_process_guard_close_raw(uint32_t descriptor);
LEAN_EXPORT lean_obj_res lean_process_guard_lseek_raw(
    uint32_t descriptor,
    uint64_t offset,
    uint32_t whence
);
LEAN_EXPORT lean_obj_res lean_process_guard_ftruncate_raw(
    uint32_t descriptor,
    uint64_t length
);
LEAN_EXPORT lean_obj_res lean_process_guard_read_raw(
    uint32_t descriptor,
    uint32_t maximum_bytes
);
LEAN_EXPORT lean_obj_res lean_process_guard_handle_read_some_raw(
    b_lean_obj_arg handle,
    uint32_t maximum_bytes
);
LEAN_EXPORT lean_obj_res lean_process_guard_handle_dup_raw(
    b_lean_obj_arg handle,
    uint32_t replacement
);
LEAN_EXPORT lean_obj_res lean_process_guard_write_raw(
    uint32_t descriptor,
    b_lean_obj_arg bytes,
    size_t offset,
    size_t count
);
LEAN_EXPORT lean_obj_res lean_process_guard_fsync_raw(uint32_t descriptor);
LEAN_EXPORT lean_obj_res lean_process_guard_fchmod_raw(uint32_t descriptor, uint32_t mode);
LEAN_EXPORT lean_obj_res lean_process_guard_flock_raw(uint32_t descriptor, uint32_t operation);

LEAN_EXPORT lean_obj_res lean_process_guard_open_raw(
    b_lean_obj_arg path,
    uint32_t flags,
    uint32_t mode
);
LEAN_EXPORT lean_obj_res lean_process_guard_access_raw(
    b_lean_obj_arg path,
    uint32_t mode
);
LEAN_EXPORT lean_obj_res lean_process_guard_openat_raw(
    uint32_t directory,
    b_lean_obj_arg name,
    uint32_t flags,
    uint32_t mode
);
LEAN_EXPORT lean_obj_res lean_process_guard_mkdirat_raw(
    uint32_t directory,
    b_lean_obj_arg name,
    uint32_t mode
);
LEAN_EXPORT lean_obj_res lean_process_guard_fstat_raw(uint32_t descriptor);
LEAN_EXPORT lean_obj_res lean_process_guard_fstatat_raw(
    uint32_t directory,
    b_lean_obj_arg name,
    uint32_t flags
);
LEAN_EXPORT lean_obj_res lean_process_guard_lstat_raw(b_lean_obj_arg path);
LEAN_EXPORT lean_obj_res lean_process_guard_readlink_raw(
    b_lean_obj_arg path,
    uint32_t maximum_bytes
);
LEAN_EXPORT lean_obj_res lean_process_guard_random_bytes_raw(uint32_t maximum_bytes);
LEAN_EXPORT lean_obj_res lean_process_guard_geteuid_raw(void);
LEAN_EXPORT lean_obj_res lean_process_guard_unlink_raw(b_lean_obj_arg path);
LEAN_EXPORT lean_obj_res lean_process_guard_unlinkat_raw(
    uint32_t directory,
    b_lean_obj_arg name,
    uint32_t flags
);
LEAN_EXPORT lean_obj_res lean_process_guard_renameat_raw(
    uint32_t old_directory,
    b_lean_obj_arg old_name,
    uint32_t new_directory,
    b_lean_obj_arg new_name
);
LEAN_EXPORT lean_obj_res lean_process_guard_linkat_raw(
    uint32_t old_directory,
    b_lean_obj_arg old_name,
    uint32_t new_directory,
    b_lean_obj_arg new_name,
    uint32_t flags
);
LEAN_EXPORT lean_obj_res lean_process_guard_fdopendir_raw(uint32_t descriptor);
LEAN_EXPORT lean_obj_res lean_process_guard_readdir_raw(size_t directory);
LEAN_EXPORT lean_obj_res lean_process_guard_closedir_raw(size_t directory);

LEAN_EXPORT lean_obj_res lean_process_guard_socketpair_raw(
    uint32_t domain,
    uint32_t type,
    uint32_t protocol
);
LEAN_EXPORT lean_obj_res lean_process_guard_fcntl_raw(
    uint32_t descriptor,
    uint32_t command,
    uint32_t argument
);
LEAN_EXPORT lean_obj_res lean_process_guard_setsockopt_timeval_raw(
    uint32_t descriptor,
    uint32_t level,
    uint32_t option,
    uint64_t seconds,
    uint32_t microseconds
);
LEAN_EXPORT lean_obj_res lean_process_guard_poll_raw(
    uint32_t descriptor,
    uint32_t events,
    uint32_t timeout_milliseconds
);
LEAN_EXPORT lean_obj_res lean_process_guard_waitpid_raw(uint32_t pid, uint32_t options);
LEAN_EXPORT uint8_t lean_process_guard_wait_status_terminated_raw(uint32_t status);

LEAN_EXPORT lean_obj_res lean_process_guard_cstring_vector_alloc(size_t count);
LEAN_EXPORT lean_obj_res lean_process_guard_cstring_vector_set(
    size_t vector,
    size_t index,
    b_lean_obj_arg value
);
LEAN_EXPORT lean_obj_res lean_process_guard_native_free(size_t handle);

LEAN_EXPORT lean_obj_res lean_process_guard_spawn_file_actions_init(void);
LEAN_EXPORT lean_obj_res lean_process_guard_spawn_file_actions_addclose(
    size_t actions,
    uint32_t descriptor
);
LEAN_EXPORT lean_obj_res lean_process_guard_spawn_file_actions_adddup2(
    size_t actions,
    uint32_t descriptor,
    uint32_t new_descriptor
);
LEAN_EXPORT lean_obj_res lean_process_guard_spawn_file_actions_destroy(size_t actions);

LEAN_EXPORT lean_obj_res lean_process_guard_spawn_attributes_init(void);
LEAN_EXPORT lean_obj_res lean_process_guard_spawn_attributes_setpgroup(
    size_t attributes,
    uint32_t group
);
LEAN_EXPORT lean_obj_res lean_process_guard_spawn_attributes_setsigdefault(
    size_t attributes,
    size_t signal_set
);
LEAN_EXPORT lean_obj_res lean_process_guard_spawn_attributes_setflags(
    size_t attributes,
    uint32_t flags
);
LEAN_EXPORT lean_obj_res lean_process_guard_spawn_attributes_destroy(size_t attributes);

LEAN_EXPORT lean_obj_res lean_process_guard_signal_set_init(void);
LEAN_EXPORT lean_obj_res lean_process_guard_signal_set_empty(size_t signal_set);
LEAN_EXPORT lean_obj_res lean_process_guard_signal_set_add(
    size_t signal_set,
    uint32_t signal
);
LEAN_EXPORT lean_obj_res lean_process_guard_posix_spawnp_raw(
    b_lean_obj_arg file,
    size_t actions,
    size_t attributes,
    size_t arguments,
    size_t environment,
    b_lean_obj_arg borrowed_arguments,
    b_lean_obj_arg borrowed_environment
);
LEAN_EXPORT lean_obj_res lean_process_guard_execvp_raw(
    b_lean_obj_arg file,
    size_t arguments,
    b_lean_obj_arg borrowed_arguments
);

#ifdef __cplusplus
}
#endif

#endif

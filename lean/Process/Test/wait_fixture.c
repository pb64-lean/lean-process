#define _GNU_SOURCE

#include <lean/lean.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdio.h>
#include <sys/syscall.h>
#include <sys/prctl.h>
#include <sys/ptrace.h>
#include <sys/wait.h>
#include <unistd.h>

/* Linux-only kernel events for the managed root wait tests. */
static lean_obj_res io_bool(int value) {
    return lean_io_result_mk_ok(lean_box(value != 0));
}

LEAN_EXPORT lean_obj_res test_attach(uint32_t pid) {
    return io_bool(ptrace(PTRACE_ATTACH, (pid_t)pid, NULL, NULL) == 0);
}

/* Inspect the very notification that the managed wait must consume. */
LEAN_EXPORT lean_obj_res test_pending_stop(uint32_t pid) {
    siginfo_t info = {0};
    if (waitid(P_PID, pid, &info, WSTOPPED | WNOHANG | WNOWAIT) != 0)
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("waitid failed")));
    return io_bool(info.si_pid == (pid_t)pid && info.si_code == CLD_TRAPPED);
}

LEAN_EXPORT lean_obj_res test_detach(uint32_t pid) {
    return io_bool(ptrace(PTRACE_DETACH, (pid_t)pid, NULL, NULL) == 0);
}

LEAN_EXPORT lean_obj_res test_tid(void) {
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)gettid()));
}

_Static_assert(ATOMIC_INT_LOCK_FREE == 2, "signal handler requires lock-free atomics");
static atomic_int interrupted;

static void record_interrupt(int signal_number) {
    (void)signal_number;
    atomic_store_explicit(&interrupted, 1, memory_order_relaxed);
}

LEAN_EXPORT lean_obj_res test_interrupt_wait(uint32_t tid) {
    /* Target the thread in waitpid and deliberately omit SA_RESTART. */
    struct sigaction action = { .sa_handler = record_interrupt };
    atomic_store_explicit(&interrupted, 0, memory_order_relaxed);
    return io_bool(sigemptyset(&action.sa_mask) == 0 &&
                   sigaction(SIGUSR1, &action, NULL) == 0 &&
                   tgkill(getpid(), (pid_t)tid, SIGUSR1) == 0);
}

LEAN_EXPORT lean_obj_res test_interruption_seen(void) {
    return io_bool(atomic_load_explicit(&interrupted, memory_order_relaxed));
}

LEAN_EXPORT lean_obj_res test_subreaper(void) {
    return io_bool(prctl(PR_SET_CHILD_SUBREAPER, 1L, 0L, 0L, 0L) == 0);
}

/* Confirm the writer or waiter is actually blocked in the intended syscall. */
LEAN_EXPORT lean_obj_res test_blocked_syscall(uint32_t tid, uint8_t waiting) {
    char path[80];
    snprintf(path, sizeof(path), "/proc/self/task/%u/syscall", tid);
    FILE *file = fopen(path, "re");
    if (!file) return io_bool(0);
    long call = -1;
    int read_count = fscanf(file, "%ld", &call);
    fclose(file);
    return io_bool(read_count == 1 && call == (waiting ? SYS_wait4 : SYS_write));
}

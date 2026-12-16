# lean-process

Managed child processes and Linux process-group custody, with bounded supervisor
control and explicit cleanup ownership. This experimental service-component
library is not a security sandbox or a task scheduler.

## API

```lean
import Process

def launchWork (launcher : Process.Launcher) (spec : Process.Spec) :
    IO (Except Process.LaunchError Process.Handle) :=
  Process.launch launcher spec

def finishWork (handle : Process.Handle) : IO (Except Process.Error Process.Result) :=
  Process.await handle
```

`Process.Managed` supplies launch specifications, retained handles, byte-preserving
output sinks, and typed errors. `Process.Guard.Client` owns guard control exchanges
and heartbeat lifetime; `Process.Guard.Registration` owns staged process-group
registrations. `Process.Model.Managed` and `Process.Model.GuardedGroup` define the
pure ownership transitions. `ProcessGuard` contains the supervisor runtime and its
one-operation native syscall adapters.

A `Process.Spec` supplies the child-host executable, command/argv, working/runtime
directories, stdout/stderr log paths, phase timeouts, and optional sinks.
`environment` is an explicit replacement environment. The default
`environmentPolicy := {}` inherits nothing. Callers may grant named variables or
prefixes through `EnvironmentPolicy.inheritNames` and `inheritPrefixes`.
`omitInheritedValueMatches` can exclude inherited values that equal another
nonempty ambient variable, for example a shell-lifetime temporary directory.
Explicit entries take precedence. Credential selection and application-specific
environment policy belong to the caller.

`Process.writeStdin`, `closeStdin`, `tryAwait`, and `terminate` operate on the
retained handle. Explicit `closeStdin` flushes buffered input, including writes
made with `flush := false`. After root exit, cleanup discards pending input so
a full pipe cannot delay termination retries. A concurrent `terminate` can
signal the group while `await` waits for the root. Only one caller can claim
successful completion.

`Launcher` requires a running guard control client. The guard communicates its
inherited descriptor through
`PROCESS_GUARD_FD` and identifies the control protocol through
`PROCESS_GUARD_PROTOCOL`.

## Ownership contract

The launcher secures both log files before spawning, authenticates child-host
readiness and exact process identity, prepares tentative pidfd guard custody,
revalidates identity, confirms custody, and only then releases the workload's
one-byte execution gate. Tentative custody can be aborted but cannot signal.
`Client.ofDescriptor` takes ownership of the control descriptor and sets
close-on-exec before returning, including for nonstandard descriptor numbers.
If protection fails, it closes the descriptor and throws the original error.

Stdin writes and half-closes serialize independently of root observation.
Managed waits retry interruptions and cache only terminal wait statuses.
After root exit, cleanup can terminate a descendant that is holding a full
stdin pipe open, allowing the blocked writer to return.

Dedicated stdout/stderr pumps preserve raw bytes in their respective logs.
Optional sink callbacks are finite caller-owned actions. Successful completion
requires the root to be reaped, process-group absence proved, guard custody
released, registration handles closed, and both pumps drained. Termination
escalates from TERM to KILL using retained identity, not an unverified reused PID.

`LaunchError.definitive` means no child ownership remains. In Lean 4.35.0,
`IO.Process.Stdio` supports only `.inherit`, `.null`, and `.piped`. There is
no way to pass pre-created descriptors to `IO.Process.spawn` or construct an
`IO.Process.Child` from a PID and handles through the public API. The runtime
creates all three pipes internally. If a later pipe allocation or fork fails,
earlier descriptors can remain open without their handles reaching the launcher.
The launcher closes its own logs and runtime directory on spawn failure.

`LaunchError.retained error owner` returns cleanup authority after an ambiguous
post-spawn effect. Retain the `LaunchCleanupOwner` and call its `close` until safe
settlement is established. Do not retry the workload as though no effect occurred.
When `Error.cleanupRetryable` is true, resume cleanup on the same handle. Pending
registration, pump or stdin cleanup takes precedence over a permanent diagnostic.
After root exit even a permanent registration failure leaves cleanup retryable
until both pumps and stdin retire. Directory cleanup caches its outcome and
never retries a consumed descriptor.
A timeout cannot safely stop arbitrary callback IO.

The guard client serializes complete typed exchanges over its owned control
socket. Ambiguous transport/protocol failures close that capability; definitive
protocol rejection does not. Heartbeats retain a joined monitor and use
callback-safe sticky cancellation outside the token-state mutex.

`bazel run //:process_guard -- --help` describes the supervisor command line.
The executable's `child-host` mode performs readiness and execution gating.
The supervisor retains the lifetime lock until it has reaped the daemon and
confirmed leader exit and group absence for every owned target. Repeated stop
signals leave the first reason and TERM-to-KILL escalation intact. Lifecycle
diagnostics use a separate nonblocking writer only for pipes and terminals.
The supervisor drops them for regular files or when the writer is unavailable.
Stop diagnostics follow termination and resource release.
Linux pidfd semantics define the supported custody contract. Darwin syscall
adapters do not establish a Linux-equivalent pidfd containment guarantee.
Windows is unsupported.

The supervisor materializes opaque bootstrap bytes in its retained private
directory. The default filename is `bootstrap`; callers may select a different
single basename with `--bootstrap-name`. The library assigns no encoding or
application schema to those bytes.
The lifetime lock path may be relative or absolute. It must stay outside
the credential directory and contain no symlink components. An existing
lock must have just one hard link. The supervisor checks directory identities
before creating the lock and protects the held inode during credential
cleanup, including indefinite generation retention.

## Build and validation

```sh
bazel build //...
bazel test //...
lake build
lake build managed_process_test guard_client_test
(cd integration/downstream && bazel test //... --lockfile_mode=error)
```

Requires Bazel 8.5 and Nix. The root owns a pinned Lean toolchain; consumers select
their own toolchain. The downstream fixture demonstrates consumer configuration.

Use `@lean-process//:process` for the facade, or granular targets under
`//lean/Process` and `//lean/ProcessGuard`. A sibling checkout can be selected with
a consumer-owned `local_path_override`.

Tests cover exact pure ownership statements and allowed axioms, real launch/gate
rejection, raw byte pumps, early exit, injected cleanup failures, concurrent
control exchanges, pidfd identity, descriptor ownership, supervisor termination,
and differential behavior against a bounded C test oracle. Native extern
signatures are compiler-checked against Lean-generated declarations.

The pure ownership reducers admit no unsafe, partial, opaque,
alternate-implementation, extern, or native escape hatches. These checks do not
prove the OS, libuv, syscall adapters, or arbitrary callbacks correct.

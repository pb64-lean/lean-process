# Repository guidance

This library owns managed child processes, process-group custody, and a bounded
supervisor protocol. Keep application environment policy, task scheduling,
credential contents, network transports, and user interfaces outside the library.
Use the Process namespace for caller-facing APIs and ProcessGuard for the
supervisor runtime. Documentation describes current contracts, not code history.

Preserve exact ownership: registration precedes workload execution; tentative
custody cannot signal; ambiguous launch and failed drain retain cleanup owners.
Do not weaken pidfd identity, readiness authentication, or stdout/stderr draining.

Use Bazel as the authoritative build. Validate `bazel build //...`,
`bazel test //...`, `lake build`, and the downstream fixture with strict locks.
Keep the C adapter one-operation-per-entrypoint and compile its declarations
against generated Lean extern declarations. Native runtime tests are Linux-first.
Commit tested, cohesive changes; preserve any unrelated worktree changes.

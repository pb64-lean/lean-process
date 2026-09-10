import Lake
open Lake DSL

package «process-lean» where
  version := v!"0.1.0"
  description := "Managed Linux processes and pidfd-backed guard ownership"
  license := "Apache-2.0"
  leanOptions := #[⟨`experimental.module, true⟩]

@[default_target]
lean_lib «Process» where
  srcDir := "lean"
  roots := #[
    `Process,
    `ProcessGuard.Signals,
    `ProcessGuard.Registry,
    `ProcessGuard.SupervisorInvariants,
    `ProcessGuard.App,
    `ProcessGuard.Posix.Types,
    `ProcessGuard.Posix.Constants,
    `ProcessGuard.Posix.Native,
    `ProcessGuard.Model,
    `ProcessGuard.ChildHost,
    `ProcessGuard.Constants,
    `ProcessGuard.Posix,
    `ProcessGuard.Options,
    `ProcessGuard.Credentials,
    `ProcessGuard.Supervisor,
    `ProcessGuard.Protocol,
    `Process.Managed,
    `Process.Cancellation,
    `Process.Model.GuardedGroup,
    `Process.Model.Managed,
    `Process.Guard.Registration,
    `Process.Guard.Client
  ]

extern_lib «process_guard_posix» (pkg) := do
  let nativeDir := pkg.dir / "lean" / "native"
  let sourceJob ← inputTextFile (nativeDir / "process_guard_posix.c")
  let headerJob ← inputTextFile (nativeDir / "process_guard_posix.h")
  let inputJob := sourceJob.zipWith (fun source _ => source) headerJob
  let objectFile := pkg.buildDir / "native" / "process_guard_posix.o"
  let lean ← getLeanInstall
  let objectJob ← buildO objectFile inputJob
    (#["-isystem", lean.includeDir.toString] ++ lean.ccFlags) #[
      "-std=c17",
      "-Wall",
      "-Werror",
      "-Wextra",
      "-Wmissing-prototypes",
      "-pedantic",
      "-Wstrict-prototypes"
    ] lean.cc (extraDepTrace := getLeanTrace)
  buildStaticLib
    (pkg.staticLibDir / nameToStaticLib "process_guard_posix")
    #[objectJob]

@[default_target]
lean_exe «process_guard» where
  srcDir := "lean"
  root := `ProcessGuard

lean_exe «managed_process_test» where
  srcDir := "lean"
  root := `Process.Test.Managed

lean_exe «guard_client_test» where
  srcDir := "lean"
  root := `Process.Test.GuardClient

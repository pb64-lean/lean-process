import Lake
open Lake DSL

package «lean-process» where
  version := v!"0.1.0"
  description := "Managed Linux processes and pidfd-backed guard ownership"
  license := "Apache-2.0"

require «lean-common-utils» from git
  "https://github.com/pb64-lean/lean-common-utils.git" @ "1127e3438dcabe2920224714008a75466d5ea123"

@[default_target]
lean_lib «Process» where
  srcDir := "lean"
  roots := #[
    `Process,
    `Process.GateStartupSource,
    `Process.GatePipeOriginalSource,
    `Process.GatePipePublicationSource,
    `Process.GatePipeRecoverySource,
    `Process.GateWorkloadSource,
    `Process.SessionBufferBounds,
    `Process.GateReadinessContext,
    `Process.GateSessionContext,
    `Process.SessionRegistrationSeed,
    `Process.SessionRequestsSource,
    `Process.CompletionSessionSource,
    `Process.RetainedSessionSource,
    `Process.GateSessionSource,
    `Process.SessionSelectedReceive,
    `Process.SessionObservationSuffix,
    `Process.SessionObservedPosition,
    `Process.SessionChosenCompletion,
    `Process.SessionObservationOrder,
    `Process.SessionRegistrationCompletion,
    `Process.RootPrepublicationSource,
    `Process.GateRegistrationSource,
    `Process.SessionFixedAdmission,
    `Process.SessionTreeDispatch,
    `Process.SessionIterationUnique,
    `Process.SessionTreeOrigins,
    `Process.SessionJournalFrontier,
    `Process.SessionLookupSource,
    `Process.SessionRegistrationSource,
    `Process.SessionRequestSource,
    `Process.SessionCompletedResponse,
    `Process.SessionResponsePayload,
    `Process.SessionCompletedRegistration,
    `Process.SessionCompletedAnchor,
    `Process.SessionAdmissionSeed,
    `Process.InvocationLoopSource,
    `Process.SessionCompletedReceive,
    `Process.SessionCompletedFrames,
    `Process.SessionCompletedBounds,
    `Process.SessionTransportSource,
    `Process.SessionAdmissionAnchor,
    `Process.SessionPositionBounds,
    `Process.SessionInitializedSource,
    `Process.SessionPhysicalChronology,
    `Process.SessionAnchorExtension,
    `Process.InvocationTreeSource,
    `Process.SessionNativeSource,
    `Process.SessionBodySource,
    `Process.SessionChannelContext,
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
    `ProcessGuard.GroupEffects,
    `ProcessGuard.CustodyEffects,
    `ProcessGuard.ControlEffects,
    `ProcessGuard.Replies,
    `ProcessGuard.Protocol,
    `Process.Managed,
    `Process.Effect,
    `Process.Ownership,
    `Process.Settlement,
    `Process.Channel,
    `Process.ChannelEpoch,
    `Process.SessionSource,
    `Process.SessionDuplex,
    `Process.SessionTerminal,
    `Process.SessionScript,
    `Process.SessionInterleaving,
    `Process.SessionWriteCommit,
    `Process.SessionOrigins,
    `Process.SessionClientCursor,
    `Process.SessionResidual,
    `Process.FrameResponseSource,
    `Process.SourceHistory,
    `Process.RootCacheSource,
    `Process.ChildPrefixSource,
    `Process.ControlObservation,
    `Process.SupervisorSource,
    `Process.SupervisorRetention,
    `Process.ControlRetention,
    `Process.ControlLease,
    `Process.ControlSourceLease,
    `Process.ReleaseSourceRetirement,
    `Process.CommittedReleaseSource,
    `Process.ReleaseRootSource,
    `Process.DirectoryCacheSource,
    `Process.RegistrySource,
    `Process.RegistryRetention,
    `Process.RegistryLease,
    `Process.ChildHostOwnership,
    `Process.RegistrationEpoch,
    `Process.WireResourceFrames,
    `Process.Memory,
    `Process.ChildRetirement,
    `Process.CompletionSource,
    `Process.CompletionRootSource,
    `Process.RetainedCompletionSource,
    `Process.WorkerReferenceSource,
    `Process.RetainedControlSource,
    `Process.SourceEntry,
    `Process.SessionServerCursor,
    `Process.SessionClientHistory,
    `Process.SessionEpochJournal,
    `Process.RootAdmissionSource,
    `Process.RootStartupSource,
    `Process.RootGateSource,
    `Process.RootReapingSource,
    `Process.GateLeaseSource,
    `Process.CustodyTransport,
    `Process.GateTransportSource,
    `Process.CachedReleaseSource,
    `Process.SessionServerOutput,
    `Process.SessionChronology,
    `Process.SessionTaskOrder,
    `Process.GatePipeSource,
    `Process.GateAdmissionSource,
    `Process.ShutdownSignalSource,
    `Process.MachineJournalSource,
    `Process.RetainedOwnershipSource,
    `Process.SessionResponseOrigin,
    `Process.SessionCustodyOrigin,
    `Process.RetainedCustodySource,
    `Process.SessionServerStack,
    `Process.FrameDirectSource,
    `Process.ArrayEntrySource,
    `Process.GroupSignalSource,
    `Process.SessionWriterBounds,
    `Process.SessionDispatchBounds,
    `Process.SessionAlignedSource,
    `Process.LockedBorrowSource,
    `Process.RegistrationReturnSource,
    `Process.LeaseLifetimeSource,
    `Process.GateCustodySource,
    `Process.CompletionOwnershipSource,
    `Process.RetainedReleaseSource,
    `Process.SessionRequestStream,
    `Process.SessionClientCuts,
    `Process.AbortCacheSource,
    `Process.AbortRetirementSource,
    `Process.SessionServerJournal,
    `Process.SessionReadBounds,
    `Process.SessionEpochStart,
    `Process.SessionStreamLaws,
    `Process.SessionNativeEntry,
    `Process.ContainmentCallbackSource,
    `Process.PublicationCallerSource,
    `Process.LocalControlSource,
    `Process.GatePrefixSource,
    `Process.GateDeliverySource,
    `Process.GateRequestSource,
    `Process.ConfirmationSource,
    `Process.CustodyBorrowSource,
    `Process.LaunchPrefixSource,
    `Process.ReleaseCacheSource,
    `Process.Readiness,
    `Process.LaunchResources,
    `Process.StartupResources,
    `Process.MemoryResources,
    `Process.WirePrefixResources,
    `Process.RegistrationPrefixResources,
    `Process.ContainmentResources,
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

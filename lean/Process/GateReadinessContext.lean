module

public import Process.GateStartupSource
public import Process.StartupResources
import all Process.Managed

public section

namespace Process.GateReadinessContext

open Process.Effect Process.Managed Process.Settlement ProcessGuard ProcessGuard.Posix

/-- Native call ancestry connects the original startup invocation to this
protected write. Directory ownership and filesystem contracts are explicit. -/
structure Origin (base : MonadSemantics BaseIO ResourceState) (io : MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO io) (child : IO.Process.Child PipedConfig)
    (owner : LaunchCleanupOwner) (name : String) (source : GatePipeSource.GateInvocation io child owner name) where
  tasks : TaskEffects.Boundary base io
  stdout : PumpEffects.Worker .stdout
  stderr : PumpEffects.Worker .stderr
  timeout : Nat
  tree : InvocationTreeSource.Boundary io GateDeliverySource.Operation
  parent : Nat
  gate : Nat
  write : Nat
  token : Nat
  parentBefore : ResourceState
  writtenAt : ResourceState
  ancestry : GateStartupSource.ParentPath io tree child owner name source stdout stderr timeout
    parent gate write parentBefore .write token writtenAt
  directoryLease : Nat
  owned : StartupResources.Owned source.directory directoryLease
    (GateStartupSource.ParentPath.execution io tree child owner name source stdout stderr timeout
      parent gate write parentBefore .write token writtenAt ancestry).before
  control : StartupResources.Control base io partialIO tasks source.directory directoryLease stdout stderr
  view : Readiness.FileView ResourceState
  files : Readiness.NativeBoundary io view
  sameDescriptors : ∀ state descriptor, view.descriptor state descriptor = state.descriptors descriptor

noncomputable def Origin.execution (base : MonadSemantics BaseIO ResourceState) (io : MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO io) (child : IO.Process.Child PipedConfig)
    (owner : LaunchCleanupOwner) (name : String) (source : GatePipeSource.GateInvocation io child owner name)
    (origin : Origin base io partialIO child owner name source) :
    GateStartupSource.ReadyExecution io child owner name source origin.stdout origin.stderr origin.timeout :=
  GateStartupSource.ParentPath.execution io origin.tree child owner name source origin.stdout origin.stderr origin.timeout
    origin.parent origin.gate origin.write origin.parentBefore .write origin.token origin.writtenAt origin.ancestry

noncomputable def Origin.before {base : MonadSemantics BaseIO ResourceState} {io : MonadSemantics IO ResourceState}
    {partialIO : PrefixSemantics IO io} {child : IO.Process.Child PipedConfig}
    {owner : LaunchCleanupOwner} {name : String} {source : GatePipeSource.GateInvocation io child owner name}
    (origin : Origin base io partialIO child owner name source) : ResourceState :=
  (origin.execution base io partialIO child owner name source).before

noncomputable def Origin.after {base : MonadSemantics BaseIO ResourceState} {io : MonadSemantics IO ResourceState}
    {partialIO : PrefixSemantics IO io} {child : IO.Process.Child PipedConfig}
    {owner : LaunchCleanupOwner} {name : String} {source : GatePipeSource.GateInvocation io child owner name}
    (origin : Origin base io partialIO child owner name source) : ResourceState :=
  (origin.execution base io partialIO child owner name source).after

def Authenticated (io : MonadSemantics IO ResourceState) (child : IO.Process.Child PipedConfig)
    (owner : LaunchCleanupOwner) (name : String) (source : GatePipeSource.GateInvocation io child owner name)
    (view : Readiness.FileView ResourceState) (directoryLease : Nat) (before after : ResourceState) : Prop :=
  ∃ readAt lease statAt ownerAt payload,
    ResourceAdvance [source.directory] before readAt ∧
    view.entry readAt directoryLease name = some (view.identity lease) ∧
    (view.metadata statAt lease).identity = view.identity lease ∧
    PrivateInputEffects.Authenticated (view.metadata statAt lease) (view.effectiveOwner ownerAt) (UInt64.ofNat 128) = true ∧
    view.consumed after lease = payload ∧ parseReadyPayload payload child.pid = .ok () ∧
    view.retired after lease = true

theorem origin_authenticates_exact_gate (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (child : IO.Process.Child PipedConfig) (owner : LaunchCleanupOwner) (name : String)
    (source : GatePipeSource.GateInvocation io child owner name)
    (origin : Origin base io partialIO child owner name source) :
    Authenticated io child owner name source origin.view origin.directoryLease origin.before origin.after := by
  exact StartupResources.startup_authenticates_original_directory base io partialIO origin.tasks child source.directory
    origin.directoryLease name origin.stdout origin.stderr owner.resources.rootExitObserved origin.timeout origin.control origin.view origin.files
    origin.sameDescriptors origin.before origin.after source.ready origin.owned
    (origin.execution base io partialIO child owner name source).awaited

end Process.GateReadinessContext

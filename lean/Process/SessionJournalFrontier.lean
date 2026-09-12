module

public import Process.SessionServerStack
import all Process.RegistrySource
import all Process.SupervisorSource
import all Process.SessionScript
import all ProcessGuard.SupervisorInvariants

public section

namespace Process.SessionJournalFrontier

open Process.Effect ProcessGuard ProcessGuard.Posix Process.SessionDuplex Process.SupervisorSource

theorem history_advances_frontier (io : MonadSemantics IO world)
    (initial final : Σ daemonPid, Fd × ControlEffects.Receive.State daemonPid) (before after : world)
    (history : HasInputHistory io initial final before after) :
    initial.2.2.control.registrations.nextRegistrationToken ≤ final.2.2.control.registrations.nextRegistrationToken := by
  obtain ⟨next, same, history⟩ := history
  rw [same]
  exact (RegistrySource.input_history_advances_inventory io initial.2.1 (Ambient io)
    initial.2.2 next before after history).frontier _ _

theorem completed_receive_advances_inventory (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation)
    (iteration following : SupervisorState) (before after : world)
    (operation : RawOperation α) (token : Nat) (calledAt : world)
    (source : SessionServerStack.CompletedReceiver io tree iteration following before after operation token calledAt) :
    RegistrySource.Forward source.current.registrations source.next.control.registrations := by
  obtain ⟨trace, followed⟩ := source.received.property
  rw [source.continued] at followed
  exact RegistrySource.receive_advances source.current.controlFd
    ⟨⟨source.current.heartbeat, source.current.registrations⟩, source.current.framer⟩ source.next trace followed

theorem completed_before_receiver_advances_frontier (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation) (initial : SupervisorState) (started : world)
    (journal : MachineJournalSource.Journal io superviseMachine superviseInvoke initial started)
    (first last : Nat) (ordered : first + 1 ≤ last) (bounded : last ≤ journal.count)
    (firstOp : RawOperation α) (firstToken : Nat) (firstAt : world)
    (previous : SessionServerStack.CompletedReceiver io tree (journal.entry first).state (journal.entry (first + 1)).state
      (journal.entry first).before (journal.entry (first + 1)).before firstOp firstToken firstAt)
    (lastOp : RawOperation β) (lastAt : world)
    (current : SessionServerStack.JournalReceiver io initial started journal last lastOp lastAt) :
    previous.current.registrations.nextRegistrationToken ≤ current.current.registrations.nextRegistrationToken := by
  have firstStep := completed_receive_advances_inventory io tree _ _ _ _ firstOp firstToken firstAt previous
  have suffix := previous.history_to_receiver io tree initial started journal first last ordered bounded
    firstOp firstToken firstAt lastOp lastAt current
  have advanced := history_advances_frontier io _ _ _ _ suffix
  exact Nat.le_trans (firstStep.frontier _ _) advanced

theorem retained_token_cannot_be_new (first : RegistrationInventory firstDaemon)
    (last next : RegistrationInventory lastDaemon)
    (advanced : first.nextRegistrationToken ≤ last.nextRegistrationToken)
    (token : RegistrationToken) (entry : BoundProcessGroup)
    (retained : first.findToken? token = some entry) (group : ProcessGroupId) (descriptor : Fd)
    (registered : last.register group descriptor = .ok (token, next)) : False := by
  have member : entry ∈ first.ownedGroups.registry.values := List.mem_of_find?_eq_some retained
  have sameToken : entry.token = token := eq_of_beq (List.find?_some
    (p := fun entry : BoundProcessGroup => entry.token == token) retained)
  have older := first.retainedBelowFrontier entry member
  rw [sameToken] at older
  have created := RegistrationInventory.register_uses_frontier last next group descriptor token registered
  omega

end Process.SessionJournalFrontier

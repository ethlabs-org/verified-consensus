module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedMsgs
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead

/-! # Locks at the proposer's read

The A1.1 proposer's read (`proposalRead`) holds exactly the locks of the cut before its event:
the clock and the slot-start tick duty leave the AC locks unchanged (`proposalRead_fg_locks`). -/

public section

namespace Consensus.EpbsGoldilocks.Family

open Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

-- The event `he` is not needed: the read is defined for every index and time.
set_option linter.unusedVariables false in
/-- **The proposer's read holds the locks of the cut before its event.** At node `v`'s tick at
the start of slot `s + 1`, the state the proposal duty reads (after the clock, the slot-start tick
and the recording of the carried outbox) has the same AC locks as the cut before the event. -/
theorem locks_proposalRead (r : (epbsSystem ep V).Run) (hv : (epbsSystem ep V).Valid r)
    {v : V} {i s : Nat} {t : Time} (ht : t = 4 * r.1.ΔAC * (s + 1 : Nat))
    (he : r.2.events[i]? = some (Event.tick v t)) :
    (proposalRead ep r i v t).node.ac.locks = (Reads.atCut r v i).node.ac.locks :=
  (proposalRead_fg_locks r hv ht).2

end Consensus.EpbsGoldilocks.Family

end

module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.NetService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogStep

/-! # A ballot message call is not of a future slot

An ingest calls the AC on a HEAD or PTC ballot only after its future-slot check, at the node's
clock. Within an event the clock is the event time or earlier, so every ballot message call of an
event is of a slot at most the event time's (`eventLog_ballot_slot`). -/

public section

namespace Consensus.EpbsGoldilocks.CallLog

open Family Wire

end Consensus.EpbsGoldilocks.CallLog

namespace Consensus.EpbsGoldilocks

open Family CallLog

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **A ballot message call of an event is of a slot at most the event time's.** -/
theorem eventLog_ballot_slot {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {y : V} {k : Nat} {e : LogEntry (params (Reads.atCut r y k))} (he : e ∈ eventLog r y k)
    {ℓ : Goldilocks.ACLabel (epbsAC (params (Reads.atCut r y k)))} (hc : e.cut = .ac ℓ) :
    (∀ v, ℓ.call = .message (.head v) → v.slot ≤ (params (Reads.atCut r y k)).slot (evtTime r k)) ∧
      ∀ v, ℓ.call = .message (.ptc v) →
        v.slot ≤ (params (Reads.atCut r y k)).slot (evtTime r k) := by
  rcases eventLog_entry hv y k e he with h | ⟨st, rfl⟩
  · cases h with
    | message g k st t m ht hm =>
      cases hc
      exact ht ▸ ⟨fun v hv => hm.1 v (by cases hv; rfl), fun v hv => hm.2 v (by cases hv; rfl)⟩
    | block | tick | proposal | toFG => cases hc; exact ⟨nofun, nofun⟩
    | _ => cases hc
  · cases hc
    exact ⟨nofun, nofun⟩

end Consensus.EpbsGoldilocks

end

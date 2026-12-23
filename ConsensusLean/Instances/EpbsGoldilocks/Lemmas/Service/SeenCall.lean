module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.NetService
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SeenLog
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogStep
import ConsensusLean.Lemmas.Model.Objects

public section

/-! # A seen AC message was processed by an earlier message call

Each event's call log records every authentic AC message that the event adds to the protocol's
`seen` list (`CallLog.handled_of_seen`). Since `seen` starts empty, an authentic AC message in
`seen` at a cut was processed by a `message` call at an earlier event (`msgCallAt_of_seen`). -/

namespace Consensus.EpbsGoldilocks

open Family Wire CallLog

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

theorem lt_length_of_mem_eventLog {r : (epbsSystem ep V).Run} {y : V} {k : Nat} {e}
    (he : e ∈ eventLog r y k) : k < r.2.events.length := by
  by_contra h
  have : r.2.events[k]? = none := List.getElem?_eq_none (Nat.le_of_not_lt h)
  simp [eventLog, this] at he

/-- An authentic AC message that carries nothing, in `seen` at cut `k`, was processed by a
message call before `k`. -/
theorem msgCallAt_of_seen (r : (epbsSystem ep V).Run) (y : V) {k : Nat}
    {o : Object (Fintype.card V)} (ho : o ∈ (Reads.atCut r y k).seen)
    {m : Message (Fintype.card V)} (hm : o.msg = .data (.ac m)) (ha : authentic o m)
    (hb : o.carried = []) : ∃ k' < k, MsgCallAt r y k' m := by
  induction k with
  | zero =>
    exact absurd ho List.not_mem_nil
  | succ k ih =>
    by_cases hk : o ∈ (Reads.atCut r y k).seen
    · obtain ⟨k', hk', h⟩ := ih hk
      exact ⟨k', Nat.lt_succ_of_lt hk', h⟩
    · obtain ⟨e, he, ℓ, hc, hl⟩ :=
        (handled_of_seen ho hk).message m hm ha hb
      exact ⟨k, Nat.lt_succ_self k, ℓ, ⟨lt_length_of_mem_eventLog he, e, he, hc⟩, Or.inl hl⟩

end Consensus.EpbsGoldilocks

end

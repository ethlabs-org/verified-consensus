module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.HonestHead
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.HeadEmitted
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run}

set_option linter.unusedVariables false in
/-- A predecessor-batch send by its timeout is due by the receiver's actual next-slot
HEAD cast, even if it casts at slot start. A restart at the predecessor slot start is allowed. -/
theorem restored_cast_prev_deadline (hv : (epbsSystem ep V).Valid r) {b₁ sent : Time}
    {y : V} {i p s : Nat} {v : HeadVote (Fintype.card V)}
    (cast : HonestHeadAt r y i p v) (slot : v.slot = s + 1)
    (awake : r.2.point.AwakeOnClosed y (4 * r.1.ΔAC * s) (evtTime r i))
    (restore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC)
    (send : sent ≤ 4 * r.1.ΔAC * s + r.1.ΔAC) :
    deadline r y i (max sent b₁) r.1.ΔAC ≤ evtTime r i := by
  have hΔ := r.1.ΔAC_pos
  have hcast : 4 * r.1.ΔAC * v.slot ≤ evtTime r i :=
    (emittedAt_time hv (emittedAt_of_honestHeadAt hv cast)).1
  rw [slot] at hcast
  push_cast at hcast
  obtain ⟨q, hq, hqa, -⟩ := tally_of_honestHeadAt hv cast
  have hr := Family.deadline_le (r := r) (y := y) (k := i) (τ := max sent b₁)
    (δ := r.1.ΔAC) (S := 4 * r.1.ΔAC * s) fun j hji hR => by
      simpa only [slot, Nat.add_sub_cancel] using head_cast_restarts hv hq hqa j hji hR
  have hb : max (max sent b₁) (4 * r.1.ΔAC * s) ≤ 4 * r.1.ΔAC * s + r.1.ΔAC :=
    max_le (max_le send restore) (le_add_of_nonneg_right hΔ.le)
  exact hr.trans (by linarith)

/-- Post-stop service at the indexed HEAD entry, for any predecessor-batch message
sent or admitted by the timeout. This is a receipt guarantee, not a resolution claim. -/
theorem restored_cast_prev_served (hv : (epbsSystem ep V).Valid r) {b₁ : Time}
    (post : PostStopService r b₁) {y x : V} {i p s j : Nat} {v : HeadVote (Fintype.card V)}
    {m : Message (Fintype.card V)} (cast : HonestHeadAt r y i p v) (slot : v.slot = s + 1)
    (awake : r.2.point.AwakeOnClosed y (4 * r.1.ΔAC * s) (evtTime r i))
    (restore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC)
    (honest : r.2.point.HonestAt x (evtTime r j)) (sent : SendOrAdmitAt r x j m)
    (timeout : evtTime r j ≤ 4 * r.1.ΔAC * s + r.1.ΔAC) :
    ServedBy r y i p (evtTime r j) (max (evtTime r j) b₁) m := by
  obtain ⟨-, hy, e, he, -⟩ := honestHeadAt_iff.mp cast
  exact post.message x j m honest sent y i p hy (List.getElem?_eq_some_iff.mp he).1
    (restored_cast_prev_deadline hv cast slot awake restore timeout)

end Consensus.EpbsGoldilocks

end

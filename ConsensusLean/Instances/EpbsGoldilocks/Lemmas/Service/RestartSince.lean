module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.NetService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockMove
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.NetDeliver
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold

/-! # Awake since the stored restart

A restart event stamps the node's restart time with its own time, and no other step changes it,
so the stored restart time at a cut bounds every earlier restart event from above
(`le_restartTime_atCut`). A node that ticks at `t` with every earlier restart at or before `w`
has been awake on `[w, t]`: a sleep in that interval ends in a wake, and every honest wake is a
restart event before the tick (`awake_since_of_restarts`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The stored restart time is at least every earlier restart event's time.** -/
theorem le_restartTime_atCut (hv : (epbsSystem ep V).Valid r) (y : V) (i : Nat) :
    ∀ k < i, ∀ u, r.2.events[k]? = some (.restart y u) →
      (u : WithBot Time) ≤ (Reads.atCut r y i).node.ac.restartTime := by
  induction i with
  | zero => exact fun k hk => absurd hk (Nat.not_lt_zero _)
  | succ i ih =>
    intro k hk u hu
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · rcases Family.event_cases r y i with ⟨h, -⟩ | h | ⟨w, hw⟩
      · rw [h]; exact ih k hlt u hu
      · rw [(h.frame hv).rst]; exact ih k hlt u hu
      · rw [(Compat.atCut_succ_restart hw).2]
        change (u : WithBot Time) ≤ (w : WithBot Time)
        rw [WithBot.coe_le_coe, ← show evtTime r k = u from evtTime_of_getElem hu,
          ← show evtTime r i = w from evtTime_of_getElem hw]
        exact evtTime_mono hv hlt.le (List.getElem?_eq_some_iff.mp hw).1
    · rw [(Compat.atCut_succ_restart hu).2]
      exact le_rfl

/-- **A ticking node with no restart after `w` has been awake since `w`** (`awake_since_of_sends`).
Its last restart before the tick is at or before `w`, and it has been awake on `[w, t]`. -/
theorem awake_since_of_restarts (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat} {t w : Time}
    (he : r.2.events[j]? = some (.tick y t)) (hw : 0 ≤ w)
    (bound : ∀ k < j, ∀ u, r.2.events[k]? = some (.restart y u) → u ≤ w) :
    (∀ u, lastRestart r y j = some u → u ≤ w) ∧ r.2.point.AwakeOnClosed y w t :=
  awake_since_of_sends hv (.inl he) hw bound

end Consensus.EpbsGoldilocks

end

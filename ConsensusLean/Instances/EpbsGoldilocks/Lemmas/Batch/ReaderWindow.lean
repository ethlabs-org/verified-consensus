module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextSlot
import ConsensusLean.Lemmas.Model.Laws

/-! # The events before a node's tick

The reader's regular tick bounds the time of every event of the reader before it
(`events_before_tick`). -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- Before node `v`'s tick at `t`, all of its ticks and deliveries are before `t` (events at one
time are ordered restarts, ticks, deliveries, and the tick is unique). -/
theorem events_before_tick (hv : (epbsSystem ep V).Valid r) {v : V} {i : Nat} {t : Time}
    (he : r.2.events[i]? = some (Model.Event.tick v t)) :
    ∀ j < i, ∀ e, r.2.events[j]? = some e → e.node = v → e.phase ≠ 0 → e.time < t := by
  obtain ⟨hil, hi⟩ := List.getElem?_eq_some_iff.mp he
  intro j hj e hje hn hp
  change r.2.ExecutionValid at hv
  obtain ⟨hjl, hj'⟩ := List.getElem?_eq_some_iff.mp hje
  have hk := List.pairwise_iff_getElem.mp hv.sorted j i hjl hil hj
  rw [hj', hi] at hk
  rcases hk with hlt | ⟨heq, hph⟩
  · exact hlt
  · cases e with
    | restart w τ => exact (hp rfl).elim
    | deliver w o τ => simp [Model.Event.phase] at hph
    | tick w τ =>
      change w = v at hn
      change τ = t at heq
      subst hn heq
      exact (hj.ne ((hv.nodup.getElem_inj_iff).mp (hj'.trans hi.symm))).elim

end Consensus.EpbsGoldilocks

end

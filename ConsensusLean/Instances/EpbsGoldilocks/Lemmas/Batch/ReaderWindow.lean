module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.ReaderOld
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.RestartBound
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastAnchor
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The reader's locks at its regular tick

R4 of conjunct 1 at the reader's run (`readerLocks_at_tick_node`): the window of slot `b.slot + 1`
from the first event at or after its start to the reader's regular tick at `ts(b.slot + 1) + 2Δ`,
the reader's deadline tick inside it, no restart there (Healthy, restarts by GST), the guard below
`b.slot + 1` before the window (`emitOnce_atCut`), the honest ballots on `b`'s line, and the
unlocking voter tally of slot `b.slot`, give `readerLocks_comparable_mid_node`. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- Before node `v`'s tick at `t`, all of its ticks and deliveries are before `t` (events at one
time are ordered restarts, ticks, deliveries, and the tick is unique). -/
theorem events_before_tick (hv : (epbsSystem ep V).Valid r) {v : V} {i : Nat} {t : Time}
    (he : r.2.events[i]? = some (Model.Event.tick v t)) :
    ∀ j < i, ∀ e, r.2.events[j]? = some e → e.node = v → e.phase ≠ 0 → e.time < t := by
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  intro j hj e hje hn hp
  change r.2.ExecutionValid at hv
  have hjl : j < r.2.events.length := hj.trans hil
  have hk := List.pairwise_iff_getElem.mp hv.sorted j i hjl hil hj
  have hj' : r.2.events[j] = e :=
    Option.some.inj ((List.getElem?_eq_getElem hjl).symm.trans hje)
  have hi' : r.2.events[i] = Model.Event.tick v t :=
    Option.some.inj ((List.getElem?_eq_getElem hil).symm.trans he)
  rw [hj', hi'] at hk
  rcases hk with hlt | ⟨heq, hph⟩
  · exact hlt
  · exfalso
    cases e with
    | restart w τ => exact hp rfl
    | deliver w o τ => simp [Model.Event.phase] at hph
    | tick w τ =>
      change w = v at hn
      change τ = t at heq
      subst hn heq
      exact (Nat.ne_of_lt hj) ((hv.nodup.getElem_inj_iff).mp (hj'.trans hi'.symm))

end Consensus.EpbsGoldilocks

end

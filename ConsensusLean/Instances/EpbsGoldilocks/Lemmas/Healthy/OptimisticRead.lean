module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields

/-! # The optimistic beacon read: a HEAD vote stays in the reader's support

G4(b) conjunct 2 reads the candidate at the latest arrival of the honest votes of its batch. A
vote in a reader's slot-`s` support at cut `i` is still there at a later cut `k` of the same reader
with no restart in between, while the block its (PENDING or EMPTY) target names stays above the
finalized tip: the pool keeps the vote (`heads_persist`), the AC block entries keep the target's
stamp finite (`blocks_persist`), and the store keeps the block (`store_tree_mono_le`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- Support of the full slot view: a held vote of the slot whose stamp is finite. -/
theorem mem_headView_top_support {n : Nat} {A : State n} {Φ : Frame n} {s : Nat}
    {a : HeadVote n} : a ∈ (A.headView Φ s ⊤).support ↔
      (∃ u, (a, u) ∈ A.heads ∧ a.slot = s) ∧ A.headStamp Φ a < ⊤ :=
  AC.mem_read_support.trans (and_congr_left fun _ => AC.mem_read_held.trans
    (exists_congr fun u => and_congr_right fun _ =>
      and_iff_left (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top u))))

namespace AC

open Goldilocks.AC (ACParams)

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

/-! ### The steps of a call before the regular confirmation

Before the regular confirmation time of its slot, a call unlocks, or it receives and then takes an
optimistic step (`step_ind`). -/

end AC

end Consensus.EpbsGoldilocks

end

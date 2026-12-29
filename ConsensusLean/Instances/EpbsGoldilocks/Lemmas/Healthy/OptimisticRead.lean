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

/-! # The support of a slot's full view

A vote supports the view of slot `s` without a cutoff exactly when the pool holds it, it is a vote
of slot `s`, and its stamp is finite. -/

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

end AC

end Consensus.EpbsGoldilocks

end

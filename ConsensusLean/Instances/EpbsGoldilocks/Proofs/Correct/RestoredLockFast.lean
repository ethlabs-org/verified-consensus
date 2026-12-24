module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.PrefixSupply
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.HeadEmitted
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Supporters of the fast locks of honest cuts

Every fast lock of an honest cut has a target below an honest HEAD emitted at a strictly earlier
event. A regular fast lock is below a holder of its half-committee score, an earlier cast
(`outage_regular_fast_writer_cast`); an optimistic lock is below a holder of its three-quarter
quorum, emitted no later than the writer (`outage_optimistic_writer_cast_before_deadline`). -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- A fast lock of an honest cut is below a holder's cast, emitted strictly before the cut. -/
theorem restored_fast_lock_supporter {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁) {y : V} {n : Nat} (hy : HonestCut r y n)
    {l : Lock} (hl : l ∈ (Reads.atCut r y n).node.ac.locks) (hf : l.fast = true) :
    ∃ b m, m < n ∧ EmittedAt r b m ∧ RunExtends r l.target b.target := by
  obtain ⟨y, i, q, x, hw, -, hfast⟩ := lock_writer_atCut_fast hv hy.1 hy.2 hl
  obtain ⟨hin, hi, -, hq, -, -, hx, -⟩ := writtenBy_iff.mp hw
  have hz : evtTime r i ≤ r.2.horizon :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon (i + 1) hi
  have hΔ := r.1.ΔAC_pos
  have hk : (2 : Time) ≤ ep.k := by exact_mod_cast ep.two_le_k
  rcases Compat.confirms_iff.mp hx with ⟨hreg, -⟩ | ⟨hopt, -⟩
  · obtain ⟨p, e, he, hqe⟩ := (mem_talliesAt_iff hv).mp hq
    obtain ⟨ℓ, hℓ⟩ := tallyDelta_ac he hqe
    have ht := logged_regular_time hv he hℓ (tallyDelta_eq e ▸ hqe) hreg
    push_cast at ht
    obtain ⟨_, _, j, hj, _, _, hE, path⟩ := outage_regular_fast_writer_cast hv hout hz hw hfast
      hreg hf (max_le (by positivity) (by nlinarith)) (by linarith) le_rfl
    exact ⟨_, j, hj.trans hin, hE, path⟩
  · obtain ⟨hs, ht, -⟩ := AC.optTally_iff.mp (Family.optimistic_event hv y hq hopt)
    rw [(tally_frame_retained r.2 hv y i hi q hq).1] at hs ht
    have start := (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r y i))
      (evtTime_nonneg hv i) q.slot).2 (by rw [hs]; rfl)
    change evtTime r i < 4 * r.1.ΔAC * q.slot + 2 * r.1.ΔAC at ht
    obtain ⟨_, _, j, hj, _, _, hE, path⟩ :=
      outage_optimistic_writer_cast_before_deadline hv hout hz hw hopt
        (max_le (by positivity) (by nlinarith)) start le_rfl
    exact ⟨_, j, hj.trans_lt hin, hE, path⟩

end Consensus.EpbsGoldilocks.Correct

end

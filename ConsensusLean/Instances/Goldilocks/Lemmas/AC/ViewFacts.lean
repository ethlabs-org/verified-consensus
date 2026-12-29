module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Basic
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule

public section

/-! # Resolution, latest-view windows and head-score properties -/

namespace Consensus.Goldilocks.AC

variable {n : Nat} {FGP : Type}

/-- Resolution below a cutoff supplies a timely head and both timely stamps. -/
theorem resolutionTime_elim {A : ACState n} {Φ : Frm n FGP} {v : Vote n} {T : ETime}
    (h : resolutionTime A Φ v < T) :
    (∃ H ∈ Φ.tree, H.root = v.head ∧ H.slot ≤ v.slot) ∧
      resolutionTime A Φ v = max (A.voteStamp v) (A.blockStamp v.head) ∧
      A.voteStamp v < T ∧ A.blockStamp v.head < T := by
  unfold resolutionTime at h
  split at h
  · exact (not_lt_of_ge le_top h).elim
  · rename_i H hl
    obtain ⟨hH, hr⟩ := lookup_eq_some hl
    split_ifs at h with hs
    · exact (not_lt_of_ge le_top h).elim
    · exact ⟨⟨H, hH, hr, Nat.le_of_not_gt hs⟩,
        by simp only [resolutionTime, hl, ite_eq_right hs], max_lt_iff.mp h⟩

/-- In a well-formed frame, timely stamps and a timely head suffice for resolution. -/
theorem resolutionTime_lt_iff {A : ACState n} {Φ : Frm n FGP} (hΦ : FrameOK Φ)
    {v : Vote n} {T : ETime} : resolutionTime A Φ v < T ↔
      (∃ H ∈ Φ.tree, H.root = v.head ∧ H.slot ≤ v.slot) ∧
      A.voteStamp v < T ∧ A.blockStamp v.head < T := by
  refine ⟨fun h => ⟨(resolutionTime_elim h).1, (resolutionTime_elim h).2.2⟩, ?_⟩
  rintro ⟨⟨H, hH, hr, hs⟩, hv, hb⟩
  unfold resolutionTime
  split
  · rename_i hl
    exact absurd ⟨H, hH, hr⟩ (lookup_eq_none hl)
  · rename_i H' hl
    obtain ⟨hH', hr'⟩ := lookup_eq_some hl
    have he := hΦ.coherent.1 hH' hH (hr'.trans hr.symm)
    subst H'
    simp only [ite_eq_right (Nat.not_lt.mpr hs)]
    exact max_lt hv hb

variable (sp : ACParams)

end Consensus.Goldilocks.AC

end

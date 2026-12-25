module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Inclusion
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Init

/-! # Signers in a healthy HEAD batch -/

public section

namespace Consensus.EpbsGoldilocks

open Model

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- A retained ballot is in early support when its target also resolves
before the cut. For a FULL target the envelope needs its own strict stamp bound. -/
theorem honest_votes_in_early_view {n : Nat} {A : State n} {Φ : Frame n} {s : Nat}
    {a : HeadVote n} {c : Time} (hs : a.slot = s)
    (hVote : ∃ u < c, (a, u) ∈ A.heads)
    (hRoot : ∃ B ∈ Φ.tree, B.root = a.target.root ∧ B.slot ≤ a.slot ∧
      (B.slot = a.slot → a.target.status = .pending))
    (hBlock : ∃ B u, (B, u) ∈ A.blocks ∧ B.root = a.target.root ∧ u < c)
    (hFull : a.target.status = .full ∧ False → ∃ P p B u, (P, p) ∈ A.envelopes ∧
      p < c ∧ (B, u) ∈ A.blocks ∧ B.root = a.target.root ∧ P.Binds B id) :
    a ∈ (A.headView Φ s (Goldilocks.AC.ETime.of c)).support := by
  have hlt {u : Time} (h : u < c) : Goldilocks.AC.ETime.of u < Goldilocks.AC.ETime.of c :=
    WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr h)
  obtain ⟨u, huc, hu⟩ := hVote
  obtain ⟨B, w, hb, hr, hw⟩ := hBlock
  refine AC.mem_read_support.mpr ⟨AC.mem_read_held.mpr ⟨u, hu, hs, hlt huc⟩,
    AC.headStamp_lt_iff.mpr ⟨hRoot, ⟨B, w, hb, hr, hlt hw⟩, fun hf => ?_⟩⟩
  obtain ⟨P, p, C, v, hP, hpc, hC, hCr, hBind⟩ := hFull hf
  exact ⟨P, p, hP, hlt hpc, C, v, hC, hCr, hBind⟩

end Consensus.EpbsGoldilocks

end

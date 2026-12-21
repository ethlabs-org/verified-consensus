module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Family
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count

public section

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Vote)

variable {sp : ACParams}
variable {U : Set (AC.Blk sp.n (List (FG.Att sp.n)))}

/-- A vote compatible with `B` whose head extends `C` makes `C` compatible with `B`. -/
theorem compatible_of_voteCompat (hU : Coherent U) {v : Vote sp.n}
    {C R B : AC.Blk sp.n (List (FG.Att sp.n))} (hR : R ∈ U) (hRr : R.root = v.head)
    (hCR : Anc U C R) (hv : VoteCompat U v B) : Compatible U C B := by
  obtain ⟨Hd, hHd, hHdr, hHdB⟩ := voteCompat_iff.1 hv
  obtain rfl : Hd = R := hU.1 hHd hR (hHdr.trans hRr.symm)
  exact compatible_of_anc_left hU hCR hHdB

/-- `B ⪯ B'` and `C` compatible with `B'` give `C` compatible with `B`. -/
theorem compatible_of_anc_right (hU : Coherent U) {B B' C : AC.Blk sp.n (List (FG.Att sp.n))}
    (hBB' : Anc U B B') (h : Compatible U C B') : Compatible U C B := by
  rcases h with h | h
  · exact Anc.total hU h hBB'
  · exact Or.inr (hBB'.trans h)

end Consensus.Goldilocks.Compose.Growing

end

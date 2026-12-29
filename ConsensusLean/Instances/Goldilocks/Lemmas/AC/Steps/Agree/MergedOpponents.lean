module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolAt
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Basic
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.DeclaredVotes
import Mathlib.Tactic.Ring

public section

/-! # Goldilocks AC: the proposal's view and a merged view give the same opponents

The view step of A1.1, over two frames and two states. The proposal's view is the slot-`s` pool
of a state `A` (every vote stamped, `hpool`), with its resolved votes as support; the merged view
of slot `s + 1` at a read point `R` is `R`'s slot-`s` votes held before the freeze `t_s + 3Δ`
and the counted declared head votes of the only slot-`(s+1)` block `P` of the voter's tree
(`hblk`), whose payload is the proposal's view. What the run provides enters as premises: every
early vote of `R` is in `A`'s pool or makes its validator an equivocator there (`hstar`), every
vote of `A`'s pool should be counted at `R` (`hcount`: `R` holds it or a pair of its validator,
the exact-or-pair condition at the cast), a pooled vote whose head is a
block of the proposer's tree of slot at most the vote's is resolved there (`hres`), and the two
trees hold the same blocks of slot at most `s`. -/

namespace Consensus.Goldilocks.AC

variable {FGP : Type} {sp : ACParams}

theorem mem_voteViewList_fst {A : ACState sp.n} {Φ : Frm sp.n FGP} {s : Nat}
    {c : ETime} {v : Vote sp.n} :
    v ∈ (voteViewList A Φ (s : Int) c).1 ↔ v ∈ A.pool s ∧ A.voteStamp v < c := by
  simp [voteViewList]

theorem mem_voteViewList_snd {A : ACState sp.n} {Φ : Frm sp.n FGP} {s : Nat}
    {c : ETime} {v : Vote sp.n} :
    v ∈ (voteViewList A Φ (s : Int) c).2 ↔
      (v ∈ A.pool s ∧ A.voteStamp v < c) ∧ resolutionTime A Φ v < c := by
  simp [voteViewList]
  tauto

end Consensus.Goldilocks.AC

end

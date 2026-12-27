module
public import ConsensusLean.Instances.Goldilocks.Spec.AC.Actions

@[expose] public section

/-! # Goldilocks AC: the candidates of `ac_to_fg` as sets

`fgSource` (`Spec/AC/Actions`) picks its block from the tree, after one check that some block is
viable. The proofs speak about the sets below, which ask viability of every candidate, on any frame
and under any deep anchor. `Lemmas/AC/LockStore/Requirements` proves that both agree on well-formed
frames. -/

namespace Consensus.Goldilocks.AC

variable {FGP : Type} (sp : ACParams)

/-- The candidates of `ac_to_fg`: the blocks of the full viable tree under a live fast lock of
slot `slot(t) − 2` or later. -/
def toFGCandidates (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) : Set (Blk sp.n FGP) :=
  {B | B ∈ Φ.viableTree Φ.tree ∧
    ∃ l ∈ liveLocks sp A.locks Φ t, l.block = B.root ∧ l.fast = true ∧ sp.slot t ≤ l.slot + 2}

/-- The deep candidates of `ac_to_fg` at depth `D` under the anchor `a`: the blocks of the full
viable tree at or below `a` (`a` itself included), other than genesis, whose stamp is at most
`t_{slot(t) − D}`. -/
def toFGDeepCandidates (D : Nat) (a : Blk sp.n FGP) (A : ACState sp.n) (Φ : Frm sp.n FGP)
    (t : Time) : Set (Blk sp.n FGP) :=
  {B | B ∈ Φ.viableTree Φ.tree ∧ Φ.Anc B a ∧ B.root ≠ sp.genesisRoot ∧
    A.blockStamp B.root ≤ ETime.of (sp.ts ((sp.slot t : Int) - D))}

end Consensus.Goldilocks.AC

end

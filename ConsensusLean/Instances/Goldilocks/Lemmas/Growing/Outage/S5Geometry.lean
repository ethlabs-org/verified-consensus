module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Defs
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Sources
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Local
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Frame
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant

public section

/-! # Outage under growing faults: the Hi geometry

A node is **Hi** at a cut (`HiAt`) when its justification cache `Σ.J` is strictly above the
protected block `P`.

* `above_of_hi_height_at` (G3′): under Hi at cut `k`, read at a time `t` at which the node is
  honest after every cut before `k`, with `2 f_t < n`, every block of the node's tree at state
  height at least `h_j + 1` is strictly above `P`. Its height-`h_j` entry has a source, held while
  honest at `t`, compatible with `P` (lock safety's (SRC)), so it is compatible with `P`; it is
  `Σ.J` or a distinct entry of the same height, which cannot be below `P ≺ Σ.J`. The store is read
  on the prefix through `t`. -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Payload Vote)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}
  {ini : Fin sp.n → (goldilocksNode sp).State}

/-- Strictly above `P` in the node's justification cache. -/
def HiAt (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n))
    (P : AC.Blk sp.n (List (FG.Att sp.n))) (y : Fin sp.n) (i : Nat) : Prop :=
  Anc (tr.HonestBlocksAt H) P (tr.state y i).fg.J ∧ (tr.state y i).fg.J.root ≠ P.root

theorem hiAt_iff {P : AC.Blk sp.n (List (FG.Att sp.n))} {y : Fin sp.n} {i : Nat} :
    HiAt tr H P y i ↔
      Anc (tr.HonestBlocksAt H) P (tr.state y i).fg.J ∧ (tr.state y i).fg.J.root ≠ P.root :=
  Iff.rfl

variable (D : OutageLockPremises tr H proposer dg ini)

end Consensus.Goldilocks.Compose.Growing

end

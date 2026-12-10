module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Defs
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Sources
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Local
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Frame
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant

public section

/-! # Outage under growing faults: Hi

A node is **Hi** at a cut (`HiAt`) when its justification cache `Σ.J` is strictly above the
protected block `P`. Under the witnessed timeout a block of the node's tree above height `h_j` need
not be above `P` (its crossing row at `h_j` may name another block), so the restored votes reach
viability under Hi by the witnessed G4 (`Outage/Witnessed`), not by a height bound. -/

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

end Consensus.Goldilocks.Compose.Growing

end

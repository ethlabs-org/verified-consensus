module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

theorem honestBlocks_of_cut {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {v : V} {i : Nat} (hi : HonestCut r v i) {B : Beacon (Fintype.card V)}
    (hB : B ∈ (Reads.atCut r v i).node.fg.tree) : B ∈ HonestBlocks r :=
  store_subset_honestBlocks hv hi.1 hi.2 hB

theorem honestBlocks_same_header {r : (epbsSystem ep V).Run}
    (hv : (epbsSystem ep V).Valid r) (hc : ¬ (epbsSystem ep V).Excuse r)
    {B C : Beacon (Fintype.card V)} (hB : B ∈ HonestBlocks r) (hC : C ∈ HonestBlocks r)
    (hr : B.root = C.root) : eraseBlock B = eraseBlock C :=
  congrArg eraseBlock ((heldBlocks_coherent hv hc).1
    (honestBlocks_subset_held hB) (honestBlocks_subset_held hC) hr)

/-- Refined ancestors of a common descendant in a clean run are comparable. -/
theorem run_extends_total {r : (epbsSystem ep V).Run} {a b c : Node}
    (clean : CleanRun r)
    (ha : RunExtends r a c) (hb : RunExtends r b c) : CompatibleNodes r a b :=
  nodesComparable_iff.mp (nodesComparable_of_common clean.1 clean.2 ha hb)

end Consensus.EpbsGoldilocks

end

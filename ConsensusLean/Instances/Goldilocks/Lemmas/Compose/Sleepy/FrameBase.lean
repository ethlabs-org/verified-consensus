module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Client
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.FrameSourceGeometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Provenance
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Window
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Frame
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Invariants
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Basic
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance

public section

/-! # Goldilocks under `Sleepy`: the honest-store vocabulary of the frame geometry

The FG projection supplies the ancestry and heights of held blocks. `RowsAbove` restricts the
source requirement to the entries at or above the crossing height. -/

namespace Consensus.Goldilocks.Compose

open AC (ACParams Vote Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ΔF : Time} {proposer : Nat → Fin sp.n}

/-! ### The FG projection of a run -/

/-- The FG projection of a Goldilocks run is an FG local run inside the honest blocks. -/
theorem projFG_localRun {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) :
    FGLocalRun (goldilocksNode sp).genesisPayload H (tr.HonestBlocks H) tr.projFG :=
  fg_projection_from (fun y _ => requirements_from sp (hrun.vstart y)) hrun.genesis_root_ok
    hrun.toLocalRun hnc

theorem store_eq {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    {y : Fin sp.n} (hy : y ∈ H) (i : Nat) :
    tr.projFG.store y i = (tr.state y i).fg :=
  FrameGeometry.store_eq hrun.toLocalRun hy i

/-- The tree of an honest node is among the honest blocks. -/
theorem fg_tree_subset_honest {y : Fin sp.n} (hy : y ∈ H) (i : Nat) :
    (tr.state y i).fg.tree ⊆ tr.HonestBlocks H :=
  FrameGeometry.fg_tree_subset_honest hy i

/-- Ancestry inside the honest blocks below a held block is ancestry in the holder's store. -/
theorem honest_held_anc {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {y : Fin sp.n}
    (hy : y ∈ H) {i : Nat} {A W : AC.Blk sp.n (List (FG.Att sp.n))}
    (h : Anc (tr.HonestBlocks H) A W) (hW : W ∈ (tr.state y i).fg.tree) :
    (tr.state y i).fg.Anc A W :=
  FrameGeometry.honest_held_anc hrun.toLocalRun (projFG_localRun hrun hnc) hy h hW

/-- State heights do not decrease along ancestry in an honest store, and equal heights have equal
`Th`. -/
theorem honest_held_height {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (_hnc : NoCollRun dg tr) {y : Fin sp.n}
    (hy : y ∈ H) {i : Nat} {A W : AC.Blk sp.n (List (FG.Att sp.n))}
    (h : (tr.state y i).fg.Anc A W) :
    ((tr.state y i).fg.σ A.root).h ≤ ((tr.state y i).fg.σ W.root).h ∧
      (((tr.state y i).fg.σ W.root).h = ((tr.state y i).fg.σ A.root).h →
        ((tr.state y i).fg.σ W.root).Th = ((tr.state y i).fg.σ A.root).Th) :=
  FrameGeometry.honest_held_height hrun.toLocalRun hy h

/-- An honest attestation on the chain of a held block was signed by its signer before the node
accepted the block, before the cut. -/
theorem honest_row_signed_before {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr)
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat} {X : AC.Blk sp.n (List (FG.Att sp.n))}
    (hX : X ∈ (tr.state y i).fg.tree) {a : FG.Att sp.n} (ha : a ∈ X.fgPayload) (hav : a.val ∈ H) :
    ∃ m < i, tr.AcceptAt y m X ∧ ∃ k < m, tr.SignAt a.val k a := by
  rw [← store_eq hrun hy i] at hX
  rcases Store.tree_accepted (projFG_localRun hrun hnc) hy hX with rfl | ⟨m, hm, hA⟩
  · simp [Params.genesisBlock] at ha
  · exact ⟨m, hm, projFG_callAt.1 hA,
      hrun.att_unforgeable y hy m a (Or.inr ⟨X, ⟨true, projFG_callAt.1 hA⟩, ha⟩) hav⟩

/-! ### Honest sources -/

/-- `D` is an honest source naming the entry `T`: a block of an honest node's tree whose state
has the entry `T`. -/
def IsHonestSource (tr : GoldilocksTrace sp) (H : Set (Fin sp.n))
    (D : AC.Blk sp.n (List (FG.Att sp.n))) (T : Nat) : Prop :=
  ∃ x ∈ H, ∃ k, D ∈ (tr.state x k).fg.tree ∧ ((tr.state x k).fg.σ D.root).Th = T

theorem isHonestSource_iff {D : AC.Blk sp.n (List (FG.Att sp.n))} {T : Nat} :
    IsHonestSource tr H D T ↔
      ∃ x ∈ H, ∃ k, D ∈ (tr.state x k).fg.tree ∧ ((tr.state x k).fg.σ D.root).Th = T :=
  Iff.rfl

/-- Every honest attestation on a block of `y`'s tree before cut `i` has a source satisfying `G`. -/
def HonestRowsSourced (tr : GoldilocksTrace sp) (H : Set (Fin sp.n))
    (G : AC.Blk sp.n (List (FG.Att sp.n)) → Prop) (y : Fin sp.n) (i : Nat) : Prop :=
  ∀ X ∈ (tr.state y i).fg.tree, ∀ a ∈ X.fgPayload, a.val ∈ H → ∃ D, G D ∧ IsHonestSource tr H D a.T

/-- Every honest attestation on a block of `y`'s tree before cut `i` that names a block of the tree
(its entry) of height at least `h₀` (in `y`'s states) has a source satisfying `G`: the
attestations the geometry reads at the crossing heights `≥ h₀`. An attestation may name a root
the reader does not hold (a finality-pair attestation of a longer chain); the geometry never
reads those. -/
def RowsAbove (tr : GoldilocksTrace sp) (H : Set (Fin sp.n))
    (G : AC.Blk sp.n (List (FG.Att sp.n)) → Prop) (y : Fin sp.n) (i h₀ : Nat) : Prop :=
  ∀ X ∈ (tr.state y i).fg.tree, ∀ a ∈ X.fgPayload, a.val ∈ H →
    (∃ E ∈ (tr.state y i).fg.tree, E.root = a.T) →
    h₀ ≤ ((tr.state y i).fg.σ a.T).h → ∃ D, G D ∧ IsHonestSource tr H D a.T

theorem rowsAbove_iff {G : AC.Blk sp.n (List (FG.Att sp.n)) → Prop} {y : Fin sp.n}
    {i h₀ : Nat} : RowsAbove tr H G y i h₀ ↔
      ∀ X ∈ (tr.state y i).fg.tree, ∀ a ∈ X.fgPayload, a.val ∈ H →
        (∃ E ∈ (tr.state y i).fg.tree, E.root = a.T) →
        h₀ ≤ ((tr.state y i).fg.σ a.T).h → ∃ D, G D ∧ IsHonestSource tr H D a.T :=
  Iff.rfl

/-- Concrete source rows supply the AC-independent frame geometry. -/
theorem RowsAbove.toFrameGeometry {G : AC.Blk sp.n (List (FG.Att sp.n)) → Prop}
    {y : Fin sp.n} {i h₀ : Nat} (h : RowsAbove tr H G y i h₀) :
    FrameGeometry.RowsAbove tr H G y i h₀ := by
  simpa only [rowsAbove_iff, FrameGeometry.rowsAbove_iff,
    isHonestSource_iff, FrameGeometry.isHonestSource_iff] using h

theorem HonestRowsSourced.above {G : AC.Blk sp.n (List (FG.Att sp.n)) → Prop}
    {y : Fin sp.n} {i : Nat} (h : HonestRowsSourced tr H G y i) (h₀ : Nat) :
    RowsAbove tr H G y i h₀ :=
  fun X hX a ha hav _ _ => h X hX a ha hav

end Consensus.Goldilocks.Compose

end

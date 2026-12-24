module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Frame
public import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import Mathlib.Order.Preorder.Finite

public section

/-! # The tree that the finality gadget hands to the available chain

Ancestry and viable blocks in a frame, as the available chain reads them. -/

/-! ## Ancestry restricted to a rooted frame

Coherence identifies parent edges in the universe with those in the frame. This geometry
is shared by AC and node-run proofs and needs neither execution nor source premises. -/

namespace Consensus.ProtocolBlocks.Frame

open Goldilocks Goldilocks.Frame

/-- Ancestry in a coherent universe restricts to a rooted frame containing both endpoints,
for arbitrary FG and AC payloads. -/
theorem anc_tree_of_anc_U {n : Nat} {FGP ACP : Type} {U : Set (Block n FGP ACP)}
    (hU : Coherent U) {Φ : Frame n FGP ACP} (hΦ : FrameOK Φ) (hΦU : Φ.tree ⊆ U)
    {B C : Block n FGP ACP} (hB : B ∈ Φ.tree) (h : Goldilocks.Anc U B C) :
    C ∈ Φ.tree → Φ.Anc B C := by
  induction h with
  | refl => exact fun _ => Relation.ReflTransGen.refl
  | @tail c d hBc e ih =>
    intro hd
    by_cases hdF : d = Φ.F
    · subst hdF
      have := Goldilocks.Anc.antisymm hU (hBc.tail e) ((hΦ.rooted.2 B hB).mono hΦU)
      exact this ▸ Relation.ReflTransGen.refl
    obtain rfl | ⟨p, -, hp⟩ :=
      (Relation.ReflTransGen.cases_tail_iff _ _ _).1 (hΦ.rooted.2 d hd)
    · exact absurd rfl hdF
    have hpc : p = c := hU.1 (hΦU hp.1) e.1 (Option.some.inj (hp.2.2.symm.trans e.2.2))
    subst hpc
    exact (ih hp.1).tail hp

end Consensus.ProtocolBlocks.Frame

/-! ## Frame contract: viability and fork-choice ancestry -/

namespace Consensus.Goldilocks.Frame

variable {n : Nat} {FGP ACP : Type} {Φ : Frame n FGP ACP}
  {S : Set (Block n FGP ACP)} {A B : Block n FGP ACP}

theorem mem_viableTree_iff : B ∈ Φ.viableTree S ↔
    B ∈ S ∧ Φ.Anc Φ.F B ∧ ∃ W ∈ S, W ∈ Φ.viableHeads ∧ Φ.Anc B W := Iff.rfl

theorem viableTree_subset : Φ.viableTree S ⊆ S := fun _ h => (mem_viableTree_iff.mp h).1

theorem viableTree_witness (hB : B ∈ Φ.viableTree S) :
    ∃ W ∈ S, W ∈ Φ.viableHeads ∧ Φ.Anc B W := (mem_viableTree_iff.mp hB).2.2

theorem ancestorCandidate_iff : Φ.AncestorCandidate B ↔
    Φ.Anc B Φ.F ∨ B ∈ Φ.viableTree Φ.tree := Iff.rfl

theorem ancestorCandidate_of_anc_finalized (_hΦ : FrameOK Φ)
    (hB : Φ.Anc B Φ.F) :
    Φ.AncestorCandidate B := ancestorCandidate_iff.mpr (Or.inl hB)

theorem ancestorCandidate_of_anc (hΦ : FrameOK Φ) (hAB : Φ.Anc A B)
    (hB : Φ.AncestorCandidate B) : Φ.AncestorCandidate A := by
  apply ancestorCandidate_iff.mpr
  rcases ancestorCandidate_iff.mp hB with h | h
  · exact Or.inl (hAB.trans h)
  · obtain ⟨hBt, hrB, W, hWt, hW, hBW⟩ := mem_viableTree_iff.mp h
    rcases hAB.total hΦ.coherent hrB with h | h
    · exact Or.inl h
    · have hAt : A ∈ Φ.tree := by
        by_cases he : A = B
        · exact he ▸ hBt
        · exact (Goldilocks.Anc.mem hAB he).1
      exact Or.inr (mem_viableTree_iff.mpr ⟨hAt, h, W, hWt, hW, hAB.trans hBW⟩)

theorem isViableAncestor_iff : Φ.IsViableAncestor B A ↔
    Φ.Anc A B ∧ Φ.AncestorCandidate A ∧
      ∀ X, Φ.Anc X B → Φ.AncestorCandidate X → Φ.Anc X A := Iff.rfl

/-- A candidate is its own viable ancestor, including if the choice falls back. -/
theorem viableAncestor_self_of_candidate (hΦ : FrameOK Φ) (hB : Φ.AncestorCandidate B) :
    Φ.viableAncestor B = B := by
  classical
  unfold viableAncestor
  split_ifs with h
  · obtain ⟨ha, -, hmax⟩ := isViableAncestor_iff.mp h.choose_spec
    exact Goldilocks.Anc.antisymm hΦ.coherent ha (hmax B .refl hB)
  · rfl

end Consensus.Goldilocks.Frame

namespace Consensus.Goldilocks.AC

variable {n : Nat} {FGP ACP : Type}

/-- `viableAncestor` returns the viable ancestor of a block of a well-formed frame. -/
theorem viableAncestor_spec {Φ : Frame n FGP ACP} (hΦ : FrameOK Φ) {B : Block n FGP ACP}
    (hB : B ∈ Φ.tree) :
    Φ.IsViableAncestor B (Φ.viableAncestor B) := by
  classical
  have hfin : {X | Φ.Anc X B ∧ Φ.AncestorCandidate X}.Finite := hΦ.finite.subset (by
    rintro X ⟨hXB, -⟩
    by_cases he : X = B
    · exact he ▸ hB
    · exact (Goldilocks.Anc.mem hXB he).1)
  obtain ⟨X, ⟨hXB, hX⟩, hmax⟩ :=
    hfin.exists_maximalFor (fun X : Block n FGP ACP => X.slot) _
      ⟨Φ.F, hΦ.rooted.2 B hB, Frame.ancestorCandidate_of_anc_finalized hΦ .refl⟩
  have hex : ∃ X, Φ.IsViableAncestor B X := by
    refine ⟨X, Frame.isViableAncestor_iff.mpr ⟨hXB, hX, fun Y hYB hY => ?_⟩⟩
    rcases hYB.total hΦ.coherent hXB with h | h
    · exact h
    · by_cases he : X = Y
      · exact he ▸ .refl
      · have hlt := (h.slot_le hΦ.coherent).2 he
        exact absurd (hmax ⟨hYB, hY⟩ hlt.le) (Nat.not_le.mpr hlt)
  unfold Frame.viableAncestor
  rw [dite_eq_left hex]
  exact hex.choose_spec

/-- **G0.4 (frame), self.** A block of the tree that is viable or at or below `F` is its own
viable ancestor. -/
theorem viableAncestor_self {Φ : Frame n FGP ACP} (hΦ : FrameOK Φ) {B : Block n FGP ACP}
    (hB : B ∈ Φ.tree)
    (hc : B ∈ Φ.viableTree Φ.tree ∨ Φ.Anc B Φ.F) : Φ.viableAncestor B = B := by
  have hCand := hc.elim (fun h => Frame.ancestorCandidate_iff.mpr (Or.inr h))
    (Frame.ancestorCandidate_of_anc_finalized hΦ)
  obtain ⟨hAB, -, hmax⟩ := Frame.isViableAncestor_iff.mp (viableAncestor_spec hΦ hB)
  exact Anc.antisymm hΦ.coherent hAB (hmax B .refl hCand)

/-- An ancestor inside the tree of a block of the tree is in the tree. -/
theorem mem_of_anc {Φ : Frame n FGP ACP} {A B : Block n FGP ACP} (h : Φ.Anc A B)
    (hB : B ∈ Φ.tree) :
    A ∈ Φ.tree := by
  by_cases hAB : A = B
  · exact hAB ▸ hB
  · exact (Anc.mem h hAB).1

end Consensus.Goldilocks.AC

end

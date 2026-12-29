module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Frame

public section

/-! # Goldilocks: sequences of frames

`FrameSeq` is a sequence of frames that evolves by steps (`Spec/Frame`). `FrameSeqIn` also asks that
the first frame is rooted and that all trees lie in one coherent set `U`: at a node, the accepted
tree, whose roots are injective by the duplicate-root test of `fg_on_block`.

That a block which leaves the tree never returns needs both premises. That each block enters at most
once needs the coherence of `U`; it does not need the rooted first frame, since every frame after a
step is rooted at its new `Φ.F`. `ConsensusLeanTest/Goldilocks/Frame/Rejection` has the
counterexamples. -/

namespace Consensus.Goldilocks

variable {n : Nat} {FGP ACP : Type}

/-- A sequence of frames that evolves by steps: each frame equals the previous one or is
reached from it by one step. -/
def FrameSeq (Φ : Nat → Frame n FGP ACP) : Prop :=
  ∀ i, Φ (i + 1) = Φ i ∨ ∃ B, FrameStep (Φ i) B (Φ (i + 1))

theorem frameSeq_iff {Φ : Nat → Frame n FGP ACP} : FrameSeq Φ ↔
    ∀ i, Φ (i + 1) = Φ i ∨ ∃ B, FrameStep (Φ i) B (Φ (i + 1)) := by rfl

/-- A frame sequence inside `U`: it evolves by steps, its first frame is rooted, and all its
trees lie in the coherent set `U` (at a node, the accepted blocks of the run). Frames alone allow
a block that left the tree to come back under a reused root; `U` excludes it. -/
structure FrameSeqIn (Φ : Nat → Frame n FGP ACP) (U : Set (Block n FGP ACP)) : Prop where
  /-- Each frame equals the previous one or is reached from it by one step. -/
  seq : FrameSeq Φ
  /-- The first frame is rooted. -/
  rooted : (Φ 0).Rooted
  /-- Every tree lies in `U`. -/
  subset : ∀ i, (Φ i).tree ⊆ U
  /-- `U` is coherent. -/
  coherent : Coherent U

end Consensus.Goldilocks

end

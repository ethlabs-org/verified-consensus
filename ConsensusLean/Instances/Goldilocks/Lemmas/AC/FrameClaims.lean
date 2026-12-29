module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Frame

public section

/-! # Goldilocks: proof-side frame claims

Transcribed from `specs/goldilocks/tex/goldilocks-claims.tex`, the
frame-level consequences of nodes G0.3 (frame) and G0.4 (frame), against `Spec/Frame`:

* G0.4 (frame): in a well-formed frame `viable_ancestor(Φ, B)` exists and is unique for
  `B ∈ Φ.tree`, and it is `B` itself when `B` is viable or `B ⪯ Φ.F`; the viable tree of a
  set is closed under ancestors down to `F` within that set; the tree is parent-closed
  down to `Φ.F`.
* G0.3 (frame): a step adds exactly the new block; along a sequence of frames that evolves by
  steps, a block of an earlier tree that extends a later finalized tip is in the later tree,
  a block that leaves the tree never returns, and each block enters at most once.

The sequence statements are about the blocks of all the frames of the sequence, so they assume
that the union of the trees lies in one coherent set `U` (at a node, the accepted tree: its
roots are injective by the duplicate-root test of `fg_on_block`, and slots increase by the
assertion of `state_transition`), and that the first frame is rooted. `FrameNeverReturns` needs
both: without coherence a block that left comes back under a reused root, and without the rooted
first frame a block of the first tree whose parent is missing leaves and comes back once the
parent arrives (`ConsensusLeanTest/Goldilocks/Frame/Rejection.lean`:
`frameNeverReturns_needs_coherent`, `frameNeverReturns_needs_rooted`). `FrameEntersOnce` needs
coherence (`frameEntersOnce_needs_coherent`). Every frame after a step is rooted at its new
`Φ.F`, so a block added by a step cannot be added again; `frame_statements` proves it through
`FrameNeverReturns`, which uses both premises. These claims and their sequence vocabulary live
outside the trusted surface; `FrameStatements` assembles their proofs. -/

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

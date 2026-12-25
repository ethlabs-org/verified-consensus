module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Growing
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Trace
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Trace
public import ConsensusLean.Instances.Goldilocks.Spec.Common.Params
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Store.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Honest
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Window
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Frame
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Handlers

public section

/-! # Two honest nodes agree on a block

Nodes that hold the same block give it the same chain state and ancestry, so one accepts what the
other accepted. -/

/-! ## The FG state of a block at independently honest observations -/

namespace Consensus.Goldilocks.Store.Growing

variable {P : Params} {ACP : Type} {acp₀ : ACP} {H : Time → Set (Fin P.n)}
  {U : Set (NodeBlock P ACP)} {tr : FGTrace P ACP}

/-- A store observed while its node is honest is reachable, and its blocks lie in `U`. -/
private theorem observed (hr : Consensus.Goldilocks.Growing.FGLocalRun acp₀ H U tr)
    {y : Fin P.n} {d : Time} (hd : 0 ≤ d) (hy : y ∈ H d) {i : Nat}
    (hi : ∀ k < i, tr.time k ≤ d) : (tr.store y i).Reachable acp₀ ∧ (tr.store y i).tree ⊆ U := by
  rw [show tr.store y i = FGTrace.store (tr.upTo d) y i from
    congrArg _ (Trace.upTo_state tr y hi).symm]
  exact ⟨store_reachable (hr.upTo hd) hy i, (hr.upTo hd).tree_subset y hy i⟩

/-- Nodes need only be honest through their own observations, not through a common horizon. -/
theorem σ_eq_of_held (hr : Consensus.Goldilocks.Growing.FGLocalRun acp₀ H U tr)
    {y z : Fin P.n} {d e : Time} (hd : 0 ≤ d) (he : 0 ≤ e)
    (hy : y ∈ H d) (hz : z ∈ H e) {i j : Nat}
    (hi : ∀ k < i, tr.time k ≤ d) (hj : ∀ k < j, tr.time k ≤ e)
    {B : NodeBlock P ACP} (hBy : B ∈ (tr.store y i).tree)
    (hBz : B ∈ (tr.store z j).tree) : (tr.store y i).σ B.root = (tr.store z j).σ B.root :=
  have ⟨ry, sy⟩ := observed hr hd hy hi
  have ⟨rz, sz⟩ := observed hr he hz hj
  ProtocolBlocks.σ_eq_of_mem ry rz hr.coherent.1 sy sz hBy hBz

/-- Ancestry transfers between observations honest at their respective horizons. -/
theorem anc_transfer (hr : Consensus.Goldilocks.Growing.FGLocalRun acp₀ H U tr)
    {y z : Fin P.n} {d e : Time} (hd : 0 ≤ d) (he : 0 ≤ e)
    (hy : y ∈ H d) (hz : z ∈ H e) {i j : Nat}
    (hi : ∀ k < i, tr.time k ≤ d) (hj : ∀ k < j, tr.time k ≤ e)
    {A B : NodeBlock P ACP} (h : (tr.store y i).Anc A B)
    (hB : B ∈ (tr.store z j).tree) : (tr.store z j).Anc A B :=
  have ⟨rz, sz⟩ := observed hr he hz hj
  ProtocolBlocks.anc_of_anc_universe rz hr.coherent sz (h.mono (observed hr hd hy hi).2) hB

end Consensus.Goldilocks.Store.Growing

/-! ## FG acceptance of a delivered honest block

A block held by an honest node is accepted by `fg_on_block` at another honest node that holds
its parent below its own finalized tip: the parent's chain state is the same at both nodes, so
the state transition that succeeded at the first succeeds at the second. Accepting a block keeps
the finalized tip below it, so a chain of carried ancestors, oldest first, is accepted one block
at a time. -/

namespace Consensus.Goldilocks

namespace Store

variable {P : Params} {ACP : Type}

/-- `fg_on_block` accepts a new block whose parent is held, whose transition from the parent's
state succeeds, and that extends the finalized tip. -/
theorem onBlock_of_transition {dst : Store P ACP} {B : NodeBlock P ACP} {pr : Nat}
    {σ' : FG.ChainState P.n} (hparent : B.parent = some pr) (hnew : dst.blocks B.root = none)
    (hheld : (dst.blocks pr).isSome)
    (htransition : P.fg.stateTransition (dst.σ pr) B.fgView = some σ')
    (hanc : Goldilocks.Anc (insert B dst.tree) dst.F B) :
    ∃ dst', dst.onBlock B = some dst' := by
  obtain ⟨parent, hparentHeld⟩ := Option.isSome_iff_exists.mp hheld
  unfold onBlock
  simp only [hparent, hnew, hparentHeld, Option.isSome_none, Option.isNone_some,
    Bool.false_eq_true, hanc, not_true_eq_false, or_self, ↓reduceIte, htransition]
  exact ⟨_, rfl⟩

/-- The parent edge extends the finalized ancestry to the new block. -/
theorem anc_insert_of_parent {st : Store P ACP} {B D : NodeBlock P ACP}
    (hD : D ∈ st.tree) (hFD : st.Anc st.F D) (hpar : B.parent = some D.root) :
    Goldilocks.Anc (insert B st.tree) st.F B :=
  (Goldilocks.Anc.mono (Set.subset_insert _ _) hFD).tail
    ⟨Set.mem_insert_of_mem _ hD, Set.mem_insert _ _, hpar⟩

/-- **A block accepted by one reachable store is accepted by another** that holds its parent,
does not hold it yet, has it above its finalized tip, and agrees with the first on shared
roots: the parent's chain state is the same in both, so the transition succeeds. -/
theorem onBlock_accepts_of_accepted {acp₀ : ACP} {st st' : Store P ACP}
    (hr : st.Reachable acp₀) (hr' : st'.Reachable acp₀)
    (hSame : ∀ X ∈ st.tree, ∀ Y ∈ st'.tree, X.root = Y.root → X = Y)
    {B : NodeBlock P ACP} {pr : Nat} (hp : B.parent = some pr) (hP : (st.blocks pr).isSome)
    (hnew : st.blocks B.root = none) (hF : Goldilocks.Anc (insert B st.tree) st.F B)
    (hacc : (st'.onBlock B).isSome) : (st.onBlock B).isSome := by
  obtain ⟨st'', h''⟩ := Option.isSome_iff_exists.mp hacc
  obtain ⟨pr', σ', hp', -, hP', -, hσ', -⟩ := onBlock_eq_some h''
  obtain rfl : pr' = pr := Option.some.inj (hp'.symm.trans hp)
  obtain ⟨X, hX⟩ := Option.isSome_iff_exists.mp hP
  obtain ⟨X', hX'⟩ := Option.isSome_iff_exists.mp hP'
  have hXr : X.root = pr' := hr.blocks_root hX
  have hX'r : X'.root = pr' := hr'.blocks_root hX'
  have hXt : X ∈ st.tree := by
    change st.blocks X.root = some X
    rw [hXr]; exact hX
  have hX't : X' ∈ st'.tree := by
    change st'.blocks X'.root = some X'
    rw [hX'r]; exact hX'
  obtain rfl : X = X' := hSame X hXt X' hX't (hXr.trans hX'r.symm)
  have hσ := σ_eq_of_shared hr hr' hSame hXt hX't
  rw [hXr] at hσ
  obtain ⟨dst', h⟩ := onBlock_of_transition hp hnew hP (hσ ▸ hσ') hF
  rw [h]; rfl

end Store

end Consensus.Goldilocks

end

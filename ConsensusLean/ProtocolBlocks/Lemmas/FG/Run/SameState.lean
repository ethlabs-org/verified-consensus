module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Growing
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Trace
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Trace
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Store.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.FixedFaults
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Honest
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Window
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

/-- Nodes need only be honest through their own observations, not through a common horizon. -/
theorem σ_eq_of_held (hr : Consensus.Goldilocks.Growing.FGLocalRun acp₀ H U tr)
    {y z : Fin P.n} {d e : Time} (hd : 0 ≤ d) (he : 0 ≤ e)
    (hy : y ∈ H d) (hz : z ∈ H e) {i j : Nat}
    (hi : ∀ k < i, tr.time k ≤ d) (hj : ∀ k < j, tr.time k ≤ e)
    {B : NodeBlock P ACP} (hBy : B ∈ (tr.store y i).tree)
    (hBz : B ∈ (tr.store z j).tree) : (tr.store y i).σ B.root = (tr.store z j).σ B.root := by
  have hsi := Trace.upTo_state tr y hi
  have hsj := Trace.upTo_state tr z hj
  have ry := hr.upTo hd
  have rz := hr.upTo he
  have hgz := (accepted_tree P ACP acp₀ _ (Store.store_reachable rz hz j)).2.2.2
  have hg := (accepted_tree P ACP acp₀ _ (Store.store_reachable ry hy i)).2.2.2
  have hBy' : B ∈ (FGTrace.store (tr.upTo d) y i).tree := by
    simpa only [FGTrace.store, hsi] using hBy
  have hBz' : B ∈ (FGTrace.store (tr.upTo e) z j).tree := by
    simpa only [FGTrace.store, hsj] using hBz
  suffices (FGTrace.store (tr.upTo d) y i).σ B.root =
      (FGTrace.store (tr.upTo e) z j).σ B.root by
    simpa only [FGTrace.store, hsi, hsj] using this
  have hchain := hg B hBy'
  clear hBy hBz hBy' hg
  induction hchain with
  | refl =>
    rw [show (P.genesisBlock acp₀).root = P.genesisRoot from rfl,
      Store.σ_genesis ry hy, Store.σ_genesis rz hz]
  | @tail W' W _ hpar ih =>
    obtain ⟨h1, h2, hp⟩ := hpar
    have hW'z : W' ∈ (FGTrace.store (tr.upTo e) z j).tree := by
      rcases Relation.ReflTransGen.cases_tail (hgz W hBz') with heq | ⟨Z, -, hZ, -, hZp⟩
      · rw [heq] at hp
        cases hp
      · obtain rfl : Z = W' := hr.coherent.1 (rz.tree_subset z hz j hZ)
          (ry.tree_subset y hy i h1) (Option.some.inj (hZp.symm.trans hp))
        exact hZ
    have hs := Store.step_σ ry hy h2 hp
    rw [ih hW'z, Store.step_σ rz hz hBz' hp] at hs
    exact (Option.some.inj hs).symm

/-- Ancestry transfers between observations honest at their respective horizons. -/
theorem anc_transfer (hr : Consensus.Goldilocks.Growing.FGLocalRun acp₀ H U tr)
    {y z : Fin P.n} {d e : Time} (hd : 0 ≤ d) (he : 0 ≤ e)
    (hy : y ∈ H d) (hz : z ∈ H e) {i j : Nat}
    (hi : ∀ k < i, tr.time k ≤ d) (hj : ∀ k < j, tr.time k ≤ e)
    {A B : NodeBlock P ACP} (h : (tr.store y i).Anc A B)
    (hB : B ∈ (tr.store z j).tree) : (tr.store z j).Anc A B := by
  have ry := hr.upTo hd
  have rz := hr.upTo he
  have hsi := Trace.upTo_state tr y hi
  have hsj := Trace.upTo_state tr z hj
  have h' : (FGTrace.store (tr.upTo d) y i).Anc A B := by
    simpa only [FGTrace.store, hsi] using h
  have hB' : B ∈ (FGTrace.store (tr.upTo e) z j).tree := by
    simpa only [FGTrace.store, hsj] using hB
  suffices (FGTrace.store (tr.upTo e) z j).Anc A B by
    simpa only [FGTrace.store, hsj] using this
  clear h hB
  induction h' with
  | refl => exact .refl
  | tail _ hYB ih =>
    obtain ⟨Z, hZ⟩ := Store.parent_held rz hz hB' hYB.2.2
    obtain rfl : Z = _ := hr.coherent.1 (rz.tree_subset z hz j hZ.1)
      (ry.tree_subset y hy i hYB.1) (Option.some.inj (hZ.2.2.symm.trans hYB.2.2))
    exact (ih hZ.1).tail hZ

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

/-- **The chain state of a shared block is the same in two reachable stores** whose blocks
agree on shared roots. -/
theorem σ_eq_of_shared {acp₀ : ACP} {st st' : Store P ACP} (hr : st.Reachable acp₀)
    (hr' : st'.Reachable acp₀) (hSame : ∀ X ∈ st.tree, ∀ Y ∈ st'.tree, X.root = Y.root → X = Y)
    {B : NodeBlock P ACP} (hB : B ∈ st.tree) (hB' : B ∈ st'.tree) :
    st.σ B.root = st'.σ B.root := by
  have hg := (accepted_tree P ACP acp₀ _ hr).2.2.2
  have hg' := (accepted_tree P ACP acp₀ _ hr').2.2.2
  have hchain := hg B hB
  clear hB
  induction hchain with
  | refl =>
    rw [show (P.genesisBlock acp₀).root = P.genesisRoot from rfl, hr.σ_genesis, hr'.σ_genesis]
  | @tail W' W _ hpar ih =>
    obtain ⟨h1, h2, hp⟩ := hpar
    have hW' : W' ∈ st'.tree := by
      rcases Relation.ReflTransGen.cases_tail (hg' W hB') with heq | ⟨Z, -, hZ, -, hZp⟩
      · rw [heq] at hp
        cases hp
      · obtain rfl : W' = Z := hSame W' h1 Z hZ (Option.some.inj (hp.symm.trans hZp))
        exact hZ
    obtain ⟨X, hX, hXr, hs⟩ := hr.step_σ h2 hp
    obtain ⟨X', hX', hX'r, hs'⟩ := hr'.step_σ hB' hp
    rw [← (show W'.root = _ from rfl), ← ih hW'] at hs'
    rw [hs] at hs'
    exact Option.some.inj hs'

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

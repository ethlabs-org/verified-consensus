module
public import ConsensusLean.ProtocolBlocks.Lemmas.Growing.FG.Run
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Window
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.HeldChains

public section

/-! # The FG state of a block at independently honest observations -/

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

end

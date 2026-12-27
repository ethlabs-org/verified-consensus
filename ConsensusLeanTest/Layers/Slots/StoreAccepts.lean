module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers
import ConsensusLean.Instances.Goldilocks.Lemmas.Common.StatementsBundle
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Certificates
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

public section

/-! # What today's store does with a block that it accepts

`accept_eq` says which block it goes by after it, and which root it has, read in the store after
it. -/

namespace Consensus.Goldilocks.Store

open ProtocolBlocks

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st st' : Store P ACP}
  {B : NodeBlock P ACP}

open Classical in
/-- `update_finality`, written out for a state that holds the two blocks. -/
private theorem updateFinality_eq (st : Store P ACP)
    (σ : FG.ChainState P.n) {X Y : NodeBlock P ACP} (hX : st.blocks σ.J = some X)
    (hY : st.blocks σ.F = some Y) :
    let s := st.updateFinality σ
    let p := st.Anc st.F X ∧ LexLt (st.hj, st.J.root) (σ.hj, σ.J)
    let q := st.Anc st.F Y ∧ st.F ≠ Y ∧ s.Anc Y s.J ∧ s.HasViableDescendant Y
    (p → s.J = X ∧ s.hj = σ.hj) ∧ (¬ p → s.J = st.J ∧ s.hj = st.hj) ∧
      (q → s.F = Y) ∧ (¬ q → s.F = st.F) := by
  intro s p
  have key : ∃ s₂ : Store P ACP, s₂.blocks = st.blocks ∧ s₂.F = st.F ∧
      (p → s₂.J = X ∧ s₂.hj = σ.hj) ∧ (¬ p → s₂.J = st.J ∧ s₂.hj = st.hj) ∧
      s = match s₂.blocks σ.F with
        | some X => if s₂.Anc s₂.F X ∧ s₂.F ≠ X ∧ s₂.Anc X s₂.J ∧ s₂.HasViableDescendant X
            then { s₂ with F := X } else s₂
        | none => s₂ := by
    refine ⟨_, ?_, ?_, ?_, ?_, rfl⟩ <;> dsimp only <;> rw [hX] <;> dsimp only <;>
      split_ifs with h
    · rfl
    · rfl
    · rfl
    · rfl
    · exact fun _ => ⟨rfl, rfl⟩
    · exact fun hp => absurd hp h
    · exact fun hp => absurd h hp
    · exact fun _ => ⟨rfl, rfl⟩
  obtain ⟨s₂, hb, hF, hJ, hj, e⟩ := key
  have hA : s₂.Anc = st.Anc := by unfold Store.Anc tree; rw [hb]
  have hY' : s₂.blocks σ.F = some Y := hb ▸ hY
  rw [hY'] at e
  dsimp only at e
  rw [hF, congrFun (congrFun hA _) _] at e
  by_cases h : st.Anc st.F Y ∧ st.F ≠ Y ∧ s₂.Anc Y s₂.J ∧ s₂.HasViableDescendant Y
  · rw [ite_eq_left h] at e
    rw [e]
    exact ⟨hJ, hj, fun _ => rfl, fun hq => absurd h hq⟩
  · rw [ite_eq_right h] at e
    rw [e]
    exact ⟨hJ, hj, fun hq => absurd hq h, fun _ => hF⟩

/-- **What accepting a block does**, read in the state after it. `X` and `Y` are the blocks that the
chain of `B` has justified and finalized last. -/
theorem accept_eq (hr : st.Reachable acp₀) (h : st.onBlock B = some st') :
    st'.tree = insert B st.tree ∧ st.blocks B.root = none ∧ st'.Anc st.F B ∧
      ∃ X ∈ st'.tree, ∃ Y ∈ st'.tree, X.root = (st'.σ B.root).J ∧ Y.root = (st'.σ B.root).F ∧
        let p := st'.Anc st.F X ∧ LexLt (st.hj, st.J.root) ((st'.σ B.root).hj, X.root)
        let q := st'.Anc st.F Y ∧ st.F ≠ Y ∧ st'.Anc Y st'.J ∧ st'.HasViableDescendant Y
        (p → st'.J = X ∧ st'.hj = (st'.σ B.root).hj) ∧ (¬ p → st'.J = st.J ∧ st'.hj = st.hj) ∧
          (q → st'.F = Y) ∧ (¬ q → st'.F = st.F) := by
  have hr' : st'.Reachable acp₀ := hr.tail (.inl ⟨B, h⟩)
  have ht := (tree_grows P ACP acp₀ st hr).1 B st' h
  obtain ⟨-, ⟨Y, hY, hYr, -⟩, ⟨X, hX, hXr, -⟩⟩ :=
    entry_state_of_source P ACP acp₀ st' hr' B (ht ▸ .inl rfl)
  obtain ⟨pr, σ', -, hnew, -, hF, -, e⟩ := onBlock_eq_some h
  rw [← ht] at hF
  refine ⟨ht, hnew, hF, X, hX, Y, hY, hXr, hYr, ?_⟩
  generalize hs : ({ st with
    blocks := Function.update st.blocks B.root (some B)
    σ := Function.update st.σ B.root σ' } : Store P ACP) = s at e
  obtain ⟨atts, he⟩ := addAtts_eq (s.updateFinality σ') B.fgPayload
  obtain ⟨hb, hσ, -⟩ := s.updateFinality_spec σ'
  rw [he] at e
  have hb' : st'.blocks = s.blocks := by rw [e]; exact hb
  have hσ' : st'.σ B.root = σ' := by
    rw [e]
    change (s.updateFinality σ').σ B.root = σ'
    rw [hσ, ← hs]
    exact Function.update_self ..
  have hA : s.Anc = st'.Anc := by unfold Store.Anc tree; rw [hb']
  rw [hσ'] at hXr hYr ⊢
  have key := s.updateFinality_eq σ' (X := X) (Y := Y)
    (by rw [← hb', ← hXr]; exact hX) (by rw [← hb', ← hYr]; exact hY)
  rw [hA, ← hXr] at key
  subst hs
  rw [e] at key ⊢
  exact key

/-- Before a store has a justified block, it goes by genesis. -/
theorem J_root (hr : st.Reachable acp₀) (h0 : st.hj = 0) : st.J.root = P.genesisRoot := by
  obtain ⟨-, -, -, ⟨A, hA, hJ, hj⟩, -⟩ := cache_invariants _ _ _ _ hr
  exact hJ.symm.trans
    ((FG.chain_invariants _ _ _ (held_certified hr hA).1).2.2.2.1 (hj.trans h0))

end Consensus.Goldilocks.Store
end

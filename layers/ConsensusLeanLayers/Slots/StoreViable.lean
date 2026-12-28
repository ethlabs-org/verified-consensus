module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Frame
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # A store always has a head

Above the finalized block of a store there is always a block that may be the head, whatever faulty
validators do. The reason is that a store takes only blocks above its finalized block, and moves it
only below such a block. -/

set_option linter.style.longLine false

namespace Consensus.Goldilocks.Store

variable {P : Params} {ACP : Type} {acp₀ : ACP} {st st' : Store P ACP}

/-- The finalized block moves only below a block that may be the head. -/
private theorem finality_moves (st : Store P ACP) (σ : FG.ChainState P.n) :
    (st.updateFinality σ).F = st.F ∨ (st.updateFinality σ).HasViableDescendant (st.updateFinality σ).F := by
  classical
  have last : ∀ u : Store P ACP, let v := match u.blocks σ.F with
      | some X => if u.Anc u.F X ∧ u.F ≠ X ∧ u.Anc X u.J ∧ u.HasViableDescendant X then { u with F := X } else u
      | none => u
      v.F = u.F ∨ v.HasViableDescendant v.F := by
    intro u
    dsimp only
    split
    · split_ifs with h
      · exact .inr h.2.2.2
      · exact .inl rfl
    · exact .inl rfl
  unfold updateFinality
  refine (last _).imp_left fun e => e.trans ?_
  split <;> (try split_ifs) <;> rfl

private theorem viable_step (hr : st.Reachable acp₀) (h : st.HasViableDescendant st.F) {B : NodeBlock P ACP} (hB : st.onBlock B = some st') : st'.HasViableDescendant st'.F := by
  have hr' : st'.Reachable acp₀ := hr.tail (.inl ⟨B, hB⟩)
  obtain ⟨pr, σ', -, hn, -, hFB, -, rfl⟩ := onBlock_eq_some hB
  generalize hs : ({ st with blocks := Function.update st.blocks B.root (some B), σ := Function.update st.σ B.root σ' } : Store P ACP) = s at hr' ⊢
  obtain ⟨atts, he⟩ := (s.updateFinality σ').addAtts_eq B.fgPayload
  rw [he] at hr' ⊢
  obtain ⟨hb, hσ, -, hm, hJ, hF⟩ := s.updateFinality_spec σ'
  generalize hu : s.updateFinality σ' = u at hr' hb hσ hm hJ hF ⊢
  have sF : s.F = st.F := by rw [← hs]
  have sJ : s.J = st.J := by rw [← hs]
  have sj : s.hj = st.hj := by rw [← hs]
  have sm : s.hmax = st.hmax := by rw [← hs]
  have sb : s.blocks = Function.update st.blocks B.root (some B) := by rw [← hs]
  have sσ : s.σ = Function.update st.σ B.root σ' := by rw [← hs]
  have mem : ∀ C, C ∈ u.tree ↔ C = B ∨ C ∈ st.tree := by
    intro C
    change u.blocks C.root = some C ↔ C = B ∨ st.blocks C.root = some C
    rw [hb, sb]
    by_cases e : C.root = B.root
    · rw [e, Function.update_self, hn]
      exact ⟨fun h => .inl (Option.some.inj h).symm, fun h => h.elim (fun h => h ▸ rfl) nofun⟩
    · rw [Function.update_of_ne e]
      exact ⟨.inr, fun h => h.elim (fun h => absurd (congrArg _ h) e) id⟩
  have tree : u.tree = insert B st.tree := Set.ext fun C => (mem C).trans Set.mem_insert_iff.symm
  have sub : st.tree ⊆ u.tree := fun C hC => (mem C).2 (.inr hC)
  have σB : u.σ B.root = σ' := by rw [hσ, sσ, Function.update_self]
  -- the justified pair is below the height of the new block
  have hj : σ'.hj < σ'.h := by
    have := ProtocolBlocks.hj_lt_h hr' (B := B) ((mem B).2 (.inl rfl))
    rwa [show ({ u with atts := atts } : Store P ACP).σ B.root = σ' from σB] at this
  -- there is a viable block above the old root
  have key : ∃ W ∈ u.tree, u.Anc st.F W ∧ u.IsViable W := by
    rw [sm] at hm
    by_cases hB' : st.hmax ≤ σ'.h
    · exact ⟨B, (mem B).2 (.inl rfl), by unfold Store.Anc; rw [tree]; exact hFB, .inl (by rw [σB, hm]; exact max_le hB' le_rfl)⟩
    · obtain ⟨W, hW, hFW, hv⟩ := h
      have hm : u.hmax = st.hmax := hm.trans (max_eq_left (not_le.1 hB').le)
      have hWσ : u.σ W.root = st.σ W.root := by
        rw [hσ, sσ, Function.update_of_ne]
        intro e
        have : st.blocks W.root = some W := hW
        rw [e, hn] at this
        cases this
      refine ⟨W, sub hW, hFW.mono sub, ?_⟩
      rcases hv with hv | ⟨hv, hv'⟩
      · exact .inl (by rw [hm, hWσ]; exact hv)
      · refine .inr ⟨by rw [hm, hWσ]; exact hv, ?_⟩
        rcases hJ with ⟨e1, e2⟩ | ⟨-, e2, -⟩
        · rw [hm, e1, e2, sj, sJ]
          exact hv'.imp_right fun h => h.mono sub
        · left
          rw [hm, e2]
          omega
  have hmove := s.finality_moves σ'
  rw [hu] at hmove
  rcases hmove with e | h
  · change u.HasViableDescendant u.F
    rw [e, sF]; exact key
  · exact h

/-- **Above the finalized block of a store there is a block that may be the head.** -/
theorem hasViable (hr : st.Reachable acp₀) : st.HasViableDescendant st.F := by
  induction hr with
  | refl =>
    obtain ⟨hF, -, -, -, -, ⟨B, hB, h⟩, -⟩ := cache_invariants P ACP acp₀ _ (.refl : (Store.init (P := P) acp₀).Reachable acp₀)
    have one : ∀ C ∈ (Store.init (P := P) acp₀).tree, C = P.genesisBlock acp₀ := fun C hC => by
      change (if C.root = P.genesisRoot then some (P.genesisBlock acp₀) else none) = some C at hC
      split_ifs at hC
      exact (Option.some.inj hC).symm
    exact ⟨B, hB, by rw [one _ hF, one _ hB]; exact .refl, .inl h.ge⟩
  | tail hr hs ih =>
    rcases hs with ⟨B, hB⟩ | ⟨a, rfl⟩
    · exact viable_step hr ih hB
    · obtain ⟨atts, he⟩ := onAttestation_eq _ a
      rw [he]; exact ih

end Consensus.Goldilocks.Store
end

module
public import ConsensusLeanLayers.Slots.ChainMoves
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Transition

public section

/-! # A chain finalizes only what it justified

The state transition finalizes a pair only while it is pending, and the pending pair is the one that
the chain has justified last. So whatever a chain has finalized, one of its blocks has justified. -/

set_option linter.style.longLine false

namespace Consensus.Goldilocks.FG

/-- Where the finalized pair comes from, in one step. -/
private theorem step_from (gp : FGParams) {σ σ' : ChainState gp.n} {B : FGBlock gp.n} (h : gp.stateTransition σ B = some σ') :
    σ'.hF = σ.hF ∧ σ'.F = σ.F ∨ σ'.hF = σ.hj ∧ σ'.F = σ.J := by
  obtain ⟨F, hF, σ₁, rfl, hf, hc⟩ := QuorumStep.heightEvents_cases (gp.quorum.On σ.chain) gp.δt
    { B.atts.foldl ChainState.processAtt { σ with s := B.slot } with L := B.root, chain := σ.chain ++ [B] }
  rw [(gp.stateTransition_eq_some.1 h).2] at hc
  obtain ⟨f, p, t, he⟩ := ChainState.foldl_processAtt_eq { σ with s := B.slot } B.atts
  rw [he] at hc hf
  have hf' : hF = σ.hF ∧ F = σ.F ∨ hF = σ.hj ∧ F = σ.J := hf.imp And.symm fun h => ⟨h.2.1, h.1⟩
  rcases hc with ⟨-, hc⟩ | ⟨-, -, hc⟩ | ⟨-, -, hc⟩ <;> rw [hc] <;> exact hf'

end Consensus.Goldilocks.FG

namespace Consensus.Layers.Slots.Stepped
open Chain Goldilocks Finality

variable {V B : Type} [PartialOrder B] [OrderBot B] {gp : FG.FGParams} {key : Fin gp.n → V} {name : Nat → B} {chain : B → FG.ChainState gp.n}
  {votes : B → Set (FG.Att gp.n)} {slot : B → Nat} {f : Record V B} {justified : B → Option (Nat × B)}

/-- **What a chain has finalized, one of its blocks has justified.** -/
theorem finalized (H : Stepped gp key name chain votes slot) (F : ReadsStates name chain key votes f justified) (b : B) (p : Nat × B) (h : f.final b = some p) : ∃ a ≤ b, justified a = some p := by
  have key : ∀ b, (chain b).hF = 0 ∨ ∃ a ≤ b, (chain a).hj = (chain b).hF ∧ (chain a).J = (chain b).F := fun b => by
    let P : B → Prop := fun b => (chain b).hF = 0 ∨ ∃ a ≤ b, (chain a).hj = (chain b).hF ∧ (chain a).J = (chain b).F
    refine H.along (P := fun a b => P a → P b) (fun _ h => h) (fun a b c h hbc h0 => ?_) ⊥ b bot_le ?_
    · have up : P b → (chain c).hF = (chain b).hF ∧ (chain c).F = (chain b).F → P c := fun h1 ⟨e1, e2⟩ => by
        unfold P
        rw [e1, e2]
        exact h1.imp_right fun ⟨a, h1, h2⟩ => ⟨a, h1.trans hbc.le, h2⟩
      rcases H.step b c hbc with ⟨D, hD, -⟩ | ⟨e, -⟩
      · exact (FG.step_from gp hD).elim (up (h h0)) fun ⟨h1, h2⟩ => .inr ⟨b, hbc.le, h1.symm, h2.symm⟩
      · exact up (h h0) ⟨congrArg _ e, congrArg _ e⟩
    · exact .inl (by rw [H.start.1]; rfl)
  rw [F.final] at h
  split_ifs at h with h0
  cases h
  obtain ⟨a, ha, h1, h2⟩ := (key b).resolve_left h0.ne'
  exact ⟨a, ha, by rw [F.justified, ite_eq_left (h1 ▸ h0), h1, h2]⟩

end Consensus.Layers.Slots.Stepped
end

module
public import ConsensusLean.Instances.Goldilocks.TableRule.Spec
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Transition

public section

/-! # Facts about every mechanism -/

/-- The validators `faulty` hold less than the fraction `f` of a table, and somebody has weight. -/
abbrev Consensus.Valset.Below {V : Type} [Fintype V] (w : Weight V) (faulty : Finset V) (f : ℚ) :
    Prop :=
  0 < total w ∧ (mass w faulty : ℚ) < f * (total w : ℚ)

namespace Consensus.Goldilocks.FG.QuorumStep

/-- Equal tests give equal height events, whatever their decision procedures. -/
theorem heightEvents_test_congr {n : Nat} {Q Q' : Finset (Fin n) → Prop} [i : DecidablePred Q]
    [i' : DecidablePred Q'] (h : Q = Q') (δt : Nat) (σ : ChainState n) :
    heightEvents Q δt σ = heightEvents Q' δt σ := by
  subst h
  rw [Subsingleton.elim i i']

end Consensus.Goldilocks.FG.QuorumStep

namespace Consensus.Goldilocks.TableRule.Mechanism
open FG

variable (M : Mechanism) (gp : FGParams)

/-- Block by block. -/
theorem run_append (c : List (FGBlock gp.n)) (B : FGBlock gp.n) :
    M.run gp (c ++ [B]) = (M.run gp c).bind fun s =>
      (({ gp with quorum := M.rule s.2 } : FGParams).stateTransition s.1 B).map
        fun σ' => (σ', M.step s.2 s.1 σ') := by
  unfold Mechanism.run; rw [List.foldl_append]; rfl

/-- The state does not depend on the rule already in the parameters. -/
theorem run_rule (Q : QuorumRule gp.n) (c : List (FGBlock gp.n)) :
    M.run { gp with quorum := Q } c = M.run gp c := by
  induction c using List.reverseRecOn with
  | nil => rfl
  | append_singleton c B ih =>
    have h := M.run_append { gp with quorum := Q } c B
    rw [ih] at h
    exact h.trans (M.run_append gp c B).symm

/-- **Parameters that count with a mechanism's own rule exist.** -/
theorem quorum_rule (Q : QuorumRule gp.n) : M.quorum { gp with quorum := Q } = M.quorum gp := by
  have h : (M.quorum { gp with quorum := Q }).pass = (M.quorum gp).pass := by
    funext c A
    unfold quorum tables
    dsimp only
    have hr := M.run_rule gp Q c.dropLast
    rw [hr]
    cases M.run gp c.dropLast <;> rfl
  cases h1 : M.quorum { gp with quorum := Q }
  cases h2 : M.quorum gp
  simp only [h1, h2] at h
  subst h
  rfl

/-- The state of a chain records the chain. -/
theorem run_chain (c : List (FGBlock gp.n)) : ∀ s, M.run gp c = some s → s.1.chain = c := by
  induction c using List.reverseRecOn with
  | nil => intro s h; cases h; rfl
  | append_singleton c B ih =>
    intro s h
    rw [run_append] at h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨σ', hσ, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨-, rfl⟩ := FGParams.stateTransition_eq_some _ |>.mp hσ
    have hp' := ih p hp
    obtain ⟨F, hF, σ₁, rfl, -, hc⟩ := QuorumStep.heightEvents_cases
      ((M.rule p.2).On (p.1.chain ++ [B])) gp.δt
      { B.atts.foldl ChainState.processAtt { p.1 with s := B.slot } with
        L := B.root, chain := p.1.chain ++ [B] }
    rw [← hp']
    rcases hc with ⟨-, he⟩ | ⟨-, -, he⟩ | ⟨-, -, he⟩ <;> exact (congrArg (·.chain) he).trans rfl

end Consensus.Goldilocks.TableRule.Mechanism
end

module
public import ConsensusLean.Instances.Goldilocks.Dynasty.Spec.FG.State

public section

namespace Consensus.Goldilocks

/-- Today's targeted `state_transition` (`validAtt`, `processAtt`), which the stock Spec replaced
with the witnessed timeout and the dynasty transition keeps: the unit-weight bridge compares the
dynasty transition with it. -/
def FG.FGParams.targetedStateTransition (gp : FG.FGParams) (σ : FG.ChainState gp.n)
    (B : FG.FGBlock gp.n) : Option (FG.ChainState gp.n) :=
  if σ.s < B.slot ∧ ∀ a ∈ B.atts, a.WellFormed ∧ σ.validAtt a then
    some (gp.heightEvents
      { B.atts.foldl FG.ChainState.processAtt { σ with s := B.slot } with L := B.root })
  else none

namespace Dynasty

theorem unit_quorum_all_n (n k : Nat) :
    (0 < n ∧ 2 * n ≤ 3 * k) ↔ (0 < n ∧ (2 * n + 2) / 3 ≤ k) := by omega

theorem dualQuorum_unit {n : Nat} {App : Type} (c : Cfg n App) (hc : UnitCfg c)
    (hn : 0 < n) (A : Finset (Fin n)) :
    dualQuorum c A ↔ (2 * n + 2) / 3 ≤ A.card := by
  simp only [dualQuorum, quorum, hc.1, hc.2.1, total, mass, Consensus.unit]
  simp only [Finset.sum_const, Nat.nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin]
  omega

theorem rotate_unit {n : Nat} (s : ChainState n Unit) (hs : UnitCfg s.cfg)
    (t : FG.ChainState n) (B : FGBlock n) (slots : Nat → Nat) :
    UnitCfg (rotate (Registry.unit n) s t B slots) := by
  unfold rotate
  split
  · exact ⟨hs.2.1, hs.2.2, rfl⟩
  · exact hs

theorem bestFinal_unit {App : Type} (gp : FG.FGParams)
    (c : Cfg gp.n App) (hc : UnitCfg c)
    (s : FG.ChainState gp.n) : bestFinal c s = gp.bestFinal s := by
  unfold bestFinal FG.FGParams.bestFinal
  simp_rw [dualQuorum_unit c hc (by have := gp.hn; omega)]
  rfl

theorem heightEvents_unit {App : Type} (gp : FG.FGParams)
    (c : Cfg gp.n App) (hc : UnitCfg c)
    (s : FG.ChainState gp.n) : heightEvents gp c s = gp.heightEvents s := by
  unfold heightEvents finalizedCountingState JustificationGuard
    FG.FGParams.heightEvents FG.FGParams.finalizePrune
  rw [bestFinal_unit gp c hc]
  simp_rw [dualQuorum_unit c hc (by have := gp.hn; omega)]
  rfl

theorem stateTransition_unit (gp : FGParams) (s : ChainState gp.n gp.registry.App)
    (hc : UnitCfg s.cfg) (B : FGBlock gp.n) :
    (stateTransition gp s B).map ChainState.toChainState =
      gp.toFGParams.targetedStateTransition s.toChainState B.toFGBlock := by
  unfold stateTransition FG.FGParams.targetedStateTransition
  split
  · simp only [Option.map_some]
    exact congrArg some (heightEvents_unit gp.toFGParams s.cfg hc _)
  · rfl

end Dynasty

end Consensus.Goldilocks

end

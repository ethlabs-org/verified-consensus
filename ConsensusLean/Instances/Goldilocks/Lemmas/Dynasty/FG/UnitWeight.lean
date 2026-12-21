module
public import ConsensusLean.Instances.Goldilocks.Dynasty.Spec.FG.State

public section

namespace Consensus.Goldilocks.Dynasty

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

theorem bestFinal_unit {App : Type} (gp : FG.FGParams) [gp.StockRule]
    (c : Cfg gp.n App) (hc : UnitCfg c) (b : List (FG.FGBlock gp.n))
    (s : FG.ChainState gp.n) : bestFinal c s = FG.QuorumStep.bestFinal (gp.quorum.On b) s := by
  unfold bestFinal FG.QuorumStep.bestFinal
  simp_rw [dualQuorum_unit c hc (by have := gp.hn; omega), gp.on_iff]
  rfl

theorem heightEvents_unit {App : Type} (gp : FG.FGParams) [gp.StockRule]
    (c : Cfg gp.n App) (hc : UnitCfg c) (b : List (FG.FGBlock gp.n)) (s : FG.ChainState gp.n) :
    heightEvents gp c s = FG.QuorumStep.heightEvents (gp.quorum.On b) gp.δt s := by
  unfold heightEvents finalizedCountingState JustificationGuard
    FG.QuorumStep.heightEvents FG.QuorumStep.finalizePrune FG.QuorumStep.justifies
    FG.QuorumStep.timesOut
  rw [bestFinal_unit gp c hc b]
  simp_rw [dualQuorum_unit c hc (by have := gp.hn; omega), gp.on_iff]
  rfl

theorem stateTransition_unit (gp : FGParams) [gp.toFGParams.StockRule] (s : ChainState gp.n gp.registry.App)
    (hc : UnitCfg s.cfg) (B : FGBlock gp.n) :
    (stateTransition gp s B).map ChainState.toChainState =
      gp.toFGParams.stateTransition s.toChainState B.toFGBlock := by
  unfold stateTransition FG.FGParams.stateTransition
  split
  · simp only [Option.map_some]
    exact congrArg some (heightEvents_unit gp.toFGParams s.cfg hc _ _)
  · rfl

end Consensus.Goldilocks.Dynasty

end

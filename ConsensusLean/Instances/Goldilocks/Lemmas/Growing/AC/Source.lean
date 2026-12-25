module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Base
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Compatible
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Nodes
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Opponents
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Requirements
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Source age at an honest call

The source's lock history is local to the caller, so retention at the call preserves it.
-/

namespace Consensus.Goldilocks.AC.Growing

private theorem source_age_const (sp : ACParams)
    {FGP : Type} {H : Set (Fin sp.n)}
    {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP}
    (hrun : ACLocalRun (goldilocksAC sp FGP) H U tr)
    (τ : Time) (x : Fin sp.n) (i : Nat) (ℓ : ACLabel (goldilocksAC sp FGP))
    (C : Blk sp.n FGP) (hx : x ∈ H) (hto : ToFGAt tr x i ℓ C)
    (hslot : sp.slot τ + 3 ≤ sp.slot (tr.time i)) :
    (∃ j ≤ i, ∃ s' B' CV', FastLockAt tr x j s' B' CV' ∧ τ < tr.time j ∧
      sp.slot (tr.time i) ≤ s' + 2 ∧ Anc U C B') ∨
    FallbackSourceAt sp (tr.state x i) ℓ.frame (tr.time i) C := by
  sorry

theorem source_age (sp : ACParams) : SourceAge sp := by
  intro FGP H U tr hr τ x i ℓ C hx hto hslot
  rcases source_age_const sp
      (hr.upTo (hr.time_nonneg i)) τ x i ℓ C hx
      ((upTo_toFGAt hr.time_mono).mpr ⟨le_rfl, hto⟩) hslot with
    ⟨j, hji, s, B, CV, hfl, ht, hs, hanc⟩ | ⟨D, hD, hnf, hdeep⟩
  · exact Or.inl ⟨j, hji, s, B, CV, (upTo_fastLockAt hr.time_mono).mp hfl |>.2, ht, hs, hanc⟩
  · rw [Trace.upTo_state tr x fun k hk => hr.time_mono hk.le, Trace.upTo_time] at hnf hdeep
    exact Or.inr ⟨D, hD, hnf, hdeep⟩

end Consensus.Goldilocks.AC.Growing

end

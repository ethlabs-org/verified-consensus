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
  obtain ⟨hc, -, hC⟩ := hto
  obtain ⟨hΦ, hΦU⟩ := frameIn_of_callAt hrun hx hc
  obtain ⟨-, hfast | ⟨D, hD, hnf, hdeep⟩⟩ := toFG_source hΦ hC
  rotate_left
  · exact Or.inr ⟨D, hD, hnf, hdeep⟩
  left
  obtain ⟨hCv, l, hl, hlb, hlf, hls⟩ := hfast
  obtain ⟨l₀, hl₀, B₀, hB₀, hB₀r, -, rfl⟩ := hl
  obtain ⟨j, hj, B', CV', hfl, L, hL, hLr, hLB'⟩ :=
    fast_lock_provenance hrun (fun _ => voteStart_initial _) hx i l₀ hl₀ hlf
  have hU := hrun.coherent
  refine ⟨j, hj.le, l₀.slot, B', CV', hfl, ?_, hls, ?_⟩
  · by_contra hle
    have hmono := slot_mono sp (hrun.time_nonneg j) (not_lt.1 hle)
    have hjs : l₀.slot ≤ sp.slot (tr.time j) := by
      rcases hfl with ⟨ℓ', C', ⟨-, -, ht, -⟩, -⟩ | ⟨ℓ', A', -, hs, -⟩
      · exact_mod_cast (ts_le_iff_le_slot sp (hrun.time_nonneg j) l₀.slot).1
          (by rw [ht]; linarith [sp.toParams.hΔ])
      · exact hs.ge
    simp only at hls
    omega
  · obtain ⟨hvat, hva⟩ := viableAncestor_anc hΦ hB₀
    obtain rfl : C = ℓ.frame.viableAncestor B₀ := hΦ.coherent.1 hCv.1 hvat hlb.symm
    obtain rfl : L = B₀ := hU.1 hL (hΦU hB₀) (hLr.trans hB₀r.symm)
    exact (Anc.mono hΦU hva).trans hLB'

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

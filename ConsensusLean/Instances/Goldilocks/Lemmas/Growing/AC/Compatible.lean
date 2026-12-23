module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Relay
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.CommitteeRun
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Opponents
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.CompatibleSides
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.WriterCompatible
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Fast locks of one slot are compatible -/

namespace Consensus.Goldilocks.AC.Growing

variable {FGP : Type} {sp : ACParams}
  {tr : GTrace sp FGP} {H : Time → Set (Fin sp.n)}
  {U : Set (Blk sp.n FGP)} {proposer : Nat → Fin sp.n}

/-- Two historical locks are compatible even if their writers do not survive each other.
The shared honest validator in the optimistic case is chosen at the later write cut. -/
theorem fastLock_same_slot
    {ini} (hrun : ACRun proposer tr H U ini) (K : CommitteeDict sp.n)
    (hP : ∀ t, CommitteeP K (tr.upTo t) (H t))
    (hsize : ∀ σ, (K.committee σ).ncard = sp.committeeSize) {s : Nat}
    {w x : Fin sp.n} {i₀ j : Nat} {B D : Blk sp.n FGP} {CV CV' : Set (Vote sp.n)}
    (hw : w ∈ H (tr.time i₀)) (hfl : FastLockAt tr w i₀ s B CV)
    (hx : x ∈ H (tr.time j)) (hfl' : FastLockAt tr x j s D CV')
    (hsync : SyncACAt (goldilocksAC sp FGP) H U
      (sp.ts s) (sp.ts (s + 1 : Nat) + sp.Δ) tr)
    {d : Time} (hi₀ : OptimisticLockAt tr w i₀ s B CV → tr.time i₀ ≤ d)
    (hj : tr.time j ≤ d)
    (hf : 2 * (K.committee s ∩ (H d)ᶜ).ncard < sp.committeeSize) : Compatible U B D := by
  have hm := hrun.localRun.time_mono
  have hU := hrun.localRun.coherent
  have hPK : CommitteePAt K tr H := ⟨fun t y hy i hi σ v hv => (hP t).1 y hy i σ v
      (by rwa [Trace.upTo_state tr y hi]), fun y i ℓ A hy hp =>
    (hP _).2 y hy i ℓ A ((upTo_optimisticPoint hm).mpr ⟨le_rfl, hp⟩)⟩
  have hsvc : ServiceWindowBefore H U (sp.ts s) (sp.ts s + 6 * sp.Δ) tr := by
    have h5 := ts_add (sp := sp) s sp.Δ
    have le (y j τ) : τ + sp.Δ ≤ tr.deadline y j τ := by
      unfold ACTrace.deadline
      rcases tr.lastWake y j with _ | w
      exacts [le_rfl, add_le_add_left (le_max_left τ w) _]
    refine ⟨fun x i v hx hs ha y j ℓ hy hc hb hd => (messageServedBefore_iff _ _ _ _).mpr (.inl
      (hsync.1 x i v hx hs ha ?_ y j ℓ hy hc hd)), fun x i B hx hs ha y j ℓ hy hc hb hd =>
      hsync.2 x i B hx hs ha ?_ y j ℓ hy hc hd⟩ <;>
      linarith [le y j (tr.time i)]
  -- a fast lock is below a confirmation: itself, or the result of the update that wrote it
  have src {z k E EV} (hz : z ∈ H (tr.time k)) (h : FastLockAt tr z k s E EV) :
      ∃ F T p, Anc U E F ∧ SlotConfirmation tr H U sp.committeeSize s F z k T p ∧
        (p = none → OptimisticLockAt tr z k s E EV) := by
    rcases h with ⟨ℓ, F, hu, hF, hE, -⟩ | h
    · obtain ⟨p, h⟩ := confirmation_of_origin hrun hsvc le_rfl hPK (hsize s) hz
        (.inl ⟨ℓ, hu, hF, rfl⟩) hu.2.2.1.le
      have hU := (frameIn_of_call (hrun.upTo (hrun.localRun.time_nonneg k)).localRun hz
        ((upTo_updateAt hm).mpr ⟨le_rfl, hu⟩).1).2
      exact ⟨F, _, p, ((deepest_mem hE).1.1.2.2).mono hU, h,
        fun e => absurd (h.optimistic e).2 (by linarith [hu.2.2.1, sp.toParams.hΔ])⟩
    · exact ⟨E, _, _, .refl, OptimisticLockAt.confirmation hrun hz h, fun _ => h⟩
  obtain ⟨F, T, p, hBF, h, hp⟩ := src hw hfl
  obtain ⟨G, T', p', hDG, h', -⟩ := src hx hfl'
  rcases h.compatible hrun h' fun e _ => ⟨hPK, hsize s, d, hi₀ (hp e), hj, hf⟩ with h | h
  · exact anc_total hU (hBF.trans h) hDG
  · exact anc_total hU hBF (hDG.trans h)

end Consensus.Goldilocks.AC.Growing

end

module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolAt
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Carry
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Opponents
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Trivial
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Counted writer votes are supporters at a carrying vote

The writer `X` and the voter `y` are honest at their own cuts. Each validator counted by `X`'s
fast count for `C` (slot `s`) is a supporter of every ancestor `B` of `C` in `y`'s merged view of
slot `s + 1`, when `y` carries the counted votes and every merged vote of slot `s` is in `X`'s
pool or makes its validator an equivocator there (the writer-pool condition): the carried vote,
or the two votes of its validator that `y` holds instead, are merged votes, so the validator does
not equivocate there, and `AC.carried_supporter` on the prefix through `y`'s vote applies. -/

namespace Consensus.Goldilocks.AC.Growing

variable {FGP : Type} {sp : ACParams}
  {tr : GTrace sp FGP} {H : Time → Set (Fin sp.n)}
  {U : Set (Blk sp.n FGP)} {proposer : Nat → Fin sp.n}

/-- **Carrying a fast count carries its supporters** to each ancestor `B` of the counted block. -/
theorem carried_counted_supporters {ini} (hrun : ACRun proposer tr H U ini)
    {X y : Fin sp.n} {i₀ i s : Nat} (hX : X ∈ H (tr.time i₀)) (hy : y ∈ H (tr.time i))
    {B C : Blk sp.n FGP} {ℓX ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP}
    (hcX : tr.CallAt X i₀ ℓX) (hc : CastAt tr y i ℓ e) (hs : e.msg.slot = s + 1)
    (hBC : Anc U B C)
    (hcarry : CarryAt tr U y i e s (fastCounted sp (tr.state X i₀) ℓX.frame s C))
    (hviab : ViableAtVote ℓ e (s + 1) B)
    (hd : ∀ v ∈ (mergedVoteView sp e.readPoint ℓ.frame (s + 1)).votes, v.slot = s →
      v ∈ (tr.state X i₀).pool s ∨ v.val ∈ equivocators {w | w ∈ (tr.state X i₀).pool s}) :
    {w | ∃ v ∈ fastCounted sp (tr.state X i₀) ℓX.frame s C, v.val = w} ⊆
      supporters ℓ.frame (mergedVoteView sp e.readPoint ℓ.frame (s + 1)) s B := by
  have hrX := hrun.localRun.upTo (hrun.localRun.time_nonneg i₀)
  have hry := hrun.upTo (hrun.localRun.time_nonneg i)
  have hcX' := (Trace.upTo_callAt tr).mpr ⟨le_rfl, hcX⟩
  have hc' := upTo_castAt.mpr ⟨le_rfl, hc⟩
  have hU := hrun.localRun.coherent
  obtain ⟨hΦX, hΦXU⟩ := frameIn_of_call hrX hX hcX'
  obtain ⟨hΦ, _⟩ := frameIn_of_call hry.localRun hy hc'.1
  have hCt : B ∈ ℓ.frame.tree := hviab.elim (·.1.1) (mem_of_anc · hΦ.rooted.1)
  rintro w ⟨v, hv, rfl⟩
  obtain ⟨hvp, hvw, hvres, R, hR, hRr, hCR⟩ := id hv
  rw [← Trace.upTo_state tr X (d := tr.time i₀) fun _ hk => hrun.localRun.time_mono hk.le] at hvp
  have hvs := state_pool_slot sp hrX hrun.vstart hX i₀ s v hvp
  -- the validator has one vote in the merged view
  have hone : ∀ v₁ ∈ (mergedVoteView sp e.readPoint ℓ.frame (s + 1)).votes,
      ∀ v₂ ∈ (mergedVoteView sp e.readPoint ℓ.frame (s + 1)).votes,
      v₁.val = v.val → v₂.val = v.val → v₁ = v₂ := by
    intro v₁ h₁ v₂ h₂ hv₁ hv₂
    have hd v h := hd v h (merged_vote_slot hry.localRun hry.vstart hy hc' v h)
    by_contra hne
    rcases hd v₁ h₁ with h₁' | h₁'
    · rcases hd v₂ h₂ with h₂' | h₂'
      · exact hvw ⟨v₁, h₁', v₂, h₂', hne, hv₁, hv₂⟩
      · exact hvw (hv₂ ▸ h₂')
    · exact hvw (hv₁ ▸ h₁')
  obtain ⟨⟨Hd, hHd, hHdr, hHds⟩, -⟩ := resolutionTime_elim hvres
  obtain rfl : R = Hd := hΦX.coherent.1 hR hHd (hRr.trans hHdr.symm)
  obtain ⟨Hv, hHv, hHvr, hacc⟩ := hcarry.heads v hv
  obtain rfl : R = Hv := hU.1 (hΦXU hR) hHv (hRr.trans hHvr.symm)
  have hheld : HeldBefore e.readPoint v (sp.ts s + 3 * sp.Δ) := by
    rcases hcarry.holds v hv with h |
      ⟨v₁, v₂, h12, _, _, hv₁, hv₂, hs₁, hs₂, hh₁, hh₂⟩
    · exact h
    · have hm : ∀ u, u.slot = s → HeldBefore e.readPoint u (sp.ts s + 3 * sp.Δ) →
          u ∈ (mergedVoteView sp e.readPoint ℓ.frame (s + 1)).votes := by
        intro u hus hu
        refine Or.inl (List.mem_filter.mpr ⟨?_, ?_⟩)
        · simpa [hus] using hu.1
        · simpa [freeze] using hu.2
      exact absurd (hone v₁ (hm v₁ hs₁ hh₁) v₂ (hm v₂ hs₂ hh₂) hv₁ hv₂) h12
  have hT : sp.ts s + 3 * sp.Δ ≤ tr.time i := by
    have hslot : e.msg.slot = sp.slot (tr.time i) := (castAt_spec hry.localRun hy hc').2.1
    have h := (ts_le_iff_le_slot sp (hrun.localRun.time_nonneg i) (s + 1 : Nat)).mpr
      (by exact_mod_cast (hs ▸ hslot).le)
    rw [ts_succ] at h
    linarith [sp.toParams.hΔ]
  refine carried_supporter hry hy hc' hs hCt hvs hheld
    ⟨R, hHv, hRr, hvs ▸ hHds, hBC.trans (hCR.mono hΦXU), (hacc R .refl).imp_right
      fun ⟨k, hk, ht⟩ => ⟨k, (ACTrace.upTo_acceptAt (A := goldilocksAC sp FGP)).mpr
        ⟨ht.le.trans hT, hk⟩, ht⟩⟩
    fun ⟨x, hx, x', hx', hne, hxv, hx'v⟩ => hne (hone x hx x' hx' hxv hx'v)

end Consensus.Goldilocks.AC.Growing

end

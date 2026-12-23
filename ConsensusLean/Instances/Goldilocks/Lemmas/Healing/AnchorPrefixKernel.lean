module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Origin
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.ExpiryFloor
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Proposal-start lock provenance from AC execution and proposal causality -/

namespace Consensus.Goldilocks.Healing

open AC (ACParams Payload)

variable {FGP : Type} {sp : ACParams} {proposer : Nat → Fin sp.n}
  {H : Set (Fin sp.n)} {tr : AC.GTrace sp FGP}
  {U : Set (AC.Blk sp.n FGP)} {ini : Fin sp.n → AC.ACState sp.n}

/-- Proposal causality excludes same-slot optimistic locks; later update
timing excludes regular locks at or above the proposal slot. -/
theorem stored_lock_lt_of_proposal_cut (hac : AC.ACRun proposer tr H U ini)
    {K : AC.CommitteeDict sp.n} (hPK : AC.CommitteeP K tr H)
    {s i : Nat} (hcs2 : 2 * (K.committee s ∩ Hᶜ).ncard < sp.committeeSize)
    (hz : proposer s ∈ H) (hti : tr.time i = sp.ts s)
    {l : AC.Lock} (hl : l ∈ (tr.state (proposer s) i).locks)
    (hcut : ∀ {y k ell e}, y ∈ H → AC.CastAt tr y k ell e → e.msg.slot = s → i < k) :
    l.slot < s := by
  have hr := hac.localRun
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  by_contra hls
  obtain ⟨r, hri, D, ⟨CV, hopt⟩ | ⟨ellX, -, -, hrt, -⟩, -⟩ :=
    AC.lock_provenance (hr := hr) hac.vstart hz i l hl
  swap
  · have h3 : sp.ts s ≤ sp.ts l.slot := (AC.ts_le_iff sp).2 (by exact_mod_cast not_lt.1 hls)
    linarith only [hti, hΔ, hr.time_mono hri.le, hrt, h3]
  have hrs : sp.slot (tr.time r) ≤ s := by
    have ht := AC.slot_mono sp (hr.time_nonneg r) ((hr.time_mono hri.le).trans hti.le)
    rwa [AC.slot_of_mem sp s le_rfl (by
      simp only [ACParams.ts]; push_cast; linarith only [hΔ])] at ht
  obtain rfl : l.slot = s := by
    obtain ⟨-, -, -, hsl, -⟩ := id hopt
    omega
  -- three quarters of the committee, so an honest member, voted before the write
  obtain ⟨-, h34, _, _, -, -, hmem, hvote, hK⟩ :=
    AC.optimisticLockAt_spec hac hz hopt K fun σ => hPK.1 _ hz (r + 1) σ
  obtain ⟨_, ⟨v, hv, rfl⟩, hu⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (s := K.committee l.slot ∩ Hᶜ) (t := AC.voters CV) (by omega)
  have hvH : v.val ∈ H := by_contra fun h => hu ⟨hK ⟨v, hv, rfl⟩, h⟩
  obtain ⟨j, hj, e, ⟨ellv, hcv⟩, rfl⟩ := hvote v hv hvH
  have := hcut hvH hcv (hmem _ hv).2.1
  omega

private theorem unlocked_live_preimage {Phi : AC.Frm sp.n FGP}
    (hPhi : FrameOK Phi) {L : Set AC.Lock} (hwf : AC.LocksWF sp L) {t : Time} {s : Int}
    {V : AC.View sp.n} {X : AC.Blk sp.n FGP}
    (hX : X ∈ AC.liveLockBlocks sp (AC.unlock sp L Phi t s V) Phi t) :
    ∃ l ∈ AC.liveLocks sp L Phi t, ∃ B ∈ Phi.tree, B.root = l.block ∧
      sp.slot t ≤ l.slot + sp.k ∧ Phi.Anc X B := by
  obtain ⟨l', ⟨l, hl, B, hB, hBr, heq⟩, E, hE, hEr, hlive, rfl⟩ :=
    AC.mem_liveLockBlocks_of_wf hPhi (hwf.unlock Phi t s V) hX
  have hs : l'.slot = l.slot := by
    rw [heq]; split_ifs <;> rfl
  refine ⟨l, hl, B, hB, hBr, hs ▸ hlive, ?_⟩
  have hEB : Phi.Anc E B := by
    have hT := AC.unlockTarget_anc sp hPhi V s hB
    rw [heq] at hEr
    split_ifs at hEr
    · exact hPhi.coherent.1 hE hT.1 hEr ▸ hT.2
    · exact hPhi.coherent.1 hE hB (hEr.trans hBr.symm) ▸ .refl
  exact (AC.viableAncestor_anc hPhi hE).2.trans hEB

/-- An AC proposal start is the root or comes from an older pre-unlock
live lock. The geometric unlock preimage is independent of execution. -/
theorem actual_proposal_start_live_origin_of_cut (hac : AC.ACRun proposer tr H U ini)
    {K : AC.CommitteeDict sp.n} (hPK : AC.CommitteeP K tr H)
    {s₀ p i : Nat} (hcs2 : 2 * (K.committee p ∩ Hᶜ).ncard < sp.committeeSize)
    (hmargin : s₀ + sp.k ≤ p)
    {ell : ACLabel (AC.goldilocksAC sp FGP)} (hz : proposer p ∈ H)
    (hc : tr.CallAt (proposer p) i ell) (hti : tr.time i = sp.ts p)
    {d : DutyHead sp.n FGP (Payload sp.n)} {pay : Payload sp.n}
    (hd : (AC.acProposal sp (tr.state (proposer p) i) ell.frame (tr.time i)).2 = some (d, pay))
    (hcut : ∀ {y k ell e}, y ∈ H → AC.CastAt tr y k ell e → e.msg.slot = p → i < k) :
    d.start = ell.frame.F ∨
      ∃ l ∈ AC.liveLocks sp (tr.state (proposer p) i).locks ell.frame (tr.time i),
        s₀ ≤ l.slot ∧ l.slot < p ∧ ∃ B ∈ ell.frame.tree,
          B.root = l.block ∧ ell.frame.Anc d.start B := by
  have hr := hac.localRun
  have hPhi := (AC.frameIn_of_callAt hr hz hc).1
  obtain ⟨rfl, -⟩ := AC.acProposal_data hd
  apply Or.imp_right ?_ (AC.getAnchor_mem_union _ _).symm
  intro hlock
  obtain ⟨l, hl, B, hB, hBr, hlive, hstart⟩ :=
    unlocked_live_preimage hPhi (AC.locksWF_state hr hac.vstart hz i) hlock
  have hslot : sp.slot (tr.time i) = p := by
    rw [hti]
    exact AC.slot_of_mem sp p le_rfl (by
      simp only [ACParams.ts]; push_cast; linarith only [sp.toParams.hΔ])
  rw [hslot] at hlive
  obtain ⟨l₀, hl₀, hs, -⟩ := (AC.liveLocks_movesBack sp hPhi _ _ ) l hl
  have hold := stored_lock_lt_of_proposal_cut hac hPK hcs2 hz hti hl₀ hcut
  exact ⟨l, hl, by clear * - hmargin hlive; omega, by clear * - hs hold; omega, B, hB,
    hBr, hstart⟩

end Consensus.Goldilocks.Healing

end

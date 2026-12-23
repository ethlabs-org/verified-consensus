module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ConfirmationScore
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Committee
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Relay
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Compatible.Later
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Compatible.Same
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Opponents
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.SideCount

public section

/-! # Compatibility of historical fast locks with later honest votes -/

namespace Consensus.Goldilocks.AC.Growing

variable {FGP : Type} {sp : ACParams}
  {tr : GTrace sp FGP} {H : Time → Set (Fin sp.n)}
  {U : Set (Blk sp.n FGP)} {proposer : Nat → Fin sp.n}

private theorem update_side
    {ini} (hrun : ACRun proposer tr H U ini) {Y : Fin sp.n} {c s : Nat}
    (hY : Y ∈ H (tr.time c)) {D : Blk sp.n FGP} {CV : Set (Vote sp.n)}
    (hfl : FastUpdateAt tr Y c s D CV) :
    ∃ (ℓ : ACLabel (goldilocksAC sp FGP)) (S : Set (Fin sp.n)),
      tr.CallAt Y c ℓ ∧ tr.time c = sp.ts s + 6 * sp.Δ ∧
      (∀ k ≤ c, tr.RestartAt Y k → tr.time k ≤ sp.ts s) ∧
      sp.committeeSize ≤ 2 * S.ncard ∧
        (voters {v | v ∈ (tr.state Y c).pool s}).ncard < 2 * S.ncard ∧
      S ⊆ Relayed tr H U Y s D ∧
      ∀ u ∈ S, u ∉ equivocators {v | v ∈ (tr.state Y c).pool s} ∧
        ∃ v ∈ (tr.state Y c).pool s, v.val = u ∧ ∃ R ∈ U, R.root = v.head ∧ Anc U D R := by
  obtain ⟨ℓ, C, hu, hC, hD, rfl⟩ := hfl
  obtain ⟨ℓ', _, hc, ht, hrs, -⟩ := result_side hrun hY
    (show ResultAt tr Y c s C _ from ⟨ℓ, hu, hC, rfl⟩)
  -- Unlike the result side, the fast side counts supporters of the selected ancestor `D`.
  set T := {w | ∃ v ∈ fastCounted sp (tr.state Y c) ℓ.frame s D, v.val = w}
  have hfast : sp.committeeSize ≤ 2 * T.ncard := (deepest_mem hD).1.2.2.half_fastCounted
  have hmaj' : (voters {v | v ∈ (tr.state Y c).pool s}).ncard < 2 * T.ncard :=
    (deepest_mem hC).1.2.2.trans_le (Nat.mul_le_mul_left 2
      ((confirmationScore_antitone (deepest_mem hD).1.1.2.2).trans
        confirmationScore_le_fastCounted))
  have hr := hrun.upTo (hrun.localRun.time_nonneg c)
  have hm := hrun.localRun.time_mono
  have hstate : (tr.upTo (tr.time c)).state Y c = tr.state Y c :=
    Trace.upTo_state tr Y fun _ hk => hm hk.le
  have hΦU := (frameIn_of_call hr.localRun hY
    ((upTo_updateAt hm).mpr ⟨le_rfl, hu⟩).1).2
  refine ⟨ℓ', T, hc, ht, hrs, hfast, hmaj', ?_, ?_⟩
  · rintro u ⟨v, ⟨hvp, _, hres, R, hR, hRr, hDR⟩, rfl⟩
    rw [← hstate] at hvp hres
    have hvs := state_pool_slot sp hr.localRun hrun.vstart hY c s v hvp
    rw [relayed_iff]
    refine ⟨v, rfl, hvs, ⟨R, hΦU hR, hRr, Anc.mono hΦU hDR⟩, ?_⟩
    obtain ⟨k, hsend, h1, h2⟩ := admitted_of_held hr.localRun hrun.vstart hY hvs hvp le_rfl
      fun k _ hst => by
        have hlt := (resolutionTime_elim hres).2.2.1
        rw [hst] at hlt
        exact WithTop.coe_lt_coe.1 (WithBot.coe_lt_coe.1 hlt)
    obtain ⟨hkc, hsend⟩ := (ACTrace.upTo_sendOrAdmit hm).mp hsend
    exact ⟨k, hrun.localRun.antitone hkc hY, hsend, h1, h2⟩
  · rintro u ⟨v, ⟨hvp, hne, _, R, hR, hRr, hDR⟩, rfl⟩
    exact ⟨hne, v, hvp, rfl, R, hΦU hR, hRr, Anc.mono hΦU hDR⟩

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
  have hr := hrun.localRun
  have hU := hr.coherent
  have hf2 : 2 * (K.committee s ∩ (H d)ᶜ).ncard < (K.committee s).ncard :=
    (hsize s).symm ▸ hf
  have hW : ∀ z c, z ∈ H (tr.time c) →
      voters {v | v ∈ (tr.state z c).pool s} ⊆ K.committee s := by
    rintro z c hz u ⟨v, hv, rfl⟩
    refine (hP (tr.time c)).1 z hz c s v ?_
    rw [Trace.upTo_state tr z fun _ hk => hr.time_mono hk.le]
    exact hv
  have hO : ∀ z c ℓ A, z ∈ H (tr.time c) → OptimisticPoint tr z c ℓ A →
      ∀ D', optimisticVoters sp A ℓ.frame s D' ⊆ K.committee s := by
    rintro z c ℓ A hz hpt D' u ⟨v, hv, rfl, -⟩
    exact (hP (tr.time c)).2 z hz c ℓ A ((upTo_optimisticPoint hr.time_mono).mpr ⟨le_rfl, hpt⟩)
      s v hv
  -- an update against an optimistic lock
  have mixed {u v : Fin sp.n} {k l : Nat} {E F : Blk sp.n FGP} {EV FV : Set (Vote sp.n)}
      (hu : u ∈ H (tr.time k)) (hE : FastUpdateAt tr u k s E EV)
      (hv : v ∈ H (tr.time l)) (hF : OptimisticLockAt tr v l s F FV) : Compatible U E F := by
    by_contra hnc
    obtain ⟨_, S, hc, ht, hrs, hn, _, _, hS⟩ := update_side hrun hu hE
    obtain ⟨_, _, _, _, h34, hT⟩ := optimistic_seats hrun hv hF
    exact not_update_optimistic (K.committee s) (hsize s) (hW u k hu) hf2 hn h34
      (side_count hU hS (fun _ h => relayed_held hr hsync hu hc ht hrs (hT h))
        fun h => hnc h.symm)
  rcases hfl with hw' | hw' <;> rcases hfl' with hx' | hx'
  · by_contra hnc
    obtain ⟨_, S, hc, ht, hrs, _, hmaj, _, hS⟩ := update_side hrun hw hw'
    obtain ⟨_, S', _, _, _, hn', _, hS', _⟩ := update_side hrun hx hx'
    exact not_update_update (K.committee s) (hsize s) (hW w i₀ hw) hn' hmaj
      (side_count hU hS (fun _ h => relayed_held hr hsync hw hc ht hrs (hS' h))
        fun h => hnc h.symm)
  · exact mixed hw hw' hx hx'
  · exact (mixed hx hx' hw hw').symm
  · obtain ⟨ℓ, A, hpt, hΦU, h34, _⟩ := optimistic_seats hrun hw hw'
    obtain ⟨ℓ', A', hpt', hΦU', h34', _⟩ := optimistic_seats hrun hx hx'
    obtain ⟨u, ⟨⟨v, hv, rfl, R, hR, hRr, hBR⟩, v', hv', hv'u, R', hR', hR'r, hDR'⟩, huH⟩ :=
      quorums_meet (K.committee s) (hsize s) (hO w i₀ ℓ A hw hpt B) (hO x j ℓ' A' hx hpt' D)
        h34 h34' hf2
    have huH := not_not.1 huH
    obtain ⟨hvs, k₁, _, e₁, he₁, rfl⟩ := optimisticPoint_pool_vote
      (hrun.upTo (hr.time_nonneg i₀)) hw
      ((upTo_optimisticPoint hr.time_mono).mpr ⟨le_rfl, hpt⟩) hv (hr.antitone (hi₀ hw') huH)
    obtain ⟨hvs', k₂, _, e₂, he₂, rfl⟩ := optimisticPoint_pool_vote
      (hrun.upTo (hr.time_nonneg j)) hx
      ((upTo_optimisticPoint hr.time_mono).mpr ⟨le_rfl, hpt'⟩) hv' (hv'u ▸ hr.antitone hj huH)
    obtain ⟨ht₁, he₁⟩ := upTo_voteAt.mp he₁
    obtain ⟨ht₂, he₂⟩ := upTo_voteAt.mp he₂
    obtain ⟨_, rfl⟩ := AC.one_vote_per_slot sp FGP (H d) U (tr.upTo d)
      (hr.upTo ((hr.time_nonneg j).trans hj)) _ huH k₁ k₂ e₁ e₂
      (upTo_voteAt.mpr ⟨ht₁.trans (hi₀ hw'), he₁⟩)
      (upTo_voteAt.mpr ⟨ht₂.trans hj, hv'u ▸ he₂⟩) (hvs.trans hvs'.symm)
    obtain rfl : R = R' := hU.1 (hΦU hR) (hΦU' hR') (hRr.trans hR'r.symm)
    exact anc_total hU (hBR.mono hΦU) (hDR'.mono hΦU')

end Consensus.Goldilocks.AC.Growing

end

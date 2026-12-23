module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Pool
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Timing
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Kernel.FrameFrozen
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Goldilocks under `Sleepy`: what a voter keeps of the votes and heads served to it

The voter's side of the transport to a slot-`(s+1)` vote (`AC.CarryAt`), with the deliveries as
premises: each counted vote is served to the voter from a release time in `[t_s, t_s + 2Δ)`, and
each head is relayed from a time before `t_s + 2Δ` or accepted before the freeze `t_s + 3Δ` by other
means. The argument reads one honest node's run over an AC trace; the sender and the service that
delivers are its users' (`Sync[0, ∞)` or a service window, and the growing-fault transports). -/

namespace Consensus.Goldilocks.Compose

open AC (ACParams Vote)

variable {FGP : Type} {sp : ACParams} {H : Set (Fin sp.n)}
  {U : Set (AC.Blk sp.n FGP)} {T : AC.GTrace sp FGP}

/-- At an honest vote, the pool of a slot other than the vote's, and the stamps of its votes,
are those of the state after the vote's call. -/
theorem readPoint_slot {ini} (hr : ACLocalRun (AC.goldilocksAC sp FGP) H U T ini)
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (AC.goldilocksAC sp FGP)}
    {e : AC.Em sp FGP} (hc : AC.CastAt T y i ℓ e) {σ : Nat} (hσ : e.msg.slot ≠ σ) :
    (T.state y (i + 1)).pool σ = e.readPoint.pool σ ∧
      ∀ u : Vote sp.n, u.slot = σ → (T.state y (i + 1)).voteStamp u = e.readPoint.voteStamp u := by
  rw [Trace.state_succ_of_call T hc.1, AC.post_of_castAt hr hy hc]
  have hopt : ∀ A : AC.ACState sp.n,
      (AC.optimisticConfirmation sp A ℓ.frame (T.time i)).pool = A.pool ∧
        (AC.optimisticConfirmation sp A ℓ.frame (T.time i)).voteStamp = A.voteStamp := by
    intro A
    rw [AC.optimisticConfirmation_state]
    exact ⟨rfl, rfl⟩
  rw [(hopt _).1, (hopt _).2]
  unfold AC.admitVote
  split_ifs with hh
  · exact ⟨rfl, fun _ _ => rfl⟩
  · exact ⟨rfl, fun _ _ => rfl⟩
  · rw [AC.pool_append, AC.stamp_append _ _ _ (fun hv => hh (Or.inr (Or.inr hv)))]
    exact ⟨Function.update_of_ne (Ne.symm hσ) _ _,
      fun u hu => Function.update_of_ne (by rintro rfl; exact hσ hu) _ _⟩

/-- A vote in an honest node's pool after a cut before `T` was received before `T`. -/
theorem heldBefore_of_pool {ini} (hr : ACLocalRun (AC.goldilocksAC sp FGP) H U T ini)
    (hini : ∀ y, AC.VoteStart sp.genesisRoot (ini y)) {y : Fin sp.n} (hy : y ∈ H) {k σ : Nat}
    {u : Vote sp.n} (hu : u ∈ (T.state y (k + 1)).pool σ) {t : Time} (ht : T.time k < t) :
    AC.HeldBefore (T.state y (k + 1)) u t := by
  obtain rfl := AC.state_pool_slot sp hr hini hy (k + 1) σ u hu
  obtain ⟨k₁, hk₁, -, hst, -⟩ := AC.pool_origin_sent hr hini hy (k + 1) u hu
  exact ⟨hu, by
    rw [hst, AC.etime_of_lt_of]
    exact (hr.time_mono (Nat.le_of_lt_succ hk₁)).trans_lt ht⟩

/-- An honest node does not restart after a call at or after `t` when its restarts up to a later
cut are at or before `t`. -/
theorem no_restart_after {ini} (hr : ACLocalRun (AC.goldilocksAC sp FGP) H U T ini)
    {y : Fin sp.n} (hy : y ∈ H) {k i : Nat} {t : Time} (hc : ∃ ℓ, T.CallAt y k ℓ)
    (ht : t ≤ T.time k) (hrs : ∀ r ≤ i, T.RestartAt y r → T.time r ≤ t) :
    ∀ r, k + 1 ≤ r → r < i + 1 → ¬ T.RestartAt y r := by
  rintro r hr1 hr2 ⟨ℓr, hcr, hrr⟩
  obtain ⟨ℓ, hc⟩ := hc
  obtain ⟨u, -, hu, -, hprev⟩ := hr.sleep_of_restart y hy r ℓr hcr hrr
  have h₁ := hprev k (by omega) ℓ hc
  have h₂ := hrs r (by omega) ⟨ℓr, hcr, hrr⟩
  exact ht.not_gt (h₁.trans (hu.trans_le h₂))

/-- **`Carry_y` from what is served.** For an honest `y` casting its slot-`(s+1)` vote whose
frames are closed under its acceptances (`hframe`, `frame_anc_accepted`): if each counted vote is
of slot `s`, has a release time `τ ∈ [t_s, t_s + 2Δ)` at which it is served to `y` (once `y`'s
deadline for `τ` is at or before the vote), and has a head that is relayed to `y` from a time
before `t_s + 2Δ` (likewise) or that `y` accepted before the freeze `t_s + 3Δ` (genesis
included), then `Carry_y(s, ·, ·)` holds for the counted votes. -/
theorem carryAt_of_served {ini} (hr : ACLocalRun (AC.goldilocksAC sp FGP) H U T ini)
    (hini : ∀ y, AC.VoteStart sp.genesisRoot (ini y))
    {y : Fin sp.n} -- supplier: `frame_anc_accepted`
    (hframe : ∀ k (ℓ : ACLabel (AC.goldilocksAC sp FGP)), T.CallAt y k ℓ →
      ∀ B ∈ ℓ.frame.tree, ∀ X, Anc U X B →
        X.root = sp.genesisRoot ∨ ∃ k' ≤ k, T.AcceptAt y k' X)
    (hy : y ∈ H) {s i : Nat} {ℓ : ACLabel (AC.goldilocksAC sp FGP)}
    {e : AC.Em sp FGP} (hc : AC.CastAt T y i ℓ e) (hs : e.msg.slot = s + 1)
    {CV : Set (Vote sp.n)}
    (hW : ∀ v ∈ CV, v.slot = s ∧
      (∃ τ, sp.ts s ≤ τ ∧ τ < sp.ts s + 2 * sp.Δ ∧
        (T.deadline y i τ ≤ T.time i → AC.MessageServedBefore T y i τ v)) ∧
      ∃ Hv : AC.Blk sp.n FGP, Hv.root = v.head ∧
        ((∃ τ, τ < sp.ts s + 2 * sp.Δ ∧ (T.deadline y i τ ≤ T.time i →
            ∃ k ≤ i, T.AcceptAt y k Hv ∧ T.time k < T.deadline y k τ)) ∨
          AC.AcceptedBefore T y Hv (sp.ts s + 3 * sp.Δ))) :
    AC.CarryAt T U y i e s CV := by
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  have hts : sp.ts (s + 1 : Nat) = sp.ts s + 4 * sp.Δ := by
    simp only [ACParams.ts]; push_cast; ring
  -- the voter's restarts up to its vote are at or before `t_s`
  obtain ⟨hrsy, hti⟩ := Growing.SleepyKernel.honest_vote_restarts hr hy hc hs
  have hdl : ∀ k ≤ i, ∀ τ, τ < sp.ts s + 2 * sp.Δ → T.deadline y k τ < sp.ts s + 3 * sp.Δ := by
    intro k hk τ hτ
    have h₁ := ac_deadline_le_of_restarts (fun k' hk' hr' => hrsy k' (hk'.trans hk) hr') τ
    have h₂ := max_lt hτ (show sp.ts s < sp.ts s + 2 * sp.Δ from
      lt_add_of_pos_right _ (mul_pos two_pos hΔ))
    change T.deadline y k τ ≤ max τ (sp.ts s) + sp.Δ at h₁
    linarith only [h₁, h₂]
  have hdi : ∀ τ, τ < sp.ts s + 2 * sp.Δ → T.deadline y i τ ≤ T.time i := fun τ hτ => by
    linarith only [hdl i le_rfl τ hτ, hti, hΔ]
  obtain ⟨G, hGU, hGr, hGp⟩ := AC.genesis_mem_of_call sp hr hy i ℓ hc.1
  refine ⟨hr.awake_of_call y hy i ℓ hc.1, (AC.castAt_spec hr hy hc).2.2.1, fun v hv => ?_,
    fun v hv => ?_⟩
  · -- the head: accepted by `y` before the freeze (relayed, or by other means), with its ancestors
    obtain ⟨-, -, Hv, hHvr, hacc⟩ := hW v hv
    have hyacc : AC.AcceptedBefore T y Hv (sp.ts s + 3 * sp.Δ) := by
      refine hacc.elim (fun ⟨τ, hτ, hdel⟩ => ?_) id
      obtain ⟨ky, hky, hacc', hkyt⟩ := hdel (hdi τ hτ)
      exact Or.inr ⟨ky, hacc', hkyt.trans (hdl ky hky _ hτ)⟩
    rcases hyacc with hg | ⟨ky, ⟨ℓk, hck, hcall⟩, hkyt'⟩
    · -- genesis: the head is the genesis block of `y`'s frame
      refine ⟨G, hGU, hGr.trans (hg.symm.trans hHvr), fun X hX => Or.inl ?_⟩
      rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 hX with rfl | ⟨Q, -, hQ⟩
      · exact hGr
      · exact absurd (hQ.2.2.symm.trans hGp) (Option.some_ne_none _)
    have hHvk : Hv ∈ ℓk.frame.tree := (AC.accept_new sp hr hy ⟨ℓk, hck, hcall⟩).1 ℓk hck
    exact ⟨Hv, (AC.frameIn_of_callAt hr hy hck).2 hHvk, hHvr, fun X hX =>
      (hframe ky ℓk hck Hv hHvk X hX).imp_right fun ⟨k, hk, hkX⟩ =>
        ⟨k, hkX, (hr.time_mono hk).trans_lt hkyt'⟩⟩
  · -- the vote: `y` holds it, or two others, received before `t_s + 3Δ` when it is served
    obtain ⟨hvs, ⟨τ, hk1, hk2, hdel⟩, -⟩ := hW v hv
    have hret : AC.RetainedBefore T y (i + 1) v (sp.ts s + 3 * sp.Δ) := by
      rcases (AC.messageServedBefore_iff _ _ _ _).mp (hdel (hdi τ hk2)) with
        ⟨k', hk'i, hkk', hp, hk'dl⟩ | retained
      · have hk'lt := hk'dl.trans (hdl k' hk'i _ hk2)
        have hsk' : sp.slot (T.time k') = s :=
          AC.slot_of_mem sp s (hk1.trans hkk') (by rw [hts]; linarith only [hk'lt, hΔ])
        obtain ⟨ℓ', hc', -⟩ := id hp
        refine (AC.retainedBefore_iff _ _ _ _).2 ⟨k' + 1, Nat.succ_le_succ hk'i,
          (AC.poolEvidenceBefore_iff _ _ _).2 ?_,
          no_restart_after hr hy ⟨ℓ', hc'⟩ (hk1.trans hkk') hrsy⟩
        by_cases hv' : v ∈ (T.state y (k' + 1)).pool v.slot
        · exact Or.inl (heldBefore_of_pool hr hini hy hv' hk'lt)
        obtain ⟨a, ha, c, hc, hac, hav, hcv⟩ := (AC.held_of_processAt hr hy hp
          (by rw [hvs, hsk']; omega) (by rw [hvs, hsk'])).resolve_left hv'
        exact Or.inr ⟨a, c, hac, hav, hcv, AC.state_pool_slot sp hr hini hy _ _ a ha,
          AC.state_pool_slot sp hr hini hy _ _ c hc, heldBefore_of_pool hr hini hy ha hk'lt,
          heldBefore_of_pool hr hini hy hc hk'lt⟩
      · refine (AC.retainedBefore_iff _ _ _ _).2 ⟨i, Nat.le_succ i,
          AC.PoolEvidenceBefore.weaken (retained.evidence hr hy) (hdl i le_rfl _ hk2).le,
          fun r hr₁ hr₂ hrr => ?_⟩
        have := hrsy r (by omega) hrr
        linarith only [this, hti, hΔ, hr.time_mono hr₁]
    have hheld : ∀ u : Vote sp.n, u.slot = v.slot →
        AC.HeldBefore (T.state y (i + 1)) u (sp.ts s + 3 * sp.Δ) →
        AC.HeldBefore e.readPoint u (sp.ts s + 3 * sp.Δ) := by
      intro u hus hu
      obtain ⟨hpool, hstamp⟩ := readPoint_slot hr hy hc (σ := u.slot) (by omega)
      exact ⟨hpool ▸ hu.1, hstamp u rfl ▸ hu.2⟩
    rcases (AC.poolEvidenceBefore_iff _ _ _).mp (hret.evidence hr hy) with hv' |
      ⟨u, w, huw, huv, hwv, hus, hws, hu, hw⟩
    · exact Or.inl (hheld v rfl hv')
    refine or_iff_not_imp_left.2 fun hn => ⟨u, w, huw, ?_, ?_, huv, hwv, hus.trans hvs,
      hws.trans hvs, hheld u hus hu, hheld w hws hw⟩
    · rintro rfl; exact hn (hheld u hus hu)
    · rintro rfl; exact hn (hheld w hws hw)

end Consensus.Goldilocks.Compose

end

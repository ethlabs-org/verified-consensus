/-! ## Goldilocks -/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel
open AC (ACParams Payload Vote)
open ProtocolBlocks

variable {sp : ACParams} {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {law : OnBlockLaw sp.toParams (Payload sp.n)} {labels : RunTrace.EventLabels (goldilocksNode sp)}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State} {ΔF a κ b : Time}

/-- The confirmation of slot `s` by `y` at cut `i`, in a run with service from `a` through `b`. -/
structure Update (law : OnBlockLaw sp.toParams (Payload sp.n))
    (labels : RunTrace.EventLabels (goldilocksNode sp)) (proposer : Nat → Fin sp.n)
    (dg : Digest (List (FG.Att sp.n)) (Payload sp.n)) (H : Time → Set (Fin sp.n))
    (tr : GoldilocksTrace sp) (ini : Fin sp.n → (goldilocksNode sp).State) (ΔF a κ b : Time)
    (y : Fin sp.n) (i s : Nat) (ℓ : ACLabel (goldilocksNode sp)) : Prop where
  run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini
  acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini
  service : SleepyServiceFrom tr H ΔF a κ b
  honest : y ∈ H (tr.time i)
  at_ : AC.UpdateAt tr.projAC y i s ℓ
  /-- Only the delivery cutoff, not the confirmation, must be within the service. -/
  le : sp.ts s + 2 * sp.Δ ≤ b
  start : a ≤ sp.ts s
  caught : a + κ ≤ sp.ts s + 2 * sp.Δ

namespace Update

variable {y : Fin sp.n} {i s : Nat} {ℓ : ACLabel (goldilocksNode sp)}
  (U : Update law labels proposer dg H tr ini ΔF a κ b y i s ℓ)
include U

theorem local_run : ACLocalRun (goldilocksNode sp) (H (tr.time i)) (tr.HonestBlocksAt H)
    (tr.projAC.upTo (tr.time i)) ini := (U.acRun.upTo (U.run.time_nonneg i)).localRun

theorem state_eq : (tr.projAC.upTo (tr.time i)).state y i = tr.projAC.state y i :=
  Trace.upTo_state tr.projAC y fun _ hk => U.run.time_mono hk.le

theorem cutoff_le : sp.ts s + 2 * sp.Δ ≤ tr.time i := by
  rw [show tr.time i = _ from U.at_.2.2.1]; linarith [sp.toParams.hΔ]

/-- The reader's restarts are at or before `t_s`. -/
theorem restart_le {k : Nat} (hk : k ≤ i) (hr : tr.projAC.RestartAt y k) : tr.time k ≤ sp.ts s :=
  Compose.update_restarts U.local_run U.honest ((AC.upTo_updateAt U.run.time_mono).2 ⟨le_rfl, U.at_⟩)
    k hk ((ACTrace.upTo_restartAt (tr := tr.projAC)).2 ⟨U.run.time_mono hk, hr⟩)

/-- What is sent by `t_s + Δ` is due by the cutoff. -/
theorem deadline_le {τ : Time} (hτ : τ ≤ sp.ts s + sp.Δ) {k : Nat} (hk : k ≤ i) :
    tr.projAC.deadline y k τ ≤ sp.ts s + 2 * sp.Δ := by
  have h := ac_deadline_le_of_restarts (T := tr.projAC) (y := y)
    (fun _ hk' hr => U.restart_le (hk'.trans hk) hr) τ
  have := max_le hτ (show sp.ts s ≤ sp.ts s + sp.Δ by linarith [sp.toParams.hΔ])
  change _ ≤ max τ (sp.ts s) + sp.Δ at h
  linarith

/-- **A vote of the slot by a validator still honest at the confirmation is held with a stamp before the
cutoff.** -/
theorem vote_in_time {x : Fin sp.n} {j : Nat} {e : AC.Em sp (List (FG.Att sp.n))}
    (hv : HVoteAt tr H x j e) (hxd : x ∈ H (tr.time i)) (hes : e.msg.slot = s) :
    e.msg ∈ (tr.projAC.state y i).pool s ∧
      (tr.projAC.state y i).voteStamp e.msg < AC.ETime.of (sp.ts s + 2 * sp.Δ) := by
  have hr := U.local_run
  have hΔ := sp.toParams.hΔ
  have hts := AC.ts_succ (sp := sp) s
  obtain ⟨hx, ℓx, hcx, hex⟩ := hVoteAt_iff.1 hv
  obtain ⟨hxv, hxs, -, -⟩ := castAt_spec_at U.run U.acRun hx ⟨hcx, hex⟩
  have htj := (cast_head_fcRoot_at U.run U.acRun hx ⟨hcx, hex⟩).2
  rw [hes] at htj
  have hsj : sp.ts s ≤ tr.time j :=
    (AC.ts_le_iff_le_slot sp (U.run.time_nonneg j) s).2 (by rw [← hes, hxs])
  have hst := U.state_eq
  -- a validator honest at the confirmation has one vote of the slot in the pool
  have own : ∀ v ∈ (tr.projAC.state y i).pool s, v.val = x → v = e.msg := fun v hv' hvx => by
    obtain ⟨j', -, e', he', rfl⟩ := pool_vote_at U.run U.acRun U.honest hv' (hvx ▸ hxd)
    rw [hvx] at he'
    exact congrArg (·.msg) (one_vote_per_slot_at U.run U.acRun he' hv
      ((state_pool_slot_at U.run U.acRun U.honest s _ hv').trans hes.symm)).2
  have hd := U.deadline_le htj le_rfl
  have hold := (U.service.message x j e.msg hx ⟨ℓx, hcx, Or.inl ⟨e, hex, rfl⟩⟩ (U.start.trans hsj)
    y i ℓ U.honest U.at_.1 (hd.trans U.le) (hd.trans U.cutoff_le))
  rcases (AC.messageServedBefore_iff _ _ _ _).mp hold with ⟨k, hk, hjk, hp, hkt⟩ | ⟨q, hq, hev, hnr⟩
  · -- processed at `k`, in the slot: the pool holds it from then on, since no restart follows
    have hkt' := hkt.trans_le (U.deadline_le htj hk)
    change tr.time k < _ at hkt'
    have hki : k < i := lt_of_le_of_ne hk (by rintro rfl; exact absurd U.cutoff_le (not_le.2 hkt'))
    have hsk : sp.slot (tr.time k) = s := AC.slot_of_mem sp s (hsj.trans hjk) (by rw [hts]; linarith)
    have hp' := ACTrace.upTo_processAt.mpr ⟨U.run.time_mono hk, hp⟩
    have hnr : ∀ r, k + 1 ≤ r → r < i → ¬ ACTrace.RestartAt (tr.projAC.upTo (tr.time i)) y r := by
      rintro r hr1 hr2 ⟨ℓr, hcr, hrr⟩
      obtain ⟨u, -, hu, -, hprev⟩ := hr.sleep_of_restart y U.honest r ℓr hcr hrr
      obtain ⟨ℓ', hc', -⟩ := hp'
      exact (hsj.trans hjk).not_gt ((hprev k (by omega) ℓ' hc').trans (hu.trans_le
        (U.restart_le hr2.le (ACTrace.upTo_restartAt.mp ⟨ℓr, hcr, hrr⟩).2)))
    have hpk : e.msg ∈ ((tr.projAC.upTo (tr.time i)).state y (k + 1)).pool s := by
      have := AC.held_of_processAt hr U.honest hp'
        (by change (sp.slot (tr.time k) : Int) - 1 ≤ _; omega)
        (by change _ ≤ sp.slot (tr.time k); omega)
      rw [hes] at this
      exact this.resolve_right (AC.honest_pool_not_equivocator hr U.run.vstart
        (U.acRun.upTo (U.run.time_nonneg i)).honest U.honest _ s (hxv ▸ hxd))
    have hpool := AC.pool_mono hr U.honest (show k + 1 ≤ i by omega) hnr s hpk
    rw [hst] at hpool
    refine ⟨hpool, ?_⟩
    obtain ⟨k₁, hk₁, ⟨ℓ₁, hc₁, hs₁⟩, hst₁, -⟩ := AC.pool_origin_sent hr U.run.vstart U.honest i e.msg
      (by rw [hst, hes]; exact hpool)
    rw [← hst, hst₁, AC.etime_of_lt_of]
    rcases Nat.lt_or_ge k k₁ with h | h
    · rcases hs₁ with ⟨e₁, he₁, he₁m⟩ | ⟨-, hn, -⟩
      · have := (cast_head_fcRoot hr U.run.vstart U.honest ⟨hc₁, he₁⟩).2
        rw [he₁m, hes] at this
        linarith
      · exact absurd (AC.pool_mono hr U.honest (show k + 1 ≤ k₁ by omega)
          (fun r h1 h2 => hnr r h1 (by omega)) _ hpk) (hes ▸ hn)
    · exact (U.run.time_mono h).trans_lt hkt'
  · -- retained: the evidence is its own ballot, since the validator votes once
    have hev := (AC.poolEvidenceBefore_iff _ _ _).mp (AC.RetainedBefore.evidence hr U.honest
      ⟨q, hq, by rw [Trace.upTo_state tr.projAC y fun _ hk => U.run.time_mono (by omega)]; exact hev,
        fun r h1 h2 h => hnr r h1 h2 (ACTrace.upTo_restartAt.mp h).2⟩)
    rw [hst] at hev
    have lt : ∀ v, AC.HeldBefore (tr.projAC.state y i) v (tr.projAC.deadline y i (tr.time j)) →
        v.slot = s → v ∈ (tr.projAC.state y i).pool s ∧
          (tr.projAC.state y i).voteStamp v < AC.ETime.of (sp.ts s + 2 * sp.Δ) := fun v h hvs =>
      ⟨hvs ▸ h.1, h.2.trans_le (WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr hd))⟩
    rcases hev with h | ⟨v, w, hne, hv1, hw1, hv2, hw2, h1, h2⟩
    · exact lt _ h hes
    · exact absurd ((own v (lt v h1 (hv2.trans hes)).1 (hv1.trans hxv)).trans
        (own w (lt w h2 (hw2.trans hes)).1 (hw1.trans hxv)).symm) hne

/-- **A block that an honest node held by `t_s + Δ`, above the reader's finalized block, is in the
reader's frame with a stamp before the cutoff.** -/
theorem block_in_time {x : Fin sp.n} {j : Nat} {ℓx : ACLabel (goldilocksNode sp)}
    (hx : x ∈ H (tr.time j)) (hc : tr.projAC.CallAt x j ℓx) (hj : tr.time j ≤ sp.ts s + sp.Δ)
    {Q : AC.Blk sp.n (List (FG.Att sp.n))} (hQ : Q ∈ ℓx.frame.tree)
    (hF : Anc (tr.HonestBlocksAt H) ℓ.frame.F Q) :
    Q ∈ ℓ.frame.tree ∧ (tr.projAC.state y i).blockStamp Q.root < AC.ETime.of (sp.ts s + 2 * sp.Δ) := by
  have hΔ := sp.toParams.hΔ
  have hacc : AC.AcceptedBefore tr.projAC y Q (sp.ts s + 2 * sp.Δ) ∧ Q ∈ ℓ.frame.tree := by
    rcases frame_anc_accepted_at U.run U.acRun hx hc hQ .refl with hg | ⟨k, hk, hA⟩
    · obtain ⟨G, hG, hGr, hGp⟩ := AC.genesis_mem_of_call sp U.local_run U.honest i ℓ
        ((Trace.upTo_callAt_of_le _ le_rfl).mpr U.at_.1)
      obtain rfl : Q = G := U.local_run.coherent.1
        ((frameIn_at U.run U.acRun hx hc).2 hQ) hG (hg.trans hGr.symm)
      rcases Relation.ReflTransGen.cases_tail hF with h | ⟨P, -, hP⟩
      · exact ⟨Or.inl hg, h ▸ (frameIn_at U.run U.acRun U.honest U.at_.1).1.rooted.1⟩
      · exact absurd (hP.2.2.symm.trans hGp) (Option.some_ne_none _)
    have hkj := U.run.time_mono hk
    have hxk := U.run.antitone hkj hx
    obtain ⟨q, hq, hqA, ht⟩ : ∃ q ≤ i, tr.projAC.AcceptAt y q Q ∧
        tr.time q < sp.ts s + 2 * sp.Δ := by
      by_cases hka : a ≤ tr.time k
      · have hd := U.deadline_le (hkj.trans hj) le_rfl
        obtain ⟨q, hq, hqA, ht⟩ := U.service.acRelay x k Q hxk hA hka y i ℓ U.honest U.at_.1
          (hd.trans U.le) (hd.trans U.cutoff_le) hF
        exact ⟨q, hq, hqA, ht.trans_le (U.deadline_le (hkj.trans hj) hq)⟩
      · obtain ⟨q, hq, hqA, ht⟩ := U.service.acOld x k Q hxk hA (lt_of_not_ge hka) y i ℓ U.honest
          U.at_.1 (U.caught.trans U.cutoff_le) hF
        exact ⟨q, hq.le, hqA, ht.trans_le U.caught⟩
    exact ⟨Or.inr ⟨q, hqA, ht⟩, mem_tree_of_acceptAt_at U.run U.acRun U.honest hqA hq U.at_.1 hF⟩
  exact ⟨hacc.2, blockStamp_lt_of_acceptedBefore_at U.run U.acRun U.honest U.at_.1 hacc.2 hacc.1
    (fun k hk hr => (U.restart_le hk hr).trans_lt (by linarith)) U.cutoff_le⟩

/-- **An honest vote whose head is above the reader's finalized block arrives in time.** The statement of
`honest_vote_at_update_by`. -/
theorem vote_arrives {x : Fin sp.n} {j : Nat} {e : AC.Em sp (List (FG.Att sp.n))}
    (hv : HVoteAt tr H x j e) (hxd : x ∈ H (tr.time i)) (hes : e.msg.slot = s)
    {Q : AC.Blk sp.n (List (FG.Att sp.n))} (hQU : Q ∈ tr.HonestBlocksAt H)
    (hhead : e.msg.head = Q.root) (hF : Anc (tr.HonestBlocksAt H) ℓ.frame.F Q) :
    Q ∈ ℓ.frame.tree ∧ e.msg ∈ (tr.projAC.state y i).pool s ∧
      AC.resolutionTime (tr.projAC.state y i) ℓ.frame e.msg < AC.ETime.of (sp.ts s + 2 * sp.Δ) := by
  obtain ⟨hpool, hst⟩ := U.vote_in_time hv hxd hes
  obtain ⟨hx, ℓx, hc, he⟩ := hVoteAt_iff.1 hv
  obtain ⟨⟨Q', hQ, hQr, -⟩, hj⟩ := cast_head_fcRoot_at U.run U.acRun hx ⟨hc, he⟩
  rw [hes] at hj
  obtain rfl : Q = Q' := U.local_run.coherent.1 hQU ((frameIn_at U.run U.acRun hx hc).2 hQ)
    (hhead.symm.trans hQr.symm)
  obtain ⟨hQt, hbst⟩ := U.block_in_time hx hc hj hQ hF
  exact ⟨hQt, hpool, (AC.resolutionTime_lt_iff (frameIn_at U.run U.acRun U.honest U.at_.1).1).mpr
    ⟨⟨Q, hQt, hQr, (frame_slot_le_at U.run U.acRun hx hc Q hQ).trans
      (castAt_spec_at U.run U.acRun hx ⟨hc, he⟩).2.1.ge⟩, hst, hQr ▸ hbst⟩⟩

/-! ### The reading -/

/-- The view that the confirmation of slot `s` counts. -/
noncomputable def view (A : AC.ACState sp.n) (Φ : AC.Frm sp.n (List (FG.Att sp.n))) (s : Nat) :
    AC.View sp.n :=
  ⟨{v | v ∈ A.pool s}, {v | v ∈ A.pool s ∧
    AC.resolutionTime A Φ v < AC.ETime.of (sp.ts s + 2 * sp.Δ)}⟩

/-- What the confirmation of slot `s` reads. -/
noncomputable def reading (_ : Update law labels proposer dg H tr ini ΔF a κ b y i s ℓ)
    (K : AC.CommitteeDict sp.n) :
    Reading (Fin sp.n) (Vote sp.n) (AC.Blk sp.n (List (FG.Att sp.n))) :=
  let V := view (sp := sp) (tr.projAC.state y i) ℓ.frame s
  { signer := Vote.val
    seats := K.committee s
    honest := H (tr.time i)
    Cast := fun v => ∃ j e, HVoteAt tr H v.val j e ∧ e.msg = v ∧ v.slot = s
    held := V.votes
    early := V.support
    Below := fun B v => AC.AncR ℓ.frame B v.head
    supp := AC.supporters ℓ.frame V s
    Cand := fun B => B ∈ ℓ.frame.tree ∧ ℓ.frame.Anc ℓ.frame.F B
    result := AC.getConfirmation sp (tr.projAC.state y i) ℓ.frame s
    Le := ℓ.frame.Anc }

/-- **The confirmation of slot `s` meets the shared laws**, when every honest vote of the slot is above
the reader's finalized block. -/
theorem lawful {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hcount : (K.committee s ∩ (H (tr.time i))ᶜ).ncard < (VotersAt tr H s (tr.time i)).ncard)
    (hF : ∀ x j e, HVoteAt tr H x j e → e.msg.slot = s →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg ℓ.frame.F) : (U.reading K).Lawful := by
  have hΦ := (frameIn_at U.run U.acRun U.honest U.at_.1).1
  have voter : ∀ {x j e}, HVoteAt tr H x j e → e.msg.val = x := fun hv => by
    obtain ⟨hx, ℓx, hc, he⟩ := hVoteAt_iff.1 hv
    exact (castAt_spec_at U.run U.acRun hx ⟨hc, he⟩).1
  have hsub : (U.reading K).early ⊆ (U.reading K).held := fun _ h => h.1
  have hmaj : ∀ B ∈ ℓ.frame.tree, ∀ C ∈ ℓ.frame.tree, (U.reading K).Majority B →
      (U.reading K).Majority C → Compatible ℓ.frame.tree B C := fun B hB C hC h h' =>
    AC.majority_chain sp _ ℓ.frame _ s B C hΦ hsub hB hC h h'
  refine ⟨?_, ?_, hsub, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine hcount.trans_le (Set.ncard_le_ncard ?_ (Set.toFinite _))
    intro x hx
    obtain ⟨hxd, j, e, hv, hes⟩ := votersAt_iff.mp hx
    exact ⟨hxd, e.msg, ⟨j, e, by rw [voter hv]; exact hv, rfl, hes⟩, voter hv⟩
  · rintro _ ⟨j, e, hv, rfl, hes⟩ hxd
    obtain ⟨Q, hQU, hQr, hFQ⟩ := hF _ j e hv hes
    exact (U.vote_arrives hv hxd hes hQU hQr.symm hFQ).2
  · rintro _ ⟨v, hv, rfl⟩
    refine hKB.hP.1 _ y U.honest i (fun k hk => U.run.time_mono hk.le) s v ?_
    exact hv
  · intro v hv hh
    obtain ⟨j, -, e, he, rfl⟩ := pool_vote_at U.run U.acRun U.honest hv hh
    exact ⟨j, e, he, rfl, state_pool_slot_at U.run U.acRun U.honest s _ hv⟩
  · rintro _ _ ⟨j, e, h, rfl, hs⟩ ⟨j', e', h', rfl, hs'⟩ hvv
    change e.msg.val = e'.msg.val at hvv
    rw [← hvv] at h'
    exact congrArg (·.msg) (one_vote_per_slot_at U.run U.acRun h h' (hs.trans hs'.symm)).2
  · rintro B v hv hu hB
    exact ⟨fun ⟨w, hw, w', hw', hne, h1, h2⟩ => hne ((hu w hw h1).trans (hu w' hw' h2).symm), v, hv, rfl,
      by exact_mod_cast state_pool_slot_at U.run U.acRun U.honest s v hv.1, hB⟩
  · rintro B x ⟨-, v, hv, hx, -, hB⟩
    exact ⟨v, hv.1, hx, hB⟩
  · exact fun B C v hB hC => AC.compatible_of_ancR hΦ hB hC
  · intro B hB hBm
    have hS : {B | B ∈ ℓ.frame.tree ∧ ℓ.frame.Anc ℓ.frame.F B ∧ (U.reading K).Majority B} ⊆
      ℓ.frame.tree := fun _ h => h.1
    obtain ⟨D, hD⟩ := AC.exists_deepest hΦ hS ⟨B, hB.1, hB.2, hBm⟩
    have hDm := (AC.deepest_mem hD).1
    exact ⟨D, hD, hDm.2.2, fun _ => AC.anc_deepest hΦ hS
      (fun X hX Y hY => hmaj X hX.1 Y hY.1 hX.2.2 hY.2.2) hD B ⟨hB.1, hB.2, hBm⟩⟩

end Update

/-- The statement of `honest_vote_at_update_by`. -/
theorem honest_vote_at_update_by'
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (hsync : SleepyServiceFrom tr H ΔF a κ b)
    {y : Fin sp.n} {i s : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    (hy : y ∈ H (tr.time i)) (hu : AC.UpdateAt tr.projAC y i s ℓ)
    (hsb : sp.ts s + 2 * sp.Δ ≤ b) (ha : a ≤ sp.ts s) (hκ : a + κ ≤ sp.ts s + 2 * sp.Δ)
    {Q : AC.Blk sp.n (List (FG.Att sp.n))} (hQU : Q ∈ tr.HonestBlocksAt H)
    (hFQ : Anc (tr.HonestBlocksAt H) ℓ.frame.F Q) {x : Fin sp.n} {j : Nat}
    {e : AC.Em sp (List (FG.Att sp.n))} (hv : HVoteAt tr H x j e)
    (hxd : x ∈ H (tr.time i)) (hes : e.msg.slot = s) (hhead : e.msg.head = Q.root) :
    Q ∈ ℓ.frame.tree ∧ e.msg ∈ (tr.projAC.state y i).pool s ∧
      AC.resolutionTime (tr.projAC.state y i) ℓ.frame e.msg <
        AC.ETime.of (sp.ts s + 2 * sp.Δ) :=
  Update.vote_arrives ⟨run, acRun, hsync, hy, hu, hsb, ha, hκ⟩ hv hxd hes hQU hhead hFQ

/-- The statement of `honest_batch_at_update_from`. -/
theorem honest_batch_at_update_from' (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) (hsync : SleepyServiceFrom tr H ΔF a κ b)
    {y : Fin sp.n} {k₀ s : Nat} {ℓ : ACLabel (goldilocksNode sp)} (hy : y ∈ H (tr.time k₀))
    (hu : AC.UpdateAt tr.projAC y k₀ s ℓ) (hb : tr.time k₀ ≤ b) (ha : a ≤ sp.ts s)
    (hκ : a + κ ≤ sp.ts s + 2 * sp.Δ)
    {P : AC.Blk sp.n (List (FG.Att sp.n))} (hPt : P ∈ ℓ.frame.tree)
    (hall : ∀ x j e, HVoteAt tr H x j e → e.msg.slot = s → e.msg.head = P.root) :
    ∀ x j e, HVoteAt tr H x j e → x ∈ H (tr.time k₀) → e.msg.slot = s →
      e.msg ∈ (tr.projAC.state y k₀).pool s ∧
        AC.resolutionTime (tr.projAC.state y k₀) ℓ.frame e.msg <
          AC.ETime.of (sp.ts s + 2 * sp.Δ) := by
  intro x j e hv hxd hes
  have ht : tr.time k₀ = sp.ts s + 6 * sp.Δ := hu.2.2.1
  have acRun := Compose.Growing.goldilocks_ac_projection_from hrun hnc
  obtain ⟨hΦ, hHB⟩ := frameIn_at hrun acRun hy hu.1
  exact (Update.vote_arrives ⟨hrun, acRun, hsync, hy, hu, by linarith [sp.toParams.hΔ], ha, hκ⟩ hv hxd
    hes (hHB hPt) (hall x j e hv hes) ((hΦ.rooted.2 P hPt).mono hHB)).2

/-- **Above `Σ.F`, a block that every honest vote of the slot extends is extended by the confirmation.**
The statement of `update_confirms_extended_from`. -/
theorem update_confirms_extended_from'
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (calendar : TickCalendar labels)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (hU : Coherent (tr.HonestBlocksAt H)) (store : Generic.HeldStoreGeometry b tr H)
    (hsync : SleepyServiceFrom tr H ΔF a κ b) {σ₀ : Nat}
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hBK : CommitteeBoundsFrom tr H K σ₀ b)
    {P : AC.Blk sp.n (List (FG.Att sp.n))} {y : Fin sp.n} {i s : Nat}
    {ℓ : ACLabel (goldilocksNode sp)} (hy : y ∈ H (tr.time i))
    (hu : AC.UpdateAt tr.projAC y i s ℓ) (hb : tr.time i ≤ b) (hσ₀ : σ₀ ≤ s)
    (ha : a ≤ sp.ts s) (hκ : a + κ ≤ sp.ts s + 2 * sp.Δ)
    (hFP : Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F P)
    (hext : ∀ x j e, HVoteAt tr H x j e → e.msg.slot = s →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg P) :
    ∃ D, AC.getConfirmation sp (tr.state y i).ac ℓ.frame s = some D ∧
      Anc (tr.HonestBlocksAt H) P D := by
  have hΔ := sp.toParams.hΔ
  have ht : tr.time i = sp.ts s + 6 * sp.Δ := hu.2.2.1
  have U : Update law labels proposer dg H tr ini ΔF a κ b y i s ℓ :=
    ⟨run, acRun, hsync, hy, hu, by linarith, ha, hκ⟩
  have hcount := faults_lt_voters run calendar acRun hKB hBK hσ₀
    (show sp.ts s + sp.Δ ≤ tr.time i by linarith) hb (by linarith)
  have hFr := frame_of_projAC_at run hy hu.1
  have law := U.lawful hKB hcount fun x j e hv hs => by
    obtain ⟨Hd, h1, h2, h3⟩ := hext x j e hv hs
    exact ⟨Hd, h1, h2, by rw [hFr]; exact hFP.trans h3⟩
  obtain ⟨hΦ, hHB⟩ := frameIn_at run acRun hy hu.1
  -- the frame holds `P`, since it holds the target of an honest vote above it
  have hPt : P ∈ ℓ.frame.tree := by
    obtain ⟨x, hxd, _, ⟨j, e, hv, rfl, hes⟩, rfl⟩ :=
      Set.nonempty_of_ncard_ne_zero (Nat.zero_lt_of_lt law.margin).ne'
    obtain ⟨Hd, hHd, hHdr, hPH⟩ := hext _ j e hv hes
    obtain ⟨⟨Q, hQ, hQr, -⟩, -⟩ := (AC.resolutionTime_lt_iff hΦ).mp
      (law.arrives _ ⟨j, e, hv, rfl, hes⟩ hxd).2
    obtain rfl : Hd = Q := hU.1 hHd (hHB hQ) (hHdr.trans hQr.symm)
    have pre : ∀ k < i, tr.time k ≤ tr.time i := fun k hk => run.time_mono hk.le
    rw [hFr] at hQ ⊢
    have hPfg : P ∈ (tr.state y i).fg.tree := by
      by_cases heq : P = Hd
      · exact heq ▸ hQ.1
      · exact (Goldilocks.Anc.mem (store.lift_anc y i _ (run.time_nonneg i) hb pre hy P Hd hPH hQ.1)
          heq).1
    exact ⟨hPfg, store.lift_anc y i _ (run.time_nonneg i) hb pre hy _ _ hFP hPfg⟩
  obtain ⟨D, hD, hPD⟩ := law.confirms_above ⟨hPt, hΦ.rooted.2 P hPt⟩ fun v hv hc => by
    obtain ⟨j, e, h, rfl, hs⟩ := hc
    obtain ⟨Hd, hHd, hHdr, hPH⟩ := hext _ j e h hs
    obtain ⟨⟨Q, hQ, hQr, -⟩, -⟩ := (AC.resolutionTime_lt_iff hΦ).mp hv.2
    obtain rfl : Hd = Q := hU.1 hHd (hHB hQ) (hHdr.trans hQr.symm)
    exact ⟨Hd, hQ, hQr, ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hHB hPt hPH hQ⟩
  exact ⟨D, projAC_state_at run hy ▸ hD, hPD.mono hHB⟩

end Consensus.Goldilocks.Compose.Growing.SleepyKernel

#print axioms Consensus.Goldilocks.Compose.Growing.SleepyKernel.update_confirms_extended_from'
#print axioms Consensus.Goldilocks.Compose.Growing.SleepyKernel.honest_batch_at_update_from'

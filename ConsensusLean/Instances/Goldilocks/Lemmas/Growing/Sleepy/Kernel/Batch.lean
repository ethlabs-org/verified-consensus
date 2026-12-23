module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Service
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.HonestPool
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Restarts
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transport
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Honest votes arrive before an update counts them

`ServedUpdate` is the update of slot `s` by a node honest then, in a run with service. The node's
restarts are at or before `t_s`, so what an honest node sends or accepts by `t_s + Δ` reaches it
before the cutoff `t_s + 2Δ`: the votes (`vote_in_time`) and the blocks above its `Σ.F`
(`block_in_time`). -/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel
open AC (ACParams Payload)
open ProtocolBlocks

variable {sp : ACParams} {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {law : OnBlockLaw sp.toParams (Payload sp.n)} {labels : RunTrace.EventLabels (goldilocksNode sp)}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State} {ΔF a κ b : Time}

/-- The confirmation of slot `s` by `y` at cut `i`, in a run with service from `a` through `b`. -/
structure ServedUpdate (law : OnBlockLaw sp.toParams (Payload sp.n))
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

namespace ServedUpdate

variable {y : Fin sp.n} {i s : Nat} {ℓ : ACLabel (goldilocksNode sp)}
  (U : ServedUpdate law labels proposer dg H tr ini ΔF a κ b y i s ℓ)
include U

theorem local_run : ACLocalRun (goldilocksNode sp) (H (tr.time i)) (tr.HonestBlocksAt H)
    (tr.projAC.upTo (tr.time i)) ini := (U.acRun.upTo (U.run.time_nonneg i)).localRun

theorem state_eq : (tr.projAC.upTo (tr.time i)).state y i = tr.projAC.state y i :=
  Trace.upTo_state tr.projAC y fun _ hk => U.run.time_mono hk.le

theorem cutoff_le : sp.ts s + 2 * sp.Δ ≤ tr.time i := by
  rw [show tr.time i = _ from U.at_.2.2.1]; linarith [sp.toParams.hΔ]

/-- The reader's restarts are at or before `t_s`. -/
theorem restart_le {k : Nat} (hk : k ≤ i) (hr : tr.projAC.RestartAt y k) : tr.time k ≤ sp.ts s :=
  Compose.update_restarts U.local_run U.honest
    ((AC.upTo_updateAt U.run.time_mono).2 ⟨le_rfl, U.at_⟩) k hk
    ((ACTrace.upTo_restartAt (tr := tr.projAC)).2 ⟨U.run.time_mono hk, hr⟩)

/-- What is sent by `t_s + Δ` is due by the cutoff. -/
theorem deadline_le {τ : Time} (hτ : τ ≤ sp.ts s + sp.Δ) {k : Nat} (hk : k ≤ i) :
    tr.projAC.deadline y k τ ≤ sp.ts s + 2 * sp.Δ := by
  have h := ac_deadline_le_of_restarts (T := tr.projAC) (y := y)
    (fun _ hk' hr => U.restart_le (hk'.trans hk) hr) τ
  have := max_le hτ (show sp.ts s ≤ sp.ts s + sp.Δ by linarith [sp.toParams.hΔ])
  change _ ≤ max τ (sp.ts s) + sp.Δ at h
  linarith

/-- **A vote of the slot by a validator still honest at the confirmation is held with a stamp before
the cutoff.** -/
theorem vote_in_time {x : Fin sp.n} {j : Nat} {e : AC.Em sp (List (FG.Att sp.n))}
    (hv : HVoteAt tr H x j e) (hxd : x ∈ H (tr.time i)) (hes : e.msg.slot = s) :
    e.msg ∈ (tr.projAC.state y i).pool s ∧
      (tr.projAC.state y i).voteStamp e.msg < AC.ETime.of (sp.ts s + 2 * sp.Δ) := by
  have hr := U.local_run
  have hΔ := sp.toParams.hΔ
  have hts : sp.ts (s + 1 : Nat) = sp.ts s + 4 * sp.Δ := by
    simp only [ACParams.ts]; push_cast; ring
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
  rcases (AC.messageServedBefore_iff _ _ _ _).mp hold with ⟨k, hk, hjk, hp, hkt⟩ | hret
  · -- processed at `k`, in the slot: the pool holds it from then on, since no restart follows
    have hkt' := hkt.trans_le (U.deadline_le htj hk)
    change tr.time k < _ at hkt'
    have hki : k < i := lt_of_le_of_ne hk (by rintro rfl; exact absurd U.cutoff_le (not_le.2 hkt'))
    have hsk : sp.slot (tr.time k) = s :=
      AC.slot_of_mem sp s (hsj.trans hjk) (by rw [hts]; linarith)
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
    obtain ⟨k₁, hk₁, ⟨ℓ₁, hc₁, hs₁⟩, hst₁, -⟩ :=
      AC.pool_origin_sent hr U.run.vstart U.honest i e.msg (by rw [hst, hes]; exact hpool)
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
    have hev := (AC.poolEvidenceBefore_iff _ _ _).mp
      (((AC.upTo_retainedBefore U.run.time_mono le_rfl).2 hret).evidence hr U.honest)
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
    Q ∈ ℓ.frame.tree ∧
      (tr.projAC.state y i).blockStamp Q.root < AC.ETime.of (sp.ts s + 2 * sp.Δ) := by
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

/-- **An honest vote whose head is above the reader's finalized block arrives in time.** -/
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

end ServedUpdate

/-- **An honest vote arrives in time**: an honest vote of slot `s` whose head is above the updater's
`Σ.F` is in its pool, resolved before `t_s + 2Δ`, and its head is in the updater's frame. The update
itself may be after the service bound `b`; only the delivery cutoff `t_s + 2Δ` must be within it. -/
theorem honest_vote_at_update_by
    {sp : ACParams} {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
    {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
    {ini : Fin sp.n → (goldilocksNode sp).State} {ΔF a κ b : Time}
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
  ServedUpdate.vote_arrives ⟨run, acRun, hsync, hy, hu, hsb, ha, hκ⟩ hv hxd hes hQU hhead hFQ

end Consensus.Goldilocks.Compose.Growing.SleepyKernel
end

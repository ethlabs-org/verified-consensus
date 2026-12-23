module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Ancestry
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.FreshLock
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.PrefixBase
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FreshVotesRelay
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.HonestProposal
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.LocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Projection.SignTick
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SignedTick
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.HealthyEffective
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.UpdateSlot
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Relay
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Trivial

public section

/-! # Fresh updates: unlock, selection and viability -/

namespace Consensus.Goldilocks.Healing.Growing

/-! ## Older locks after an honest next-slot unlock

Only the receiver's execution through the receiving cut is retained. The supporting
committee belongs to the unlock frame, rather than a run-wide honest cohort.
-/

section

open AC (ACParams Payload)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}

/-- A vote branch of the prefix through `d` is a vote branch of the run at a time `≤ d`. -/
theorem voteBranchAt_upTo_iff (hm : Monotone tr.time) {d : Time} {y : Fin sp.n} {j : Nat}
    {ell : ACLabel (goldilocksNode sp)} {R : AC.ACState sp.n} :
    AC.VoteBranchAt (tr.projAC.upTo d) y j ell R ↔
      tr.time j ≤ d ∧ AC.VoteBranchAt tr.projAC y j ell R := by
  rw [AC.voteBranchAt_iff, AC.voteBranchAt_iff, Trace.upTo_callAt, and_assoc]
  exact and_congr_right fun ht => by
    rw [Trace.upTo_state tr.projAC y fun _ hk => (hm hk.le).trans ht]
    exact .rfl

/-- A supporting half-committee at a receiver's next-slot vote branch clears old incompatible
labels for a receiver that is still honest at the later observation, from starts up to the vote
permission. The branch need not emit, so the receiver need not vote in that slot. -/
theorem older_locks_compatible_after_unlock_at
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr)
    {y : Fin sp.n} {j k u : Nat} (hy : y ∈ H (tr.time k))
    {ell : ACLabel (goldilocksNode sp)} {R : AC.ACState sp.n}
    (hb : AC.VoteBranchAt tr.projAC y j ell R) (hs : sp.slot (tr.time j) = u + 1) (hjk : j < k)
    {P : AC.Blk sp.n (List (FG.Att sp.n))} (hPt : P ∈ ell.frame.tree)
    {S : Set (Fin sp.n)}
    (hS : ∀ x ∈ S,
      x ∈ AC.equivocators (AC.mergedVoteView sp R ell.frame (u + 1)).votes ∨
        ∃ v ∈ (AC.mergedVoteView sp R ell.frame (u + 1)).support,
          v.val = x ∧ (v.slot : Int) = u ∧ AC.AncR ell.frame P v.head)
    (hhalf : sp.committeeSize ≤ 2 * S.ncard) :
    ∀ l ∈ (tr.projAC.state y k).locks, l.slot < u →
      ∀ L ∈ tr.HonestBlocksAt H, L.root = l.block →
        Compatible (tr.HonestBlocksAt H) L P := by
  have hr := ((Compose.Growing.goldilocks_ac_projection_from hrun hnc).upTo
    (hrun.time_nonneg k)).localRun
  rw [← Compose.Growing.projAC_upTo_state hrun le_rfl]
  exact AC.older_locks_compatible_after_unlock_branch hr hy
    ((voteBranchAt_upTo_iff hrun.time_mono).2 ⟨hrun.time_mono hjk.le, hb⟩) hs hjk hPt hS hhalf

end

/-! ## Fresh fast locks and their adjacent report reads

The update and report are consecutive actual calls. Local execution is retained only
through their common timestamp; no later honesty of the original proposer is required.
-/

section

open AC (ACParams Payload gbar)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
variable {hold : Time}

/-- Explicit joinedness, rather than a stronger GST margin, supplies actual votes
by the slot deadline from the healthy base on that deadline's prefix. -/
theorem honest_votes_of_joined_before_at {K : AC.CommitteeDict sp.n}
    {g : Time} {u : Nat}
    (hS : AC.HealthyBaseUpTo K (tr.projAC.upTo (sp.ts u + sp.Δ))
      (H (sp.ts u + sp.Δ)) ((tr.upTo (sp.ts u + sp.Δ)).HonestBlocks (H (sp.ts u + sp.Δ)))
      proposer g (sp.ts u + sp.Δ))
    (hgu : gbar g ≤ sp.ts u)
    (hjoin : ∀ x, x ∈ H (sp.ts u + sp.Δ) →
      AC.JoinedAt tr.projAC x (sp.ts u + sp.Δ)) :
    ∀ x, x ∈ H (sp.ts u + sp.Δ) → x ∈ K.committee u →
      ∃ j e, AC.VoteAt tr.projAC x j e ∧ e.msg.slot = u ∧
        tr.time j ≤ sp.ts u + sp.Δ := by
  intro x hx hxK
  obtain ⟨j, e, hv, hs, ht⟩ := AC.honest_votes_of_joined_before hS hgu le_rfl
    (fun x hx => (AC.upTo_joinedAt le_rfl).mpr (hjoin x hx)) x hx hxK
  exact ⟨j, e, (AC.upTo_voteAt.mp hv).2, hs, ht⟩

/-- Explicit joinedness gives every honest node, committee member or not, a vote branch of the
slot by its deadline, from the healthy base on that deadline's prefix. -/
theorem honest_vote_branches_of_joined_before_at {K : AC.CommitteeDict sp.n}
    {g : Time} {u : Nat}
    (hS : AC.HealthyBaseUpTo K (tr.projAC.upTo (sp.ts u + sp.Δ))
      (H (sp.ts u + sp.Δ)) ((tr.upTo (sp.ts u + sp.Δ)).HonestBlocks (H (sp.ts u + sp.Δ)))
      proposer g (sp.ts u + sp.Δ))
    (hgu : gbar g ≤ sp.ts u)
    (hjoin : ∀ x, x ∈ H (sp.ts u + sp.Δ) →
      AC.JoinedAt tr.projAC x (sp.ts u + sp.Δ)) :
    ∀ x, x ∈ H (sp.ts u + sp.Δ) →
      ∃ j ell R, AC.VoteBranchAt tr.projAC x j ell R ∧ sp.slot (tr.time j) = u ∧
        tr.time j ≤ sp.ts u + sp.Δ := by
  intro x hx
  obtain ⟨j, ell, R, hb, hs, ht⟩ := AC.honest_vote_branches_of_joined_before hS hgu le_rfl
    (fun x hx => (AC.upTo_joinedAt le_rfl).mpr (hjoin x hx)) x hx
  exact ⟨j, ell, R, ((voteBranchAt_upTo_iff hS.run.localRun.time_mono).1 hb).2, hs, ht⟩

/-- Wakefulness and the receiver's restart cutoff produce the actual joined update, whether or
not its tick signs, from any vote-permitted start. -/
theorem update_call_of_awake_at
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr)
    {g b : Time}
    (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    (hnr : NoRestartAfter tr H (gbar g)) {u : Nat}
    (hmargin : gbar g + 2 * sp.Δ ≤ sp.ts u)
    (hTb : sp.ts (u + 1 : Nat) + 2 * sp.Δ ≤ b)
    {y : Fin sp.n} (hy : y ∈ H (sp.ts (u + 1 : Nat) + 2 * sp.Δ)) :
    ∃ k ell, AC.UpdateAt tr.projAC y k u ell := by
  have hΔ := sp.toParams.hΔ
  have hu0 := Compose.Growing.ts_natCast_nonneg (sp := sp) u
  have hT : sp.ts (u + 1 : Nat) + 2 * sp.Δ = sp.ts u + 6 * sp.Δ := by rw [AC.ts_succ]; ring
  rw [hT] at hy hTb
  obtain ⟨k, ell, hu⟩ := Healing.update_call_of_awake
    (hrun.upTo (show 0 ≤ sp.ts u + 6 * sp.Δ by linarith)) hy
    ⟨hawake y _ hy (by linarith) hTb, le_rfl⟩ fun i hi => by
      rw [RunTrace.upTo_projAC, Compose.Growing.projAC_upTo_state hrun hi.le]
      exact joined_of_restart_le_at hrun hnc hy (u := u) (by linarith)
        (fun r _ hyr hrs => (hnr y r hyr hrs).trans (by linarith)) hi
  rw [RunTrace.upTo_projAC] at hu
  exact ⟨k, ell, ((AC.upTo_updateAt hrun.time_mono).mp hu).2⟩

/-- Signing ticks supply the joined update and its adjacent to-FG call. -/
theorem update_toFG_calls_of_awake_at
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr)
    {g b : Time}
    (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    (hnr : NoRestartAfter tr H (gbar g)) {u : Nat}
    (hmargin : gbar g + 2 * sp.Δ ≤ sp.ts u)
    (hTb : sp.ts (u + 1 : Nat) + 2 * sp.Δ ≤ b)
    {sign : Fin sp.n → Time → Bool} (hcal : tr.SignCalendarAt proposer dg H sign)
    {y : Fin sp.n} (hy : y ∈ H (sp.ts (u + 1 : Nat) + 2 * sp.Δ))
    (hsign : sign y (sp.ts (u + 1 : Nat) + 2 * sp.Δ) = true) :
    ∃ k ell ell', AC.UpdateAt tr.projAC y k u ell ∧
      tr.projAC.CallAt y (k + 1) ell' ∧ ell'.call = .toFG ∧
      tr.time (k + 1) = sp.ts (u + 1 : Nat) + 2 * sp.Δ ∧
      ell'.frame = ell.frame := by
  have hΔ := sp.toParams.hΔ
  have hu0 := Compose.Growing.ts_natCast_nonneg (sp := sp) u
  have hT : sp.ts (u + 1 : Nat) + 2 * sp.Δ = sp.ts u + 6 * sp.Δ := by rw [AC.ts_succ]; ring
  rw [hT] at hy hTb hsign ⊢
  obtain ⟨j, w, hg⟩ := signTickAt_of_calendar_at hrun hcal hy (by linarith)
    ⟨4 * (u : Int) + 6, by simp only [ACParams.ts]; ring⟩ (hawake y _ hy (by linarith) hTb) hsign
  obtain ⟨ell, ell', hc, hcall, ht, hc', hto, ht', hfr⟩ :=
    Healing.toFG_second_cut_of_signing_tick hg (Healing.not_proposes_update_time y u)
      fun i c hci hti => hrun.cutLaw y i c hci (hti ▸ hy)
  exact ⟨j, ell, ell', ⟨hc, hcall, ht, joined_of_restart_le_at hrun hnc hy (u := u) (by linarith)
    (fun r _ hyr hrs => (hnr y r hyr hrs).trans (by linarith)) ht⟩, hc', hto, ht', hfr⟩

/-- Once selection and no-veto are known, local execution inserts the fresh fast lock.
The conclusion keeps its two-slot lifetime independently of the service proof. From any start. -/
theorem fresh_fast_lock_of_selection_at
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr)
    {y : Fin sp.n} {k u : Nat} (hy : y ∈ H (tr.time k))
    {ell : ACLabel (goldilocksNode sp)}
    {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hu : AC.UpdateAt tr.projAC y k u ell) (hPt : P ∈ ell.frame.tree)
    (hconf : AC.getConfirmation sp (tr.projAC.state y k) ell.frame u = some P)
    (hnv : ¬ AC.conflictsWithLock sp (tr.projAC.state y k).locks ell.frame (tr.time k) P)
    (hfast : AC.fastSelect sp (tr.projAC.state y k) ell.frame u P = some P)
    (hva : ell.frame.viableAncestor P = P) :
    ∃ e, u + 2 ≤ e ∧
      (⟨P.root, u, true, e⟩ : AC.Lock) ∈ (tr.projAC.post k).locks := by
  have hr := ((Compose.Growing.goldilocks_ac_projection_from hrun hnc).upTo
    (hrun.time_nonneg k)).localRun
  have hs := Compose.Growing.projAC_upTo_state hrun (y := y) (le_refl (tr.time k))
  have hpost := Obligations.post_of_update hr hy
    ((AC.upTo_updateAt hrun.time_mono).2 ⟨le_rfl, hu⟩)
  have hwf := AC.locksWF_state hr hrun.vstart hy k
  rw [Trace.upTo_post, hs, Trace.upTo_time] at hpost
  rw [hs] at hwf
  have hslot : sp.slot (tr.projAC.time k) = u + 1 :=
    (congrArg sp.slot hu.2.2.1).trans (AC.update_slot sp)
  rw [hpost]
  exact AC.fastLock_mem_updateConfirmation_floor hPt hva hconf hnv hfast
    (by rw [hslot]; have := sp.two_le_k; omega) (fun l hl => hwf.cap hl) (by omega)

/-- At an actual update the warm unanimous pool forces confirmation and fast
selection, at the slot committees `K` of a run from `K`'s committee start. The proposer's
acceptance of `P` at `t_u` reaches the updating node early, as do the votes. No
lock-compatibility premise is used to select the raw result. -/
theorem unanimous_update_selection_at
    {K : AC.CommitteeDict sp.n}
    {g ΔF b : Time} {u : Nat}
    {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr
      (AC.committeeStart sp.genesisRoot K))
    (hnc : Compose.NoCollRun dg tr) (hsvc : ResetService tr H g ΔF b hold)
    (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    (hcatch : CatchRun tr H g (2 * sp.Δ)) (hnr : NoRestartAfter tr H (gbar g))
    (hmargin : gbar g + 2 * sp.Δ ≤ sp.ts u)
    (hjoin : ∀ x, x ∈ H (sp.ts u + sp.Δ) → AC.JoinedAt tr.projAC x (sp.ts u + sp.Δ))
    (hTb : sp.ts (u + 1 : Nat) + 2 * sp.Δ ≤ b)
    {z : Fin sp.n} (hz : z ∈ H (sp.ts u + sp.Δ)) (hdes : z = proposer u)
    {kP : Nat} (hP : tr.ProposesAt z kP P) (hPs : P.slot = u)
    (hun : ∀ x i e, x ∈ H (tr.time i) → AC.VoteAt tr.projAC x i e →
      e.msg.slot = u → e.msg.head = P.root)
    {y : Fin sp.n} {k : Nat} (hy : y ∈ H (tr.time k))
    {ell : ACLabel (goldilocksNode sp)} (hu : AC.UpdateAt tr.projAC y k u ell)
    (hK : CommitteeHalfUpTo tr H K g b)
    (hvi : P ∈ ell.frame.viableTree ell.frame.tree)
    (hva : ell.frame.viableAncestor P = P) :
    P ∈ ell.frame.viableTree ell.frame.tree ∧
      AC.getConfirmation sp (tr.projAC.state y k) ell.frame u = some P ∧
      AC.fastSelect sp (tr.projAC.state y k) ell.frame u P = some P ∧
      ell.frame.viableAncestor P = P := by
  have _ := hdes
  have hΔ := sp.toParams.hΔ
  have hts := AC.ts_succ (sp := sp) u
  have hgu : gbar g ≤ sp.ts u := by linarith
  have hkt : tr.time k = sp.ts u + 6 * sp.Δ := hu.2.2.1
  have hshort : sp.ts u + sp.Δ ≤ tr.time k := by linarith
  have hlate : sp.ts u + 2 * sp.Δ ≤ tr.time k := by linarith
  have hkb : tr.time k ≤ b := by linarith
  have hS := hK.healthy_base_before_at hrun hnc hsvc hawake hcatch (hrun.time_nonneg k) hkb
  obtain ⟨hPhi, hsub⟩ := Compose.Growing.frameIn_at hrun hnc hy hu.1
  have hrs : ∀ j ≤ k, tr.projAC.RestartAt y j → tr.time j ≤ gbar g := fun j hj hrs =>
    hnr y j (hrun.antitone (hrun.time_mono hj) hy) (Compose.projAC_restartAt.mp hrs)
  -- the proposer accepts `P` at `t_u`, so the updating node accepts it before `t_u + Δ`
  have ht : tr.time kP = sp.ts u := by
    simpa only [sp.slotTime_eq, hPs, ACParams.ts] using hP.2.2
  have hzk : z ∈ H (tr.time kP) := hrun.antitone (by linarith) hz
  obtain ⟨ella, hca, hcalla, hta⟩ := Consensus.Goldilocks.Growing.LocalRun.accept_next
    hrun.toLocalRun hzk (Consensus.Goldilocks.Growing.LocalRun.accept_of_proposesAt hrun.toLocalRun
      hnc hrun.genesis_root_ok (fun y => Compose.requirements_from sp (hrun.vstart y)) hzk hP).1
  have ha : tr.projAC.AcceptAt z (kP + 1) P := ⟨ella, Compose.projAC_callAt.2 hca, hcalla⟩
  have hza : z ∈ H (tr.time (kP + 1)) := hta ▸ hzk
  have hPg := AC.accept_ne_genesis sp
    (Compose.Growing.acRun_upTo hrun hnc (hrun.time_nonneg (kP + 1))).localRun hza
    (ACTrace.upTo_acceptAt.mpr ⟨le_rfl, ha⟩)
  obtain ⟨q, -, haq, hqt⟩ := accepted_relay_before_at hrun hsvc hnr hza ha
    (by rwa [hta, ht]) hy hu.1 (by rwa [hta, ht]) ((hPhi.rooted.2 P hvi.1).mono hsub)
  have hbs := Compose.Growing.blockStamp_lt_of_acceptedBefore_at hrun hnc hy hu.1 hvi.1
    (T := sp.ts u + 2 * sp.Δ) (Or.inr ⟨q, haq, by change tr.time q < _; linarith⟩)
    (fun j hj h => by linarith [hrs j hj h]) hlate
  have hvotes := honest_votes_of_joined_before_at (hK.healthy_base_before_at hrun hnc hsvc hawake
    hcatch (Compose.Growing.ts_add_delta_nonneg u) (hshort.trans hkb)) hgu hjoin
  have hst := Compose.Growing.projAC_upTo_state hrun (y := y) (le_refl (tr.time k))
  obtain ⟨hconf, hfast⟩ := AC.confirmation_of_unanimous_early_pool (A := tr.projAC.state y k)
    (H := H (tr.time k)) hPhi hvi.1 hPg K (hK.facts.hsize u) (hst ▸ hS.hP.1 y hy k u)
    (hK.cs2 u hgu (by linarith) _ (hrun.time_nonneg k) hkb)
    (Compose.Growing.state_pool_slot_at hrun hnc hy u) fun x hx hxK => by
    obtain ⟨i, e, hv, hes, hit⟩ := hvotes x (hrun.antitone hshort hx) hxK
    have hxi := hrun.antitone (hit.trans hshort) hx
    have heP := hun x i e hxi hv hes
    have hrst : ∀ j ≤ k, ACTrace.RestartAt (tr.projAC.upTo (tr.time k)) y j →
        tr.time j < sp.ts u := fun j hj h => by
      linarith [hrs j hj (ACTrace.upTo_restartAt.mp h).2]
    obtain ⟨hm, hvs⟩ := hst ▸ AC.honest_vote_early_pool_before hS hy
      ((Trace.upTo_callAt _).mpr ⟨le_rfl, hu.1⟩) hgu hlate le_rfl
      (fun j hj t _ => Compose.ac_deadline_le_of_restarts
        (fun r hr hrs => (hrst r (hr.trans hj) hrs).le) t)
      hrst hx (AC.upTo_voteAt.mpr ⟨hit.trans hshort, hv⟩) hes k (Or.inl rfl)
    refine ⟨e.msg, hm, (Compose.Growing.castAt_spec_at hrun hnc hxi hv.choose_spec).1, heP,
      AC.resolutionTime_lt_of hPhi hvi.1 heP.symm (by omega) hvs (heP ▸ hbs), ?_⟩
    intro v hv' hvx
    obtain ⟨r, -, e', he', rfl⟩ := Compose.Growing.pool_vote_at hrun hnc hy hv' (hvx ▸ hx)
    rw [hvx] at he'
    obtain ⟨-, rfl⟩ := Compose.Growing.one_vote_per_slot_at hrun hnc he'
      (Compose.Growing.hVoteAt_iff.2 ⟨hxi, hv⟩)
      ((Compose.Growing.state_pool_slot_at hrun hnc hy u _ hv').trans hes.symm)
    rfl
  exact ⟨hvi, hconf, hfast, hva⟩

end

end Consensus.Goldilocks.Healing.Growing

end

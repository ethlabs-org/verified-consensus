module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.SelectedReadCommittee
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.SideCount
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Restarts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.CountedVoter
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Relay
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Trivial
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Selected outage result counts

Actual AC ticks are located by the supplied calendar, without a fixed offset.
Joining is transported only in the direction needed to produce a vote.
-/

namespace Consensus.Goldilocks.Compose.Growing
open AC (ACParams Payload Vote)

variable {sp : ACParams}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {horizon : Time}
  {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  (D : OutageLockPremisesWith law labels horizon tr H proposer dg ini)

include D

/-- A selected tick produces the honest committee member's vote, even when
admission cuts precede the AC tick in its engine-event group. -/
theorem vote_of_awake_joined_at_with {y : Fin sp.n} {s : Nat}
    (hy : y ∈ H (sp.ts s + sp.Δ)) (hyK : y ∈ D.K.committee s)
    (hw : tr.awake y (sp.ts s + sp.Δ))
    (hj : AC.JoinedAt tr.projAC y (sp.ts s + sp.Δ)) :
    ∃ k e, HVoteAt tr H y k e ∧ e.msg.slot = s ∧ tr.time k ≤ sp.ts s + sp.Δ := by
  simpa only [hVoteAt_iff, and_assoc] using
    Generic.selected_vote_of_awake_joined D.hrun.toLocalRun D.calendar D.acRun hy
      (fun i hi => (D.facts.hGate _ (ts_add_delta_nonneg s) y hy i hi s).mpr hyK) hw hj

/-- Counted votes are committee votes. -/
private theorem counted_mem_committee {y : Fin sp.n} {k m : Nat}
    (hy : y ∈ H (tr.time k)) {C : AC.Blk sp.n (List (FG.Att sp.n))}
    {CV : Set (Vote sp.n)} (hR : AC.ResultAt tr.projAC y k m C CV)
    {v : Vote sp.n} (hv : v ∈ CV) : v.val ∈ D.K.committee m := by
  obtain ⟨ℓ, -, -, rfl⟩ := hR
  exact D.facts.hP.1 _ y hy k (fun _ hk => D.hrun.time_mono hk.le) m v hv.1

/-- A counted vote of a validator honest at the update was cast earlier and extends the result. -/
private theorem selected_counted_honest {y : Fin sp.n} {k m : Nat}
    (hy : y ∈ H (tr.time k)) {C : AC.Blk sp.n (List (FG.Att sp.n))}
    {CV : Set (Vote sp.n)} (hR : AC.ResultAt tr.projAC y k m C CV)
    {v : Vote sp.n} (hv : v ∈ CV) (hvH : v.val ∈ H (tr.time k)) :
    ∃ j < k, ∃ e, HVoteAt tr H v.val j e ∧ e.msg.slot = m ∧
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg C := by
  obtain ⟨ℓ, hu, -, rfl⟩ := hR
  obtain ⟨hvp, -, -, R, hR, hRr, hCR⟩ := hv
  obtain ⟨j, hj, e, he, rfl⟩ := SleepyKernel.pool_vote_at D.hrun D.acRun hy hvp hvH
  have hΦU := (SleepyKernel.frameIn_at D.hrun D.acRun hy hu.1).2
  exact ⟨j, hj, e, he, SleepyKernel.state_pool_slot_at D.hrun D.acRun hy m _ hvp,
    R, hΦU hR, hRr, hCR.mono hΦU⟩

private theorem selected_voter_of_ready {y : Fin sp.n} {k m : Nat}
    {ℓ : ACLabel (AC.goldilocksAC sp (List (FG.Att sp.n)))}
    (hy : y ∈ H (tr.time k)) (hu : AC.UpdateAt tr.projAC y k m ℓ) (hm : D.r ≤ m)
    {x : Fin sp.n} (hx : x ∈ H (sp.ts m + sp.Δ)) (hxK : x ∈ D.K.committee m)
    (haw : tr.awake x (sp.ts m + sp.Δ))
    (hjn : AC.JoinedAt tr.projAC x (sp.ts m + sp.Δ)) :
    x ∈ AC.voters {v | v ∈ (tr.projAC.state y k).pool m} := by
  obtain ⟨k', e, hve, hes, -⟩ := vote_of_awake_joined_at_with D hx hxK haw hjn
  obtain ⟨hx', ℓ', hc⟩ := hVoteAt_iff.mp hve
  have hval := (SleepyKernel.castAt_spec_at D.hrun D.acRun hx' hc).1
  rw [SleepyKernel.projAC_state_at D.hrun hy, ← hval]
  exact AC.voter_of_backed (D.PG y k m ℓ hy hu hm x k' e hve hes)

private theorem selected_voter_early {y x : Fin sp.n} {k m : Nat}
    {ℓ : ACLabel (AC.goldilocksAC sp (List (FG.Att sp.n)))}
    (hy : y ∈ H (tr.time k)) (hu : AC.UpdateAt tr.projAC y k m ℓ)
    (hb : sp.ts m + 2 * sp.Δ ≤ D.b₀) (hx : x ∈ H (tr.time k))
    (hxK : x ∈ D.K.committee m) (haw : tr.awake x (sp.ts m + sp.Δ))
    (hjn : AC.JoinedAt tr.projAC x (sp.ts m + sp.Δ)) :
    x ∈ AC.voters {v | v ∈ (tr.projAC.state y k).pool m} := by
  have hΔ := sp.toParams.hΔ
  have hm := D.hrun.time_mono
  have ht : tr.time k = sp.ts m + 6 * sp.Δ := hu.2.2.1
  obtain ⟨j, e, hv, hes, hj⟩ := vote_of_awake_joined_at_with D
    (D.hrun.antitone (by linarith) hx) hxK haw hjn
  obtain ⟨hxj, ℓj, hc, hem⟩ := hVoteAt_iff.mp hv
  obtain ⟨hval, hslot, -⟩ := SleepyKernel.castAt_spec_at D.hrun D.acRun hxj ⟨hc, hem⟩
  have hsk := (AC.ts_le_iff_le_slot sp (D.hrun.time_nonneg j) m).mpr (by omega)
  have h := AC.Growing.sync_window_before_forward D.acRun.localRun
    ⟨D.hpreSvc.message, D.hpreSvc.acRelay⟩ hxj ⟨ℓj, hc, Or.inl ⟨e, hem, rfl⟩⟩
    (D.hrun.time_nonneg j) (show tr.time j + sp.Δ ≤ D.b₀ by linarith) hy hu.1
    (fun j' hj' hrs => (Compose.update_restarts (D.acRun.upTo (D.hrun.time_nonneg k)).localRun hy
      ((AC.upTo_updateAt hm).mpr ⟨le_rfl, hu⟩) j' hj'
      (ACTrace.upTo_restartAt.mpr ⟨hm hj', hrs⟩)).trans hsk)
    (show tr.time j + sp.Δ ≤ tr.time k by linarith)
    (fun t h₁ h₂ => by
      change tr.time j ≤ t at h₁
      change t < tr.time j + sp.Δ at h₂
      have := AC.slot_of_mem sp m (hsk.trans h₁) (by rw [AC.ts_succ]; linarith)
      omega)
  rw [hes] at h
  exact hval ▸ AC.voter_of_backed h

private theorem selected_holder_ready {x : Fin sp.n} (hx : x ∈ D.A₀) {m : Nat}
    (hm : D.j₀ + 1 ≤ m) (hmK : m ≤ D.j₀ + sp.k)
    (hcall : ∃ y i, y ∈ H (tr.time i) ∧ tr.IsCall y i ∧ sp.ts m + sp.Δ ≤ tr.time i) :
    tr.awake x (sp.ts m + sp.Δ) ∧ AC.JoinedAt tr.projAC x (sp.ts m + sp.Δ) := by
  have hΔ := sp.toParams.hΔ
  have hj := ts_le_ts (sp := sp) (show D.j₀ ≤ m - 1 by omega)
  have hmK' := ts_le_ts (sp := sp) hmK
  have hm1 := AC.ts_succ (sp := sp) (m - 1)
  rw [Nat.sub_add_cancel (by omega)] at hm1
  have hz := D.hzc (sp.ts m + sp.Δ) (by linarith) hcall
  refine ⟨D.hA₀awake x hx _ (by linarith [D.ha]) hz,
    (Compose.projAC_joinedAt_iff D.hrun.time_nonneg x _).mp fun k hk hkt => ?_⟩
  have hslot := AC.slot_of_mem sp m (show sp.ts m ≤ sp.ts m + sp.Δ by linarith)
    (by rw [AC.ts_succ]; linarith)
  change 0 < sp.slot (sp.ts m + sp.Δ) ∧
    tr.time k ≤ sp.toParams.slotTime (sp.slot (sp.ts m + sp.Δ) - 1)
  rw [hslot, sp.slotTime_eq]
  refine ⟨by omega, ?_⟩
  change tr.time k ≤ sp.ts (m - 1 : Nat)
  linarith [D.hA₀join x hx k hk (hkt.trans hz), D.ha]

/-- Every unpolluted selected result has an earlier honest vote extending it. -/
theorem result_extending_vote_at_with {y : Fin sp.n} {k m : Nat}
    (hy : y ∈ H (tr.time k)) {C : AC.Blk sp.n (List (FG.Att sp.n))}
    {CV : Set (Vote sp.n)} (hR : AC.ResultAt tr.projAC y k m C CV)
    (hm : m ≤ D.j₀ ∨ D.r ≤ m) :
    ∃ x j e, j < k ∧ HVoteAt tr H x j e ∧ e.msg.slot = m ∧
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg C := by
  obtain ⟨ℓ, hu, -, -⟩ := id hR
  have ht : tr.time k = sp.ts m + 6 * sp.Δ := hu.2.2.1
  have hΔ := sp.toParams.hΔ
  have hslot := (D.hBK _ ⟨y, k, hy, ⟨_, projAC_callAt.mp hu.1⟩, le_rfl⟩).slotK m (tr.time k)
    (Nat.zero_le _) (by linarith) le_rfl ht.le
  obtain ⟨v, hv, hvT⟩ := (Compose.exists_counted_of_participants hR · hslot)
    fun x ⟨hxK, hx, hw, hj⟩ => hm.elim
      (fun hm => selected_voter_early D hy hu
        (by linarith [ts_le_ts (sp := sp) hm, D.hj₀.1]) hx hxK hw hj)
      fun hm => selected_voter_of_ready D hy hu hm (D.hrun.antitone (by linarith) hx) hxK hw hj
  obtain ⟨j, hj, e, h⟩ := selected_counted_honest D hy hR hv
    (hvT.elim (fun h => h.2.1) fun h => not_not.mp fun hn =>
      h ⟨counted_mem_committee D hy hR hv, hn⟩)
  exact ⟨v.val, j, e, hj, h⟩

/-- An unpolluted selected result is compatible with the protected block.
Every count is taken at the actual writer's update cut. -/
theorem OutageVoteInvWith.result_compatible_at_with {i : Nat} (hinv : OutageVoteInvWith D i)
    {y : Fin sp.n} {k : Nat} (hk : k ≤ i) (hy : y ∈ H (tr.time k))
    {m : Nat} {C : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)}
    (hR : AC.ResultAt tr.projAC y k m C CV) (hm : m ≤ D.j₀ ∨ D.r ≤ m) :
    Compatible (tr.HonestBlocksAt H) C D.P := by
  have hΔ := sp.toParams.hΔ
  obtain ⟨ℓ, hu, hC, _⟩ := id hR
  have ht : tr.time k = sp.ts m + 6 * sp.Δ := hu.2.2.1
  have hcallk : tr.IsCall y k := ⟨_, projAC_callAt.mp hu.1⟩
  have hj₀ := D.hj₀.1
  have hrk := D.hrk
  have hσ := D.hσ
  rcases lt_or_ge m D.j₀ with hlt | hge
  · -- an origin within the outage's start
    rcases D.hP.2 with hg | hP
    · have hCt := (AC.deepest_mem hC).1.1
      rw [SleepyKernel.frame_of_projAC_at D.hrun hy hu.1] at hCt
      obtain ⟨hG, hGC⟩ := SleepyKernel.genesis_anc_at D.geometry (D.hrun.time_nonneg k)
        (D.call_le_horizon y k hcallk) (fun _ hj => D.hrun.time_mono hj.le) hy hCt.1
      rw [D.coherent.1 D.hP.1 hG hg]
      exact Or.inr hGC
    · have hts := ts_le_ts (sp := sp) (show m + 1 ≤ D.j₀ from hlt)
      rw [AC.ts_succ] at hts
      exact D.hpre.origins_compatible C m D.P D.σ (OriginWithin.of_result hy (by linarith) hR) hP
  have finish : ∀ {e : AC.Em sp (List (FG.Att sp.n))},
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg C → VoteCompat (tr.HonestBlocksAt H) e.msg D.P →
      Compatible (tr.HonestBlocksAt H) C D.P := fun ⟨_, hR, hRr, hCR⟩ =>
    compatible_of_voteCompat D.coherent hR hRr hCR
  by_cases hband : D.r ≤ m ∧ m ≤ D.j₀ + sp.k
  · have hmK := ts_le_ts (sp := sp) hband.2
    have hcall : ∀ t ≤ tr.time k, ∃ x i, x ∈ H (tr.time i) ∧ tr.IsCall x i ∧ t ≤ tr.time i :=
      fun t ht => ⟨y, k, hy, hcallk, ht⟩
    obtain ⟨v, hv, hvT⟩ := (Compose.exists_counted_of_participants hR ·
        (D.hopponentsK m hge hband.2 (hcall _ (by linarith)))) fun x ⟨hxK, hx⟩ => by
      have hcm := hcall (sp.ts m + sp.Δ) (by linarith)
      obtain ⟨haw, hjn⟩ := selected_holder_ready D hx (by omega) hband.2 hcm
      exact selected_voter_of_ready D hy hu hband.1
        (D.hrun.antitone (D.hzc _ (by linarith) hcm) (D.hA₀ hx)) hxK haw hjn
    have hvn : v.val ∈ H D.z ∧ v.val ∉ D.W := by
      rcases hvT with h | h
      · exact ⟨D.hA₀ h.2, Set.disjoint_left.mp D.hW.2 h.2⟩
      · have hK := counted_mem_committee D hy hR hv
        exact ⟨by_contra fun hn => h ⟨hK, Or.inl hn⟩, fun hn => h ⟨hK, Or.inr hn⟩⟩
    obtain ⟨j, hj, e, hve, hes, hext⟩ := selected_counted_honest D hy hR hv
      (D.hrun.antitone (D.hzc _ (by linarith) (hcall _ le_rfl)) hvn.1)
    exact finish hext (voteCompat_of_not_opponent_with D hinv (hj.trans_le hk) hve (by omega)
      fun _ => hvn)
  · obtain ⟨x, j, e, hj, hve, hes, hext⟩ := result_extending_vote_at_with D hy hR hm
    refine finish hext ?_
    by_cases hmj : m = D.j₀
    · obtain ⟨hx, ℓj, hc⟩ := hVoteAt_iff.mp hve
      have hte := (SleepyKernel.cast_head_fcRoot_at D.hrun D.acRun hx hc).2
      rw [hes, hmj] at hte
      exact (hinv.votes x j (by omega) e hve (by omega) (by omega)
        (Or.inl (by linarith))).voteCompat
    · exact hinv.late x j (by omega) e hve (by omega)

end Consensus.Goldilocks.Compose.Growing
end

module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Setting
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ETimeOrder
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.CarryServed
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Goldilocks Healing: held-vote stamps and the honest batch

Over the healthy setting, with `r = r_AC(ḡ)` (a slot `j` is `≥ r` exactly when `ḡ + 4Δ ≤ t_j`):

* **stamps of held votes** (`stamp_lt_of_held_of_run`, `heldBefore_readPoint_branch`);
* **the honest batch** (`honest_vote_branches_of_joined_before`, `honest_votes_of_joined_before`,
  `honest_votes_in_slot_before`, `honest_voters_half_before`): every honest node joined at the vote
  deadline takes the vote branch of the slot by then, whether or not it is a committee member, and
  the members' branches are votes, at least half the committee size;
* **a fast lock's honest vote** (`fastLock_honest_vote`). -/

namespace Consensus.Goldilocks.AC

variable {FGP : Type} {sp : ACParams} {H : Set (Fin sp.n)}
  {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP} {g b : Time} {proposer : Nat → Fin sp.n}

/-! ## Trivial frames: blocks, stamps, relay and held votes -/

theorem ts_succ (s : Nat) : sp.ts (s + 1 : Nat) = sp.ts s + 4 * sp.Δ := by
  simp only [ACParams.ts]; push_cast; ring

/-- A vote an honest node holds at cut `a` is held at every later cut `b` with no restart in
between, with a stamp before `T` when every cut before `a` and every own vote of its slot are
before `T`. -/
theorem stamp_lt_of_held_of_run
    {ini} (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    (hini : ∀ y, VoteStart sp.genesisRoot (ini y)) {y : Fin sp.n} (hy : y ∈ H)
    {a b : Nat} (hab : a ≤ b) {w : Vote sp.n} (hw : w ∈ (tr.state y a).pool w.slot) {T : Time}
    (hta : ∀ k < a, tr.time k < T) (hwT : sp.ts w.slot + sp.Δ < T)
    (hnr : ∀ k, a ≤ k → k < b → ¬ tr.RestartAt y k) :
    w ∈ (tr.state y b).pool w.slot ∧ (tr.state y b).voteStamp w < ETime.of T := by
  have hmem := pool_mono hr hy hab hnr w.slot hw
  refine ⟨hmem, ?_⟩
  obtain ⟨k, hk, ⟨ℓ, hc, hsend⟩, hst, -⟩ := pool_origin_sent hr hini hy b w hmem
  rw [hst, etime_of_lt_of]
  by_cases hka : k < a
  · exact hta k hka
  rcases hsend with ⟨e, he, rfl⟩ | ⟨-, hnh, -⟩
  · have := vote_time_le hr hy ⟨ℓ, hc, he⟩
    rw [← (castAt_spec hr hy ⟨hc, he⟩).2.1] at this
    linarith only [hwT, this]
  · exact absurd (pool_mono hr hy (not_lt.1 hka) (fun k' h1 h2 => hnr k' h1 (h2.trans hk))
      _ hw) hnh

/-- **A vote of another slot that the state after a vote branch holds, the branch's read point
held**, with its stamp, whether or not the node may vote in the slot. -/
theorem heldBefore_readPoint_branch
    {ini} (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)}
    {R : ACState sp.n} (hb : VoteBranchAt tr y i ℓ R) {w : Vote sp.n}
    (hne : sp.slot (tr.time i) ≠ w.slot) {T : Time}
    (h : w ∈ (tr.state y (i + 1)).pool w.slot ∧ (tr.state y (i + 1)).voteStamp w < ETime.of T) :
    HeldBefore R w T := by
  rcases post_of_voteBranchAt hr hy hb with ⟨-, -, hpost⟩ | ⟨hm, -⟩
  · rwa [state_succ_of_call hb.callAt, hpost] at h
  · obtain ⟨e, hc, rfl, -, hs⟩ := castAt_of_voteBranchAt hr hy hb hm
    obtain ⟨hp, hst⟩ := Compose.readPoint_slot hr hy hc (σ := w.slot) (hs ▸ hne)
    rwa [hp, hst w rfl] at h

/-- Finite service and joinedness at the actual vote deadline take every honest node through the
vote branch of the slot by its deadline, whether or not it may vote in the slot. No `4Δ`
warm-start margin is needed when joinedness is supplied explicitly. -/
theorem honest_vote_branches_of_joined_before {K : AC.CommitteeDict sp.n}
    (hS : HealthyBaseUpTo K tr H U proposer g b)
    {u : Nat} (hgu : gbar g ≤ sp.ts u) (hub : sp.ts u + sp.Δ ≤ b)
    (hjoin : ∀ x ∈ H, JoinedAt tr x (sp.ts u + sp.Δ)) :
    ∀ x ∈ H, ∃ j ell R, VoteBranchAt tr x j ell R ∧ sp.slot (tr.time j) = u ∧
      tr.time j ≤ sp.ts u + sp.Δ := by
  have hr := hS.run.localRun
  have hDelta := sp.toParams.hΔ
  have hg0 := AC.gbar_nonneg g
  intro x hx
  have hslot : sp.slot (sp.ts u + sp.Δ) = u := by
    apply slot_of_mem sp u (by linarith)
    simp only [ACParams.ts]; push_cast; linarith
  obtain ⟨c, ell, hc, hcall, htc⟩ := hS.driven.tick x hx (sp.ts u + sp.Δ) (by linarith)
    ⟨4 * u + 1, by simp only [ACParams.ts]; ring⟩ (hS.awake x hx _ (by linarith) hub)
  have hj : joined sp (tr.state x c) (tr.time c) := by
    unfold joined
    rcases restartTime_state hr hS.run.vstart hx c with h | ⟨r, hrc, hrs, h⟩ <;> rw [h]
    · exact bot_le
    · exact htc ▸ WithBot.coe_le_coe.mpr (hjoin x hx r hrs ((hr.time_mono hrc.le).trans htc.le))
  by_cases hv : (tr.state x c).votedSlot = (sp.slot (tr.time c) : Int)
  · obtain ⟨j, hjc, ell', R, hb, hs⟩ := voteBranchAt_of_votedSlot hr hS.run.vstart hx c _ hv
    exact ⟨j, ell', R, hb, by rw [hs, htc, hslot], (hr.time_mono hjc.le).trans htc.le⟩
  · obtain ⟨R, hb⟩ := voteBranchAt_of_tick hr hx hc hcall (by rw [htc, hslot]) hj hv
    exact ⟨c, ell, R, hb, by rw [htc, hslot], htc.le⟩

/-- Finite service and joinedness at the actual vote deadline supply a vote of every honest
member of the slot's committee: its vote branch (`honest_vote_branches_of_joined_before`) is a
cast. -/
theorem honest_votes_of_joined_before {K : AC.CommitteeDict sp.n}
    (hS : HealthyBaseUpTo K tr H U proposer g b)
    {u : Nat} (hgu : gbar g ≤ sp.ts u) (hub : sp.ts u + sp.Δ ≤ b)
    (hjoin : ∀ x ∈ H, JoinedAt tr x (sp.ts u + sp.Δ)) :
    ∀ x ∈ H, x ∈ K.committee u →
      ∃ j e, VoteAt tr x j e ∧ e.msg.slot = u ∧ tr.time j ≤ sp.ts u + sp.Δ := by
  intro x hx hxK
  obtain ⟨j, ell, R, hb, hs, ht⟩ := honest_vote_branches_of_joined_before hS hgu hub hjoin x hx
  obtain ⟨e, hc, -, -, hes⟩ := castAt_of_voteBranchAt hS.run.localRun hx hb
    (by rw [hs]; exact (trace_mayVote_iff hS.run.localRun hx j u).2 hxK)
  exact ⟨j, e, ⟨ell, hc⟩, hes.trans hs, ht⟩

/-- Every honest member of the slot's committee has an actual vote by the bounded slot deadline
(the committee start lets it vote there). Restart bounds are required only before that deadline,
at the join threshold for this slot. -/
theorem honest_votes_in_slot_before {K : AC.CommitteeDict sp.n} {b : Time}
    (hS : HealthyBaseUpTo K tr H U proposer g b)
    {m : Nat} (hm : gbar g + 4 * sp.Δ ≤ sp.ts m) (hmb : sp.ts m + sp.Δ ≤ b)
    (hrestart : ∀ x ∈ H, ∀ r, tr.time r ≤ sp.ts m + sp.Δ → tr.RestartAt x r →
      tr.time r ≤ sp.ts ((m : Int) - 1)) :
    ∀ x ∈ H, x ∈ K.committee m →
      ∃ j e, VoteAt tr x j e ∧ e.msg.slot = m ∧ tr.time j ≤ sp.ts m + sp.Δ := by
  have hΔ := sp.toParams.hΔ
  refine honest_votes_of_joined_before hS (by linarith) hmb fun x hx r hrs hr => ?_
  rw [slot_of_mem sp m (by linarith) (by rw [ts_succ]; linarith)]
  exact hrestart x hx r hr hrs

/-- The bounded actual honest vote batch occupies at least half the committee size: it holds the
honest members of the slot's committee, fewer than half of which is faulty. -/
theorem honest_voters_half_before {K : AC.CommitteeDict sp.n} {b : Time}
    (hS : HealthyBaseUpTo K tr H U proposer g b)
    {m : Nat} (hm : gbar g + 4 * sp.Δ ≤ sp.ts m) (hmb : sp.ts m + sp.Δ ≤ b)
    (hrestart : ∀ x ∈ H, ∀ r, tr.time r ≤ sp.ts m + sp.Δ → tr.RestartAt x r →
      tr.time r ≤ sp.ts ((m : Int) - 1)) :
    sp.committeeSize ≤ 2 * {x | x ∈ H ∧ ∃ j e, VoteAt tr x j e ∧ e.msg.slot = m ∧
      tr.time j ≤ sp.ts m + sp.Δ}.ncard := by
  have hall := honest_votes_in_slot_before hS hm hmb hrestart
  have hle := Set.ncard_le_ncard (s := K.committee m ∩ H)
    (t := {x | x ∈ H ∧ ∃ j e, VoteAt tr x j e ∧ e.msg.slot = m ∧
      tr.time j ≤ sp.ts m + sp.Δ}) fun x hx => ⟨hx.2, hall x hx.2 hx.1⟩
  have hsplit : (K.committee m ∩ H).ncard + (K.committee m ∩ Hᶜ).ncard = sp.committeeSize := by
    rw [← hS.hsize m]
    exact Set.ncard_inter_add_ncard_sdiff_eq_ncard _ _ (Set.toFinite _)
  have hΔ := sp.toParams.hΔ
  have hf := hS.cs2 m (by linarith) (by linarith)
  omega

/-- A fast lock of an honest node is extended by an honest vote of its slot: the fast test
counts at least half of the committee size in non-equivocating supporters, an optimistic
confirmation three quarters of it in voters, all committee members (P), and fewer than half of
the slot committee is faulty. -/
theorem fastLock_honest_vote
    {ini} (hrun : ACRun proposer tr H U ini) (K : CommitteeDict sp.n)
    (hP : CommitteeP K tr H) {x : Fin sp.n}
    (hx : x ∈ H) {i₀ s : Nat} {B : Blk sp.n FGP} {CV : Set (Vote sp.n)}
    (hfl : FastLockAt tr x i₀ s B CV)
    (hf : 2 * (K.committee s ∩ Hᶜ).ncard < sp.committeeSize) :
    ∃ z ∈ H, ∃ j e, VoteAt tr z j e ∧ e.msg.slot = s ∧ VoteExtends U e.msg B := by
  obtain ⟨hhalf, hcounted⟩ := fastLock_counted hrun hx hfl
  have hpool : ∀ v ∈ CV, v.val ∈ K.committee s ∧
      (v.val ∈ H → ∃ j e, VoteAt tr v.val j e ∧ e.msg = v) := by
    rcases hfl with ⟨ℓ, C, -, -, -, rfl⟩ | ⟨ℓ, A, hpt, -, -, rfl⟩
    · exact fun v hv => ⟨hP.1 x hx i₀ s v hv.1, fun h =>
        let ⟨j, _, e, he⟩ := hrun.honest.pool_vote x hx i₀ s v hv.1 h; ⟨j, e, he⟩⟩
    · exact fun v hv => ⟨hP.2 x hx i₀ ℓ A hpt s v hv.1, fun h =>
        let ⟨_, j, _, e, he⟩ := optimisticPoint_pool_vote hrun hx hpt hv.1 h; ⟨j, e, he⟩⟩
  obtain ⟨_, ⟨v, hv, rfl⟩, hu⟩ :=
    Set.exists_mem_notMem_of_ncard_lt_ncard (Nat.lt_of_mul_lt_mul_left (hf.trans_le hhalf))
  obtain ⟨hvK, hvote⟩ := hpool v hv
  have hvH : v.val ∈ H := by_contra fun h => hu ⟨hvK, h⟩
  obtain ⟨j, e, hve, rfl⟩ := hvote hvH
  obtain ⟨hs, R, hR, hRr, -, hBR⟩ := hcounted _ hv
  exact ⟨_, hvH, j, e, hve, hs, R, hR, hRr, hBR⟩

end Consensus.Goldilocks.AC

end

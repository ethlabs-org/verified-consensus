module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Defs
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.CommitteeRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.PivotBase

public section

/-! # Goldilocks under `Sleepy`: an honest row signed after an optimistic check

The three steps of "no optimistic check of slot `s + 1` before a row held at a slot-`(s+1)` vote"
(R4). Each reads one run with one honest set, so a fault model applies each at the cut it needs:

* `held_row_sign_time`: an honest signing from a time of slot `s + 1` on and by `t_{s+1} + Δ` is
  at `t_{s+1}` or at `t_{s+1} + Δ`, the public times there;
* `held_row_late_absurd`: an honest slot-`(s+1)` voter accepted, before its vote, no block with a
  row signed at `t_{s+1} + Δ` before the acceptance;
* `held_row_early_count`: an honest optimistic check of slot `s + 1` before an honest signing at
  `t_{s+1}` leaves `n = 1` and an honest slot-`(s+1)` vote no later than the check. -/

namespace Consensus.Goldilocks.Compose

open AC (ACParams Vote Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}

/-- An honest signing is a cut of a tick of its node, at the tick's time. -/
private theorem sign_in_tick {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    {y : Fin sp.n} (hy : y ∈ H) {k : Nat} {C : AC.Blk sp.n (List (FG.Att sp.n))} {a : FG.Att sp.n}
    (hc : tr.CallAt y k (.fg (.attest C (some a)))) :
    ∃ g x fgDue, tr.GroupAt proposer dg y g (tr.time k) (.tick x fgDue) ∧
      k < g + (Node.exec proposer dg y (tr.state y g) (tr.time k) (.tick x fgDue)).2.length := by
  obtain ⟨g, e, q, hg, rfl, hq⟩ := call_in_group hrun.toLocalRun hy hc
  obtain ⟨x, rfl⟩ := @signed_only_in_ticks sp.toParams (goldilocksNode sp) proposer dg y
    (tr.state y g) _ e C a (List.mem_of_getElem? hq)
  exact ⟨g, x, true, hg, Nat.add_lt_add_left (List.getElem?_eq_some_iff.1 hq).1 g⟩

/-- A time of slot `s + 1` is at least `t_{s+1} = t_s + 4Δ`. -/
private theorem slot_start_le {t : Time} (ht : 0 ≤ t) {s : Nat} (hsl : sp.slot t = s + 1) :
    sp.ts s + 4 * sp.Δ ≤ t := by
  have h := (AC.ts_le_iff_le_slot sp ht ((s + 1 : Nat) : Int)).2 (le_of_eq (by rw [hsl]))
  have h' : sp.ts ((s + 1 : Nat) : Int) ≤ t := h
  simp only [ACParams.ts] at h' ⊢
  push_cast at h'
  linarith only [h']

/-- A time by `t_{s+1} + Δ` is by `t_s + 5Δ`. -/
private theorem le_ts_add_five {t : Time} {s : Nat}
    (h : t ≤ sp.ts ((s + 1 : Nat) : Int) + sp.Δ) : t ≤ sp.ts s + 5 * sp.Δ := by
  simp only [ACParams.ts] at h ⊢
  push_cast at h
  linarith only [h]

/-- **The time of an honest signing in slot `s + 1` by `t_{s+1} + Δ`.** An honest signing at cut
`k`, from a time `t` of slot `s + 1` on and by `t_{s+1} + Δ`, is at `t_{s+1}` (then `t` is
`t_{s+1}` too) or at `t_{s+1} + Δ`: it is a cut of a tick, at a public time. -/
theorem held_row_sign_time {ini} (hrun : GoldilocksRun proposer dg H tr ini) {a : FG.Att sp.n}
    (hav : a.val ∈ H) {k : Nat} (hsg : tr.SignAt a.val k a) {s : Nat} {t : Time} (ht : 0 ≤ t)
    (hsl : sp.slot t = s + 1) (htk : t ≤ tr.time k)
    (hk : tr.time k ≤ sp.ts ((s + 1 : Nat) : Int) + sp.Δ) :
    (tr.time k = sp.ts s + 4 * sp.Δ ∧ t = tr.time k) ∨ tr.time k = sp.ts s + 5 * sp.Δ := by
  have hΔ : (0 : Int) < sp.Δ := sp.toParams.hΔ
  obtain ⟨src, hsgc⟩ := hsg
  obtain ⟨g, x, fgDue, hg, -⟩ := sign_in_tick hrun hav hsgc
  obtain ⟨q, hq⟩ := hrun.tick_public a.val hav g (tr.time k) ⟨x, fgDue, hg⟩
  have hq' : tr.time k = sp.Δ * q := hq
  have ht4 := slot_start_le ht hsl
  have h4 := ht4.trans htk
  have h5 := le_ts_add_five hk
  simp only [ACParams.ts] at ht4 h4 h5 ⊢
  have hq1 : 4 * (s : Int) + 4 ≤ q := le_of_mul_le_mul_left (by linarith only [h4, hq']) hΔ
  have hq2 : q ≤ 4 * (s : Int) + 5 := le_of_mul_le_mul_left (by linarith only [h5, hq']) hΔ
  rcases (show q = 4 * (s : Int) + 4 ∨ q = 4 * (s : Int) + 5 by omega) with h | h
  · have h4' : tr.time k = 4 * sp.Δ * s + 4 * sp.Δ := by rw [hq', h]; ring
    exact Or.inl ⟨h4', le_antisymm htk (h4'.trans_le ht4)⟩
  · right; rw [hq', h]; ring

/-- **No held row signed at `t_{s+1} + Δ`.** An honest slot-`(s+1)` voter accepted, before its
vote, no block with a row signed at `t_{s+1} + Δ` before the acceptance: the voter's own tick at
`t_{s+1} + Δ` precedes the acceptance and casts a slot-`(s+1)` vote, a second one. -/
theorem held_row_late_absurd {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {s : Nat} {y : Fin sp.n} (hy : y ∈ H) {i : Nat}
    {ℓ : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1)
    {X : AC.Blk sp.n (List (FG.Att sp.n))} {m : Nat} (hm : tr.AcceptAt y m X) (hmi : m < i)
    {k : Nat} (hkm : k < m) (hT : tr.time k = sp.ts s + 5 * sp.Δ) : False := by
  have hr := (goldilocks_ac_projection_from hrun hnc).localRun
  have hl := hrun.toLocalRun
  obtain ⟨hrs, -⟩ := honest_vote_restarts hrun hnc hy hc hs
  have hti' : tr.time i ≤ sp.ts s + 5 * sp.Δ :=
    le_ts_add_five (by rw [← hs]; exact (cast_head_fcRoot hr hrun.vstart hy hc).2)
  have hsi : sp.slot (tr.time i) = s + 1 := ((AC.castAt_spec hr hy hc).2.1.symm.trans hs)
  have hkm' := hrun.time_mono hkm.le
  have hmi' := hrun.time_mono hmi.le
  have htm : tr.time m = sp.ts s + 5 * sp.Δ := le_antisymm (hmi'.trans hti') (hT ▸ hkm')
  have hti5 : tr.time i = tr.time m := le_antisymm (hti'.trans htm.ge) hmi'
  have hslm : sp.slot (tr.time m) = s + 1 := hti5 ▸ hsi
  rcases blockCall_cases hl hy hm with hgm | ⟨-, -, -, -, -, hp, -⟩
  swap
  · obtain ⟨-, hpt', -⟩ := hp
    have h1 : sp.toParams.slotOf (tr.time m) = s + 1 := hslm
    rw [h1, sp.slotTime_eq, htm] at hpt'
    simp only [ACParams.ts] at hpt'
    push_cast at hpt'
    linarith only [hpt', sp.toParams.hΔ]
  obtain ⟨jt, xt, fgDue, hgt⟩ := hl.tick_of_awake y hy (tr.time m) (hl.time_nonneg m)
    ⟨4 * (s : Int) + 5, by rw [htm]; simp only [ACParams.ts]; ring⟩
    (hl.awake_of_call y hy m ⟨_, hm⟩)
  have hjm : jt < m := by
    rcases lt_trichotomy jt m with h | rfl | h
    · exact h
    · have := group_phase hgm hgt
      simp [Node.Event.phase] at this
    · have := hl.phase_order y hy y hy m jt _ _ _ hgm hgt h (.inl rfl)
      simp [Node.Event.phase] at this
  -- joined at the tick: its restarts are at or before `t_s`
  have hjr : tr.JoinedAt y (tr.time m) := by
    intro k' hk' hk'T
    refine ⟨by change 0 < sp.slot (tr.time m); omega, ?_⟩
    change tr.time k' ≤ sp.toParams.slotTime (sp.slot (tr.time m) - 1)
    rw [hslm, Nat.add_sub_cancel, sp.slotTime_eq]
    rcases le_or_gt k' i with hki | hki
    · have := hrs k' hki (projAC_restartAt.2 hk')
      simp only [ACParams.ts] at this
      exact this
    · obtain ⟨u, -, hu, -, hbefore⟩ := hl.sleep_of_restart y hy k' hk'
      have := hbefore i hki ⟨_, projAC_callAt.1 hc.1⟩
      linarith only [this, hu, hk'T, hti5]
  have hts : tr.time m = sp.ts ((s + 1 : Nat) : Int) + sp.Δ := by
    rw [htm]; simp only [ACParams.ts]; push_cast; ring
  rw [hts] at hgt hjr
  obtain ⟨k', hk', e₀, hv₀, hsl₀⟩ := vote_by_tick hrun hnc hy ⟨xt, fgDue, hgt⟩ (by
    rw [← projAC_state hl hy, (AC.trace_mayVote hr hy jt).trans (AC.trace_mayVote hr hy i).symm,
      ← hs]
    exact AC.mayVote_of_castAt hr hy hc) hjr
  have := (AC.one_vote_per_slot sp _ H _ tr.projAC hr y hy k' i e₀ e hv₀ ⟨ℓ, hc⟩
    (hsl₀.trans hs.symm)).1
  omega

/-- **An optimistic check before an honest signing at `t_{s+1}`.** An honest optimistic check of
slot `s + 1` at a cut before an honest signing at `t_{s+1}` leaves a one-member slot-`(s+1)`
committee, whose member is honest with a slot-`(s+1)` vote at a cut no later than the check: the
check is at `t_{s+1}` too, its honest seats are the slot's proposer, its voters are members (P),
and three quarters of the committee size are at most `f + 1` with
`2|K(s+1) ∩ Hᶜ| < committeeSize`. -/
theorem held_row_early_count
    {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr)
    (K : AC.CommitteeDict sp.n)
    (hP : AC.CommitteeP K tr.projAC H) (hsize : ∀ σ, (K.committee σ).ncard = sp.committeeSize)
    {s : Nat} (hfK : 2 * (K.committee (s + 1) ∩ Hᶜ).ncard < sp.committeeSize)
    {a : FG.Att sp.n} (hav : a.val ∈ H) {k : Nat} (hsg : tr.SignAt a.val k a)
    (hT0 : tr.time k = sp.ts s + 4 * sp.Δ)
    {z : Fin sp.n} (hz : z ∈ H) {c : Nat} (hck : c < k) {C : AC.Blk sp.n (List (FG.Att sp.n))}
    {CV : Set (Vote sp.n)} (hO : AC.OptimisticLockAt tr.projAC z c (s + 1) C CV) :
    ∃ u ∈ H, (∀ y ∈ K.committee (s + 1), y = u) ∧
      ∃ j' ≤ c, ∃ e', AC.VoteAt tr.projAC u j' e' ∧ e'.msg.slot = s + 1 := by
  have hr' := goldilocks_ac_projection_from hrun hnc
  have hr := hr'.localRun
  obtain ⟨ℓO, AO, hpt, hslc, hsel, -⟩ := hO
  obtain ⟨src, hsgc⟩ := hsg
  have htc : tr.time c = tr.time k := le_antisymm (hrun.time_mono hck.le)
    (hT0 ▸ slot_start_le (hr.time_nonneg c) hslc)
  obtain ⟨gx, xt, fgDue, hgx, hkx⟩ := sign_in_tick hrun hav hsgc
  have h34 := AC.optimisticSelect_pass hsel
  rw [hslc] at h34
  have hT : tr.time k = sp.ts ((s + 1 : Nat) : Int) := by
    rw [hT0]; simp only [ACParams.ts]; push_cast; ring
  have hprop : ∀ u ∈ AC.optimisticVoters sp AO ℓO.frame (s + 1) C, u ∈ H →
      u = proposer (sp.toParams.slotOf (tr.time k)) ∧
        ∃ j' ≤ c, ∃ e', AC.VoteAt tr.projAC u j' e' ∧ e'.msg.slot = s + 1 := by
    rintro u ⟨v, hv, rfl, -⟩ huH
    obtain ⟨hvs, j', hj', e', ⟨ℓ', hcv⟩, rfl⟩ := AC.optimisticPoint_pool_vote hr' hz hpt hv huH
    refine ⟨?_, j', hj', e', ⟨ℓ', hcv⟩, hvs⟩
    -- the vote is cast at `t_{s+1}`, before the signer's tick or in it
    have htj : tr.time j' = tr.time k := le_antisymm (htc ▸ hrun.time_mono hj')
      (hT0 ▸ slot_start_le (hr.time_nonneg j') ((AC.castAt_spec hr huH hcv).2.1.symm.trans hvs))
    rw [hT] at hgx htj hkx ⊢
    exact (vote_at_slot_start hrun hnc hav hgx huH hcv htj (by omega)).1.2.2.symm
  -- counting: the voters are members (P), so `3·committeeSize ≤ 4(f + 1)` with
  -- `2f < committeeSize` leaves a one-member committee
  have hOK : AC.optimisticVoters sp AO ℓO.frame (s + 1) C ⊆ K.committee (s + 1) := by
    rintro u ⟨v, hv, rfl, -⟩
    exact hP.2 z hz c ℓO AO hpt (s + 1) v hv
  have hsub : AC.optimisticVoters sp AO ℓO.frame (s + 1) C ⊆
      (K.committee (s + 1) ∩ Hᶜ) ∪ {proposer (sp.toParams.slotOf (tr.time k))} := fun u hu => by
    by_cases huH : u ∈ H
    · exact Or.inr (hprop u hu huH).1
    · exact Or.inl ⟨hOK hu, huH⟩
  have hcard := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
    ((Set.ncard_union_le _ _).trans (by rw [Set.ncard_singleton]))
  have hn1 : sp.committeeSize = 1 := by omega
  obtain ⟨u, hu⟩ := Set.nonempty_of_ncard_ne_zero
    (show (AC.optimisticVoters sp AO ℓO.frame (s + 1) C).ncard ≠ 0 by omega)
  have huH : u ∈ H := by
    by_contra h
    have := (Set.ncard_pos (Set.toFinite (K.committee (s + 1) ∩ Hᶜ))).2 ⟨u, hOK hu, h⟩
    omega
  obtain ⟨a₀, ha₀⟩ := Set.ncard_eq_one.1 ((hsize (s + 1)).trans hn1)
  have huK := hOK hu
  rw [ha₀, Set.mem_singleton_iff] at huK
  obtain ⟨-, j', hj', e', hv', hs'⟩ := hprop u hu huH
  refine ⟨u, huH, fun y hy => ?_, j', hj', e', hv', hs'⟩
  rw [ha₀, Set.mem_singleton_iff] at hy
  exact hy.trans huK.symm

end Consensus.Goldilocks.Compose

end

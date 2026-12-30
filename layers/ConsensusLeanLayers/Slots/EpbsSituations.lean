module
public import ConsensusLeanLayers.Slots.EpbsGoodObligations
public import ConsensusLeanLayers.Slots.EpbsQuorum
public import ConsensusLeanLayers.Slots.Map
import ConsensusLeanLayers.Slots.EpbsGood
import ConsensusLeanLayers.Slots.EpbsHealthySlots
import ConsensusLeanLayers.Slots.EpbsKeepLocks
import ConsensusLeanLayers.Slots.EpbsMessages
import ConsensusLeanLayers.Slots.EpbsReady
import ConsensusLeanLayers.Slots.EpbsRuns
import ConsensusLeanLayers.Slots.MapProof
import ConsensusLean.Lemmas.Problem.SleepyIn
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ConsensusLeanLayers.Slots.EpbsCatchUp

public section

/-! # Today's certified situations give good slots in ePBS

`sleepy_good`, `outage_good` and `healthy_good` for any quorum rule, and `engineSleepyGood`,
`engineOutageGood` and `engineHealthyGood` for a fixed set. The network part is that of
`EpbsGood`, and the conditions on committees are used as in `Slots/MapProof`. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Chain Epbs Framed TodayEpbs

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {r : (epbsSystem ep V).Run}

/-! ## Few others -/

/-- Every slot has a committee. -/
private theorem someone (hc : Faithful r) (c W η : Time) (s : Nat) : 0 < ((epbsToday r c W η).committee s).card := by
  have h := committee_card hc.exec c W η s
  change (↑((epbsToday r c W η).committee s) : Set V).ncard = min (Fintype.card V) ep.headSeats at h
  rw [Set.ncard_coe_finset] at h
  rw [h]
  exact seats_pos (r := r)

omit [Nonempty V] in
/-- The committee that is watched stays the same until its votes are read. -/
private theorem same_committee (c W η : Time) (s : Nat) : ∀ t, (epbsToday r c W η).time s 0 ≤ t → t ≤ (epbsToday r c W η).time s 2 → (epbsToday r c W η).watched t = (epbsToday r c W η).committee s :=
  fun _ h1 h2 => watched_same c W η h1 (lt_of_le_of_lt h2 (time_lt (T := 4 * s + 2) (by omega)))

/-- **When a vote came that a node has**: within the slot, or before it is counted. If its sender was honest then, it was awake when it sent this vote. -/
private theorem came (hc : Faithful r) (c W η : Time) {v : V} {i s : Nat} {y : HeadVote (Fintype.card V)} {t : Time} (hy : (y, t) ∈ ((Reads.atCut r v i).node.ac : State (Fintype.card V)).heads) (ht : t < time r (4 * s + 6)) (hs : y.slot = s) :
    ∃ τ, time r (4 * s) ≤ τ ∧ τ ≤ r.2.horizon ∧ τ ≤ time r (4 * s + 6) ∧ (r.2.point.HonestAt (r.2.key y.signer) τ →
      ∃ u, time r (4 * s) ≤ u ∧ u ≤ time r (4 * s + 1) ∧ u ≤ τ ∧ (epbsToday r c W η).Votes s (r.2.key y.signer) u ∧ r.1.awake (r.2.key y.signer) u = true) := by
  have hv := hc.exec
  obtain ⟨k, hk, hkt, hy⟩ := (arrived hv v i).1 _ hy
  obtain ⟨h0, hh⟩ := Family.cutTime_succ_mem hv hk
  have F := fine_atCut hv v (k + 1) h0 fun l hl _ => evtTime_mono hv (Nat.le_of_lt_succ hl) hk
  have hslot : s ≤ (params r).slot (evtTime r k) := by rw [hkt, ← hs]; exact (F.heads _ hy).2
  refine ⟨evtTime r k, start_of_slot h0 hslot, hh, (hkt.trans_lt ht).le, fun hon => ?_⟩
  have hkey : y.signer = r.2.ownKey (r.2.key y.signer) := (r.2.key.symm_apply_apply y.signer).symm
  obtain ⟨l, hl, hcast⟩ := held_cast hv (i := k + 1) hk (.inl ⟨y, t, rfl, hy⟩) (congrArg some hkey) hon
  obtain ⟨-, m2, -, m4, m5⟩ := (event_casts hv _ l).own _ hcast
  obtain ⟨hll, hsend, -⟩ := cast_event hv hcast
  have hsl : (paramsOf r (r.2.key y.signer)).slot (evtTime r l) = s := m2.symm.trans hs
  have hstart : time r (4 * s) ≤ evtTime r l := start_of_slot (Family.cutTime_succ_mem hv hll).1 hsl.ge
  refine ⟨evtTime r l, hstart, ?_, evtTime_mono hv (Nat.le_of_lt_succ hl) hk, cast_votes_for hc c W η hcast hs, joined_awake hv hsend m5 _ (le_trans (time_mono ?_) hstart) le_rfl⟩
  · rw [hs] at m4
    refine m4.trans (le_of_eq ?_)
    change 4 * r.1.ΔAC * (s : Int) + r.1.ΔAC = _
    unfold time; push_cast; ring
  · rw [hsl]; omega

section Few
variable [Ordered r] {c W η : Time}

/-- Of an other in `heardRun` somebody has a vote. -/
private theorem heard_vote (hc : Faithful r) {s : Nat} {x : V} (hx : x ∈ (heardRun r c W η).others s) : x ∈ (epbsToday r c W η).committee s ∧ x ∈ (epbsToday r c W η).others s ∧
    ∃ τ, time r (4 * s) ≤ τ ∧ τ ≤ r.2.horizon ∧ τ ≤ time r (4 * s + 6) ∧ (r.2.point.HonestAt x τ →
      ∃ u, time r (4 * s) ≤ u ∧ u ≤ time r (4 * s + 1) ∧ u ≤ τ ∧ (epbsToday r c W η).Votes s x u ∧ r.1.awake x u = true) := by
  obtain ⟨hx, X, h⟩ := hx
  refine ⟨in_committee c W η s (.inr hx), hx, ?_⟩
  obtain ⟨v, i, y, t, hy, ht, hs, rfl⟩ : ∃ v i y t, (y, t) ∈ ((Reads.atCut r v i).node.ac : State (Fintype.card V)).heads ∧ t < time r (4 * s + 6) ∧ y.slot = s ∧ r.2.key y.signer = x := by
    rcases h with ⟨v, d, y, t, hy, ht, hs, e⟩ | ⟨v, w, hw, h⟩ | ⟨v, i, -, y, t, hy, ht, hs, e⟩
    · obtain ⟨k, -, -, hy⟩ := (arrived_at hc.exec v _).1 _ hy
      exact ⟨v, k + 1, y, t, hy, ht, hs, (Prod.mk.inj e).1.symm⟩
    · obtain ⟨d, k, m, z, -, -, -, hin, -, -, rfl⟩ := quick_facts hw
      obtain ⟨y, t, hy, ht, hs, e⟩ := h
      exact ⟨v, k + 1, y, t, (check_in hc.exec hin).2.2.1 hy, ht, hs, (Prod.mk.inj e).1.symm⟩
    · exact ⟨v, i, y, t, hy, ht, hs, (Prod.mk.inj e).1.symm⟩
  exact came hc c W η hy ht hs

/-- **The others are few in every slot**, under today's condition on committees. -/
private theorem few_from (hc : Faithful r) (hW : 4 * r.1.ΔAC ≤ W) (hη : η ≤ 0 ∨ 2 * r.1.ΔAC ≤ η) {a : Time} (hcomm : (epbsToday r c W η).Counts (1 / 2) a) {s : Nat} (hs : a ≤ time r (4 * s)) :
    2 * ((heardRun r c W η).others s).ncard < (committee r c W η s).ncard := by
  change _ < (↑((epbsToday r c W η).committee s) : Set V).ncard
  rw [Set.ncard_coe_finset]
  refine World.few_of_cast (w := epbsToday r c W η) hW hη hcomm hs (same_committee c W η s) (someone hc c W η s) fun x hx => ?_
  obtain ⟨h1, h2, τ, h3, h4, h5, h6⟩ := heard_vote hc hx
  refine ⟨h1, h2, τ, h3, h4, h5.trans (le_of_eq ?_), h6⟩
  change _ = time r (4 * s + 2) + 4 * r.1.ΔAC
  exact time_add (4 * s + 2) 4

private theorem few_heard (hc : Faithful r) (hW : 4 * r.1.ΔAC ≤ W) (hη : η ≤ 0 ∨ 2 * r.1.ΔAC ≤ η) (hcomm : (epbsToday r c W η).Counts (1 / 2) 0) :
    Today.FewOthers (committee r c W η) (heardRun r c W η) := fun _ _ => few_from hc hW hη hcomm (time_nonneg _)

/-- A slot is fine if the network keeps its deadlines and the voters outnumber the others. -/
private theorem fine_slot {g cutoff : Time} {s : Nat} (hcut : ∀ d ≤ 6, time r (4 * s + d) ≤ r.2.horizon → time r (4 * s + d) - 1 ≤ cutoff) (hc : Faithful r) (ho : (honest r).Nonempty) (hW : 4 * r.1.ΔAC ≤ W) (hη : η ≤ 0 ∨ 2 * r.1.ΔAC ≤ η)
    (P : Prompt r g cutoff) (hg : g ≤ time r (4 * s + 1)) (hh : time r (4 * s + 2) ≤ r.2.horizon) (hm : ((epbsToday r c W η).others s).card < ((epbsToday r c W η).voters s).card) : SlotFine r c W η s :=
  ⟨good_of_prompt hcut hc ho hW hη P hg hh hm, passed_of_prompt hcut hc P (hg.trans (time_mono (by omega)))⟩
end Few

omit [Nonempty V] in
/-- More than a third are honest, if fewer than half are faulty at the end. -/
private theorem more_honest (h : 2 * (r.2.faultyAt r.2.horizon).card < Fintype.card V) : 3 * (honest r)ᶜ.ncard < 2 * Nat.card V := by
  have e : (honest r)ᶜ = ↑(r.2.faultyAt r.2.horizon) := Set.ext fun v => not_not
  rw [e, Set.ncard_coe_finset, Nat.card_eq_fintype_card]
  omega

omit [Nonempty V] in
private theorem ahead : 4 * r.1.ΔAC ≤ lookAhead r := by
  have := r.1.ΔAC_pos
  have e : lookAhead r = 5 * r.1.ΔAC := rfl
  linarith

private theorem reached {T h : Time} (hT : T ≤ h) : T - 1 ≤ h := by linarith

/-! ## The situations -/

/-- **A sleepy run has only good slots**, whatever its quorum rule. -/
theorem sleepy_good (hc : Faithful r) (h : Sleepy (epbsAdvert ep) r.2) :
    3 * (honest r)ᶜ.ncard < 2 * Nat.card V ∧ ∃ _ : Ordered r, Today.FewOthers (committee r (catchUp r) (lookAhead r) 0) (heardRun r (catchUp r) (lookAhead r) 0) ∧
      ∀ s, time r (4 * s + 2) ≤ r.2.horizon → SlotFine r (catchUp r) (lookAhead r) 0 s := by
  obtain ⟨hs, hp, hK⟩ := h
  replace hp := EnvPoint.sleepyIn_univ_iff.1 hp
  have hΔ := r.1.ΔAC_pos
  have hn : 3 * (honest r)ᶜ.ncard < 2 * Nat.card V := by
    refine more_honest (World.few_faulty (p := r.2.point) (c := delays r.2 (epbsAdvert ep).params.catchUp) (W := delays r.2 (epbsAdvert ep).params.ahead)
      (mul_nonneg (Int.natCast_nonneg _) hΔ.le) Finset.subset_union_left Finset.subset_union_right (lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (hp r.2.horizon hc.valid.horizon_nonneg le_rfl)))
    exact_mod_cast Finset.card_union_le _ _
  have o := ordered hc
  have ho := honest_nonempty hn
  have hK : r.2.point.SleepyIn (epbsToday r (catchUp r) (lookAhead r) 0).watched (1 / 2) 0 (catchUp r) (lookAhead r) 0 r.2.horizon := hK
  refine ⟨hn, o, few_heard hc ahead (.inl le_rfl) (World.counts_late hK), fun s hh => fine_slot (fun _ _ => reached) hc ho ahead (.inl le_rfl) (prompt_of_psync hs) (time_nonneg _) hh ?_⟩
  exact World.sleepy_majority (w := epbsToday r (catchUp r) (lookAhead r) 0) (θ := 1 / 2) le_rfl le_rfl (fun s h => ready_voter hc 0 (by linarith [catchUp_ge (r := r)]) (by linarith [ahead (r := r)]) h) hK (time_nonneg _) hh (Finset.card_pos.1 (someone hc _ _ _ s))

theorem engineSleepyGood : EngineSleepyGood r := fun hc => sleepy_good hc

/-- **Somebody in a healthy run is honest to the end**, as the ready members of the last committee outnumber the faulty. -/
theorem service_honest (hc : Faithful r) {g till : Time} (h : Service (epbsAdvert ep) r.2 (lookAhead r) g till) (hz : readyFrom (epbsAdvert ep) r.2 g ≤ r.2.horizon) : (honest r).Nonempty := by
  classical
  have hΔ := r.1.ΔAC_pos
  have h0 : 0 ≤ r.2.horizon := hc.valid.horizon_nonneg
  -- the end lies in a slot, whose committee is not empty
  obtain ⟨s, h2, h3⟩ : ∃ s, time r (4 * s) ≤ r.2.horizon ∧ r.2.horizon < time r (4 * (s + 1)) := by
    refine ⟨(r.2.horizon / (4 * r.1.ΔAC)).toNat, ?_, ?_⟩
    all_goals
      have h4 : (((r.2.horizon / (4 * r.1.ΔAC)).toNat : Nat) : Int) = r.2.horizon / (4 * r.1.ΔAC) := Int.toNat_of_nonneg (Int.ediv_nonneg h0 (by linarith))
      have h5 := Int.emod_add_mul_ediv r.2.horizon (4 * r.1.ΔAC)
      have h6 := Int.emod_nonneg r.2.horizon (by linarith : 4 * r.1.ΔAC ≠ 0)
      have h7 := Int.emod_lt_of_pos r.2.horizon (by linarith : 0 < 4 * r.1.ΔAC)
      unfold time
      push_cast
      rw [h4]
      linarith
  have e : Consensus.committee r.2 r.2.horizon = (epbsToday r (catchUp r) (lookAhead r) 0).committee s := watched_same (r := r) (catchUp r) (lookAhead r) 0 h2 h3
  have h1 := EnvPoint.sleepyIn_iff_committee.1 h.half r.2.horizon hz le_rfl (e ▸ Finset.card_pos.1 (someone hc _ _ _ s))
  simp only [le_refl, ↓reduceIte] at h1
  have h5 := lt_of_le_of_lt (by positivity) h1
  obtain ⟨v, hv⟩ := Finset.card_pos.1 (by exact_mod_cast h5)
  refine ⟨v, fun hf => ?_⟩
  have h6 := (Finset.mem_inter.1 hv).1
  unfold EnvPoint.readyAt at h6
  refine ((@Finset.mem_filter _ _ (_) _ _).1 h6).2.1 ?_
  change v ∈ r.2.point.faultyAt (min (r.2.horizon + lookAhead r) r.2.horizon)
  rwa [min_eq_right (by linarith [ahead (r := r)])]

/-- **Somebody in a healthy run is honest to the end.** -/
theorem ServiceRun.honest (hc : Faithful r) {X : ℕ+} {gst till : Time} {s₀ : Nat} (h : ServiceRun r X gst s₀ till) : (honest r).Nonempty :=
  service_honest hc h.service (((h.ready.trans (by_heal h (n := 0) (Nat.zero_le _))).trans h.reached).trans h.service.within)

omit [Nonempty V] in
/-- The look-ahead of the certified numbers covers the way of a vote. -/
theorem look_ahead : 4 * r.1.ΔAC ≤ lookAhead r := by
  have := r.1.ΔAC_pos
  linarith [show lookAhead r = 5 * r.1.ΔAC from rfl]

omit [Nonempty V] in
/-- The committees of a run, as the slots here see them. -/
private theorem half {g till : Time} (h : Service (epbsAdvert ep) r.2 (lookAhead r) g till) : r.2.point.SleepyIn (epbsToday r (catchUp r) (lookAhead r) 0).watched (1 / 2) 0 (catchUp r) (lookAhead r) (readyFrom (epbsAdvert ep) r.2 g) r.2.horizon := h.half

/-- **The voters outnumber the others**, also when later nodes sleep. -/
theorem service_majority (hc : Faithful r) {g till : Time} (h : Service (epbsAdvert ep) r.2 (lookAhead r) g till) {s : Nat} (hr : readyFrom (epbsAdvert ep) r.2 g ≤ time r (4 * s)) (hh : time r (4 * s + 2) ≤ r.2.horizon) :
    ((epbsToday r (catchUp r) (lookAhead r) 0).others s).card < ((epbsToday r (catchUp r) (lookAhead r) 0).voters s).card := by
  have hΔ := r.1.ΔAC_pos
  exact World.sleepy_majority (w := epbsToday r (catchUp r) (lookAhead r) 0) (θ := 1 / 2) le_rfl le_rfl (fun s h => ready_voter hc 0 (by linarith [catchUp_ge (r := r)]) (by linarith [ahead (r := r)]) h) (half h) (hr.trans (time_mono (by omega))) hh (Finset.card_pos.1 (someone hc _ _ _ s))

/-- **Good slots, and few others**, also when later nodes sleep. -/
theorem service_good [Ordered r] (hc : Faithful r) (ho : (honest r).Nonempty) {g till : Time} (h : Service (epbsAdvert ep) r.2 (lookAhead r) g till) :
    (∀ s, readyFrom (epbsAdvert ep) r.2 g ≤ time r (4 * s) → 2 * ((heardRun r (catchUp r) (lookAhead r) 0).others s).ncard < (committee r (catchUp r) (lookAhead r) 0 s).ncard) ∧
      ∀ s, readyFrom (epbsAdvert ep) r.2 g ≤ time r (4 * s) → time r (4 * s + 2) ≤ r.2.horizon → SlotFine r (catchUp r) (lookAhead r) 0 s := by
  have hΔ := r.1.ΔAC_pos
  refine ⟨fun s hr => few_from hc ahead (.inl le_rfl) (World.counts_late (half h)) hr, fun s hr hh => ?_⟩
  have hr' : max g 0 + catchUp r + 1 ≤ time r (4 * s) := hr
  have c12 := catchUp_ge (r := r)
  refine fine_slot (fun _ _ => reached) hc ho ahead (.inl le_rfl) (prompt_of_psync h.sync) ?_ hh (service_majority hc h hr hh)
  refine le_trans ?_ (time_mono (Nat.le_succ (4 * s)))
  linarith [le_max_left g 0]

/-- **A healthy run has good slots**, from the first one that starts a catch-up after GST, whatever its quorum rule. The others are few already from GST on. -/
theorem healthy_good [Ordered r] (hc : Faithful r) (ho : (honest r).Nonempty) {g : Time} (h : Consensus.Dynamic.HealthyService (epbsAdvert ep) r.2 g) :
    (∀ s, max g 0 ≤ time r (4 * s) → 2 * ((heardRun r (catchUp r) (lookAhead r) 0).others s).ncard < (committee r (catchUp r) (lookAhead r) 0 s).ncard) ∧
      ∀ s, readyFrom (epbsAdvert ep) r.2 g ≤ time r (4 * s) → time r (4 * s + 2) ≤ r.2.horizon → SlotFine r (catchUp r) (lookAhead r) 0 s := by
  have hK : r.2.point.CommitteeHealthyOn (epbsToday r (catchUp r) (lookAhead r) 0).watched (1 / 2) (max g 0) r.2.horizon := h.2.2.2
  refine ⟨fun s hg => ?_, (service_good hc ho (whole h)).2⟩
  change _ < (↑((epbsToday r (catchUp r) (lookAhead r) 0).committee s) : Set V).ncard
  rw [Set.ncard_coe_finset]
  refine World.few_of_healthy (w := epbsToday r (catchUp r) (lookAhead r) 0) le_rfl hK hg (same_committee _ _ _ s) (someone hc _ _ _ s) (fun x hx => (heard_vote hc hx).2.1) ?_
  rintro ⟨x, hx⟩
  obtain ⟨-, -, τ, h1, h2, -⟩ := heard_vote hc hx
  exact h1.trans h2

theorem engineHealthyGood : EngineHealthyGood r := by
  rintro g hc h
  have hn3 : 3 * (honest r)ᶜ.ncard < Nat.card V := by
    have e : (honest r)ᶜ = ↑(r.2.faultyAt r.2.horizon) := Set.ext fun v => not_not
    rw [e, Set.ncard_coe_finset, Nat.card_eq_fintype_card]
    have h : ((r.2.faultyAt r.2.horizon).card : ℚ) < 1 / 3 * (Fintype.card V : ℚ) := h.2.1.1
    have : (3 : ℚ) * (r.2.faultyAt r.2.horizon).card < Fintype.card V := by linarith
    exact_mod_cast this
  have o := ordered hc.toFaithful
  exact ⟨hn3, o, healthy_good hc (honest_nonempty (by omega)) (healthy_service h)⟩

omit [Nonempty V] in
/-- **The slots of an outage.** Slot `m` is the last whose votes arrive before `b₀`, and slot `e` the first whose votes are cast after `b₁`. -/
private theorem outage_slots {k : Nat} (hk : 2 ≤ k) {b₀ b₁ : Time} (h0 : time r 2 ≤ b₀) (h01 : b₀ ≤ b₁) (hb : b₁ ≤ b₀ + ((4 * k - 5 : Nat) : Time) * r.1.ΔAC) :
    ∃ m e, time r (4 * m + 2) ≤ b₀ ∧ b₀ < time r (4 * m + 6) ∧ b₁ ≤ time r (4 * e + 1) ∧ time r (4 * e + 1) < b₁ + 4 * r.1.ΔAC ∧ m < e ∧ e ≤ m + k := by
  classical
  have hΔ := r.1.ΔAC_pos
  have big : ∃ m, b₀ < time r (4 * m + 6) := by
    refine ⟨b₀.toNat, ?_⟩
    have h1 : ((4 * b₀.toNat + 6 : Nat) : Int) * 1 ≤ ((4 * b₀.toNat + 6 : Nat) : Int) * r.1.ΔAC := mul_le_mul_of_nonneg_left hΔ (Int.natCast_nonneg _)
    have h2 := Int.self_le_toNat b₀
    unfold time
    refine lt_of_lt_of_le ?_ h1
    push_cast
    linarith
  obtain ⟨m, hm, hmin⟩ : ∃ m, b₀ < time r (4 * m + 6) ∧ time r (4 * m + 2) ≤ b₀ := by
    refine ⟨Nat.find big, Nat.find_spec big, ?_⟩
    rcases Nat.eq_zero_or_pos (Nat.find big) with e | hpos
    · rw [e]; exact h0
    · have h := not_lt.1 (Nat.find_min big (Nat.sub_lt hpos one_pos))
      rwa [show 4 * (Nat.find big - 1) + 6 = 4 * Nat.find big + 2 by omega] at h
  have hq : b₁ ≤ time r (4 * (m + k) + 1) := by
    have h1 : time r (4 * (m + k) + 1) = time r (4 * m + 6) + ((4 * k - 5 : Nat) : Time) * r.1.ΔAC := by
      rw [← time_add]
      exact congrArg _ (by omega)
    rw [h1]
    linarith
  have ex : ∃ e, b₁ ≤ time r (4 * e + 1) := ⟨_, hq⟩
  have hme : m < Nat.find ex := by
    by_contra h
    have h1 := (Nat.find_spec ex).trans_lt (time_lt (r := r) (T' := 4 * m + 2) (by omega))
    linarith
  refine ⟨m, Nat.find ex, hmin, hm, Nat.find_spec ex, ?_, hme, Nat.find_min' ex hq⟩
  have h := not_le.1 (Nat.find_min ex (Nat.sub_lt (Nat.zero_lt_of_lt hme) one_pos))
  have h1 := time_add (r := r) (4 * (Nat.find ex - 1) + 1) 4
  rw [show 4 * (Nat.find ex - 1) + 1 + 4 = 4 * Nat.find ex + 1 by omega] at h1
  rw [h1]
  push_cast
  linarith

omit [Nonempty V] in
/-- **What today's outage condition gives.** A user who read something before the outage did so at least `4 k + 2` delays before it. Seen from 2 delays into a slot, the committees are counted in time, and the catch-up reaches back over `2 k` slots. This is the only place where the size of the certified wait and look-back matters. -/
theorem outage_world {T b₀ b₁ : Time} (h : Consensus.Outage (epbsAdvert ep) r.2 T b₀ b₁) :
    T + ((4 * ep.k + 2 : Nat) : Time) * r.1.ΔAC ≤ b₀ ∧ 2 * r.1.ΔAC ≤ lookBack r ∧ ((4 * (ep.k + ep.k) - 2 : Nat) : Time) * r.1.ΔAC ≤ longCatchUp r + 1 ∧
      (epbsToday r (longCatchUp r) (outageAhead r) (lookBack r)).Counts (1 / 2) 0 := by
  have hΔ := r.1.ΔAC_pos
  have hk := ep.two_le_k
  have scale : ∀ {a b : Nat}, a ≤ b → (a : Time) * r.1.ΔAC ≤ (b : Time) * r.1.ΔAC := fun h => mul_le_mul_of_nonneg_right (by exact_mod_cast h) hΔ.le
  obtain ⟨⟨-, hT, -, -⟩, -, -, hK⟩ := h
  have hT : T + ((4 * ep.k + 6 : Nat) : Time) * r.1.ΔAC ≤ b₀ := hT
  unfold longCatchUp lookBack outageAhead
  set η := delays r.2 (epbsAdvert ep).params.η with eη
  set c := max (catchUp r) (η - 1) with ec
  have hη : ((8 * ep.k - 3 : Nat) : Time) * r.1.ΔAC ≤ η := scale (b := 8 * ep.k + 6) (by omega)
  have h1 : r.1.ΔAC ≤ η := by
    refine le_trans ?_ hη
    simpa using scale (a := 1) (b := 8 * ep.k - 3) (by omega)
  have hK : ∀ δ, 0 ≤ δ → δ ≤ η → r.2.point.SleepyIn (fun t => (epbsToday r (c + r.1.ΔAC) (4 * r.1.ΔAC) (η + r.1.ΔAC)).watched (max 0 (t - δ))) (1 / 2) η c (5 * r.1.ΔAC) 0 r.2.horizon := hK
  refine ⟨by linarith [scale (a := 4 * ep.k + 2) (b := 4 * ep.k + 6) (by omega)], by linarith, ?_, World.counts_early ?_ ?_⟩
  · rw [show 4 * (ep.k + ep.k) - 2 = 8 * ep.k - 3 + 1 by omega, Nat.cast_add_one, add_one_mul]
    linarith [le_max_right (catchUp r) (η - 1)]
  · change r.1.ΔAC < η + r.1.ΔAC
    linarith
  · change r.2.point.SleepyIn (epbsToday r (c + r.1.ΔAC) (4 * r.1.ΔAC) (η + r.1.ΔAC)).watched (1 / 2) (η + r.1.ΔAC - r.1.ΔAC) (c + r.1.ΔAC - r.1.ΔAC) (4 * r.1.ΔAC + r.1.ΔAC) 0 r.2.horizon
    rw [add_sub_cancel_right, add_sub_cancel_right, show 4 * r.1.ΔAC + r.1.ΔAC = 5 * r.1.ΔAC by ring]
    intro t t1 t2
    have h := hK 0 le_rfl (by linarith) t t1 t2
    dsimp only at h
    rwa [sub_zero, max_eq_right t1] at h

/-- **An outage of the network is an outage of the level**, whatever the quorum rule. -/
theorem outage_good (hc : Faithful r) {T b₀ b₁ : Time} (h : Consensus.Outage (epbsAdvert ep) r.2 T b₀ b₁) :
    3 * (honest r)ᶜ.ncard < 2 * Nat.card V ∧ ∃ _ : Ordered r,
      Today.FewOthers (committee r (longCatchUp r) (outageAhead r) (lookBack r)) (heardRun r (longCatchUp r) (outageAhead r) (lookBack r)) ∧
        ∃ m e, time r (4 * m + 2) ≤ b₀ ∧ b₀ < time r (4 * m + 6) ∧ b₁ ≤ time r (4 * e + 1) ∧ time r (4 * e + 1) < b₁ + 4 * r.1.ΔAC ∧
          (time r (4 * e + 2) ≤ r.2.horizon → (outcome r (longCatchUp r) (outageAhead r) (lookBack r)).Outage ep.k ep.k m e) ∧
          ∀ s, s < m ∨ e ≤ s → time r (4 * s + 2) ≤ r.2.horizon → SlotFine r (longCatchUp r) (outageAhead r) (lookBack r) s := by
  obtain ⟨hT, hb2, hlong, counts⟩ := outage_world h
  obtain ⟨⟨hT0, -, h01, hb⟩, hnet, hp, -⟩ := h
  replace hp := EnvPoint.sleepyIn_univ_iff_eta.1 hp
  have hΔ := r.1.ΔAC_pos
  have hk := ep.two_le_k
  have hb : b₁ ≤ b₀ + ((4 * ep.k - 5 : Nat) : Time) * r.1.ΔAC := hb
  have hbpos : 0 < lookBack r := by linarith
  have ahead4 : 4 * r.1.ΔAC ≤ outageAhead r := le_rfl
  have h6 : 6 * r.1.ΔAC ≤ longCatchUp r := by
    have h := le_max_left (catchUp r) (delays r.2 (epbsAdvert ep).params.η - 1)
    unfold longCatchUp
    linarith [catchUp_ge (r := r)]
  have hn : 3 * (honest r)ᶜ.ncard < 2 * Nat.card V := by
    have h := hp r.2.horizon hc.valid.horizon_nonneg le_rfl
    unfold EnvPoint.EtaReadyAbove at h
    rw [ite_eq_right (not_le.2 (show 0 < delays r.2 (epbsAdvert ep).params.η from mul_pos (by exact_mod_cast (by omega : 0 < 8 * ep.k + 6)) hΔ))] at h
    exact more_honest (World.few_faulty (p := r.2.point) (W := delays r.2 (epbsAdvert ep).params.ahead) (mul_nonneg (Int.natCast_nonneg _) hΔ.le)
      (Finset.subset_union_left.trans Finset.subset_union_left) Finset.subset_union_right h)
  have o := ordered hc
  have ho := honest_nonempty hn
  let w := epbsToday r (longCatchUp r) (outageAhead r) (lookBack r)
  have maj : ∀ s, time r (4 * s + 2) ≤ r.2.horizon → (w.others s).card < (w.voters s).card := fun s hh =>
    (World.outnumbered (w := w) (fun s h => duty_voter hc _ h6 (by linarith) h) (θ := 1 / 2) le_rfl hbpos counts (same_committee _ _ _) hh (Finset.card_pos.1 (someone hc _ _ _ s))).1
  have h2 : time r 2 ≤ b₀ := by
    have h : ((2 : Nat) : Time) * r.1.ΔAC ≤ ((4 * ep.k + 2 : Nat) : Time) * r.1.ΔAC :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 2 ≤ 4 * ep.k + 2)) hΔ.le
    change ((2 : Nat) : Time) * r.1.ΔAC ≤ b₀
    linarith
  obtain ⟨m, e, hm, hm', he, he', hme, hem⟩ := outage_slots hk h2 h01 hb
  have fine : ∀ s, s < m ∨ e ≤ s → time r (4 * s + 2) ≤ r.2.horizon → SlotFine r (longCatchUp r) (outageAhead r) (lookBack r) s := by
    rintro s (hs | hs) hh
    · refine fine_slot (g := 0) (fun d hd _ => ?_) hc ho ahead4 (.inr hb2) (prompt_of_syncUntil hnet.1 0) (time_nonneg _) hh (maj s hh)
      have := time_mono (r := r) (show 4 * s + d ≤ 4 * m + 2 by omega)
      linarith
    · exact fine_slot (fun _ _ => reached) hc ho ahead4 (.inr hb2) (prompt_of_psync hnet.2) (he.trans (time_mono (by omega))) hh (maj s hh)
  refine ⟨hn, o, few_heard hc ahead4 (.inr hb2) counts, m, e, hm, hm', he, he', fun hh => ?_, fine⟩
  have reach : ∀ {s}, s ≤ e → time r (4 * s + 2) ≤ r.2.horizon := fun h => (time_mono (by omega)).trans hh
  refine ⟨fun i hi => (fine i (.inl hi) (reach (by omega))).1, ?_, ⟨hme, hem⟩, hk, fun s h1 h2 v hv i hik him => ?_⟩
  · exact onTime_of_prompt hc ho ahead4 (.inr hb2) (prompt_of_syncUntil hnet.1 0) (time_nonneg _) (by linarith) (maj m (reach hme.le))
  · refine .inl ⟨World.voter_stayed (w := w) (by change 0 ≤ outageAhead r; linarith) hbpos hlong ((time_mono (by omega)).trans (reach h2)) hv (h2.trans hem) hik him h1, ?_⟩
    exact (time_mono (by omega)).trans (reach h2)

theorem engineOutageGood : EngineOutageGood r := fun _ _ _ hc => outage_good hc

end Consensus.Layers.Slots.EpbsRun
end

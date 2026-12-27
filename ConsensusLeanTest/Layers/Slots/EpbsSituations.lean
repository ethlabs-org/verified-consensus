module
public import ConsensusLeanTest.Layers.Slots.EpbsGoodObligations
import ConsensusLeanTest.Layers.Slots.EpbsEngine
import ConsensusLeanTest.Layers.Slots.EpbsGood
import ConsensusLeanTest.Layers.Slots.EpbsHeard
import ConsensusLeanTest.Layers.Slots.EpbsKeepLocks
import ConsensusLeanTest.Layers.Slots.EpbsMessages
import ConsensusLeanTest.Layers.Slots.EpbsReady
import ConsensusLeanTest.Layers.Slots.EpbsRuns
import ConsensusLeanTest.Layers.Slots.MapProof
import ConsensusLean.Lemmas.Problem.SleepyIn
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-! # Today's certified situations give good slots in ePBS

`engineSleepyGood`, `engineOutageGood` and `engineHealthyGood`. The network part is that of
`EpbsGood`, and the conditions on committees are used as in `Slots/MapProof`. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Chain Epbs Framed TodayEpbs

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {r : (epbsSystem ep V).Run}

/-! ## Few others -/

/-- Every slot has a committee. -/
private theorem someone (hc : Clean r) (c W η : Time) (s : Nat) : 0 < ((epbsToday r c W η).committee s).card := by
  have h := committee_card hc.exec c W η s
  change (↑((epbsToday r c W η).committee s) : Set V).ncard = min (Fintype.card V) ep.headSeats at h
  rw [Set.ncard_coe_finset] at h
  rw [h]
  exact lt_of_lt_of_le (by decide) hc.many

omit [Nonempty V] in
/-- The committee that is watched stays the same until its votes are read. -/
private theorem same_committee (c W η : Time) (s : Nat) : ∀ t, (epbsToday r c W η).time s 0 ≤ t → t ≤ (epbsToday r c W η).time s 2 → (epbsToday r c W η).watched t = (epbsToday r c W η).committee s :=
  fun _ h1 h2 => watched_same c W η h1 (lt_of_le_of_lt h2 (time_lt (T := 4 * s + 2) (by omega)))

/-- **When a vote came that a node has**: within the slot, or before it is counted. If its sender was honest then, it was awake when it sent this vote. -/
private theorem came (hc : Clean r) (c W η : Time) {v : V} {i s : Nat} {y : HeadVote (Fintype.card V)} {t : Time} (hy : (y, t) ∈ ((Reads.atCut r v i).node.ac : State (Fintype.card V)).heads) (ht : t < time r (4 * s + 6)) (hs : y.slot = s) :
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
private theorem heard_vote (hc : Clean r) {s : Nat} {x : V} (hx : x ∈ (heardRun r c W η).others s) : x ∈ (epbsToday r c W η).committee s ∧ x ∈ (epbsToday r c W η).others s ∧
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
private theorem few_heard (hc : Clean r) (hW : 4 * r.1.ΔAC ≤ W) (hη : η ≤ 0 ∨ 2 * r.1.ΔAC ≤ η) (hcomm : r.2.point.SleepyIn (epbsToday r c W η).watched (1 / 2) η c W 0 r.2.horizon) :
    Today.FewOthers (committee r c W η) (heardRun r c W η) := by
  intro s
  change _ < (↑((epbsToday r c W η).committee s) : Set V).ncard
  rw [Set.ncard_coe_finset]
  refine World.few_of_cast (w := epbsToday r c W η) hW hη hcomm (same_committee c W η s) (someone hc c W η s) fun x hx => ?_
  obtain ⟨h1, h2, τ, h3, h4, h5, h6⟩ := heard_vote hc hx
  refine ⟨h1, h2, τ, h3, h4, h5.trans (le_of_eq ?_), h6⟩
  change _ = time r (4 * s + 2) + 4 * r.1.ΔAC
  exact time_add (4 * s + 2) 4

/-- A slot is fine if the network keeps its deadlines and the voters outnumber the others. -/
private theorem fine_slot {g cutoff : Time} {s : Nat} (hcut : ∀ d ≤ 6, time r (4 * s + d) ≤ r.2.horizon → time r (4 * s + d) - 1 ≤ cutoff) (hc : Clean r) (F : Follows r c W η) (hW : 4 * r.1.ΔAC ≤ W) (hη : η ≤ 0 ∨ 2 * r.1.ΔAC ≤ η)
    (P : Prompt r g cutoff) (hg : g ≤ time r (4 * s + 1)) (hh : time r (4 * s + 2) ≤ r.2.horizon) (hm : ((epbsToday r c W η).others s).card < ((epbsToday r c W η).voters s).card) : SlotFine r c W η s :=
  ⟨good_of_prompt hcut hc F hW hη P hg hh hm, passed_of_prompt hcut hc P (hg.trans (time_mono (by omega)))⟩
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

omit [Nonempty V] in
private theorem catches : catchUp r = 19 * r.1.ΔAC := rfl

private theorem reached {T h : Time} (hT : T ≤ h) : T - 1 ≤ h := by linarith

/-! ## The situations -/

/-- **A sleepy run has only good slots.** -/
theorem engineSleepyGood : EngineSleepyGood r := by
  rintro hc ⟨hs, hp, hK⟩
  replace hp := EnvPoint.sleepyIn_univ_iff.1 hp
  have hΔ := r.1.ΔAC_pos
  have hn : 3 * (honest r)ᶜ.ncard < 2 * Nat.card V := by
    refine more_honest (World.few_faulty (p := r.2.point) (c := delays r.2 (epbsAdvert ep).params.catchUp) (W := delays r.2 (epbsAdvert ep).params.ahead)
      (mul_nonneg (Int.natCast_nonneg _) hΔ.le) Finset.subset_union_left Finset.subset_union_right (lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (hp r.2.horizon hc.valid.horizon_nonneg le_rfl)))
    exact_mod_cast Finset.card_union_le _ _
  obtain ⟨o, F⟩ := heardRuns (engineRuns r) (catchUp r) (lookAhead r) 0 hc ahead (.inl le_rfl) hn
  have hK : r.2.point.SleepyIn (epbsToday r (catchUp r) (lookAhead r) 0).watched (1 / 2) 0 (catchUp r) (lookAhead r) 0 r.2.horizon := hK
  refine ⟨hn, o, ?_⟩
  dsimp only
  refine ⟨few_heard hc ahead (.inl le_rfl) hK, fun s hh => fine_slot (fun _ _ => reached) hc F ahead (.inl le_rfl) (prompt_of_psync hs) (time_nonneg _) hh ?_⟩
  exact World.sleepy_majority (w := epbsToday r (catchUp r) (lookAhead r) 0) (θ := 1 / 2) le_rfl le_rfl (fun s h => ready_voter hc 0 (by rw [catches]; linarith) (by linarith [ahead (r := r)]) h) hK hh (Finset.card_pos.1 (someone hc _ _ _ s))

/-- **A healthy run has good slots**, from the first one that starts a catch-up after GST. -/
theorem engineHealthyGood : EngineHealthyGood r := by
  rintro g hc ⟨hs, hH, -, hK⟩
  have hΔ := r.1.ΔAC_pos
  have hn3 : 3 * (honest r)ᶜ.ncard < Nat.card V := by
    have e : (honest r)ᶜ = ↑(r.2.faultyAt r.2.horizon) := Set.ext fun v => not_not
    rw [e, Set.ncard_coe_finset, Nat.card_eq_fintype_card]
    have h : ((r.2.faultyAt r.2.horizon).card : ℚ) < 1 / 3 * (Fintype.card V : ℚ) := hH.1
    have : (3 : ℚ) * (r.2.faultyAt r.2.horizon).card < Fintype.card V := by linarith
    exact_mod_cast this
  have hn : 3 * (honest r)ᶜ.ncard < 2 * Nat.card V := by omega
  obtain ⟨o, F⟩ := heardRuns (engineRuns r) (catchUp r) (lookAhead r) 0 hc ahead (.inl le_rfl) hn
  have hK : r.2.point.CommitteeHealthyOn (epbsToday r (catchUp r) (lookAhead r) 0).watched (1 / 2) (max g 0) r.2.horizon := hK
  refine ⟨hn3, o, ?_⟩
  dsimp only
  refine ⟨fun s hg => ?_, fun s hr hh => ?_⟩
  · change _ < (↑((epbsToday r (catchUp r) (lookAhead r) 0).committee s) : Set V).ncard
    rw [Set.ncard_coe_finset]
    refine World.few_of_healthy (w := epbsToday r (catchUp r) (lookAhead r) 0) le_rfl hK hg (same_committee _ _ _ s) (someone hc _ _ _ s) (fun x hx => (heard_vote hc hx).2.1) ?_
    rintro ⟨x, hx⟩
    obtain ⟨-, -, τ, h1, h2, -⟩ := heard_vote hc hx
    exact h1.trans h2
  · have hr' : max g 0 + catchUp r + 1 ≤ time r (4 * s) := hr
    have h0 : 0 ≤ catchUp r := by rw [catches]; linarith
    refine fine_slot (fun _ _ => reached) hc F ahead (.inl le_rfl) (prompt_of_psync hs) ?_ hh ?_
    · refine le_trans ?_ (time_mono (Nat.le_succ (4 * s)))
      linarith [le_max_left g 0]
    · exact World.healthy_majority (w := epbsToday r (catchUp r) (lookAhead r) 0) (βK := 1 / 2) le_rfl le_rfl h0 (fun s h => ready_voter hc 0 (by rw [catches]; linarith) (by linarith [ahead (r := r)]) h) hH hK hr' hh (Finset.card_pos.1 (someone hc _ _ _ s))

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

/-- **An outage of the network is an outage of the level.** -/
theorem engineOutageGood : EngineOutageGood r := by
  rintro T b₀ b₁ hc ⟨⟨hT0, hT, h01, hb⟩, hnet, hp, hK⟩
  replace hp := EnvPoint.sleepyIn_univ_iff_eta.1 hp
  have hΔ := r.1.ΔAC_pos
  have hk := ep.two_le_k
  have hT : T + ((4 * ep.k + 6 : Nat) : Time) * r.1.ΔAC ≤ b₀ := hT
  have hb : b₁ ≤ b₀ + ((4 * ep.k - 5 : Nat) : Time) * r.1.ΔAC := hb
  -- the numbers
  have hback : lookBack r = ((12 * ep.k + 7 : Nat) : Time) * r.1.ΔAC := rfl
  have scale : ∀ {a b : Nat}, a ≤ b → (a : Time) * r.1.ΔAC ≤ (b : Time) * r.1.ΔAC := fun h => mul_le_mul_of_nonneg_right (by exact_mod_cast h) hΔ.le
  have hb2 : 2 * r.1.ΔAC ≤ lookBack r := by rw [hback]; exact_mod_cast scale (a := 2) (by omega)
  have hbpos : 0 < lookBack r := by linarith
  have hlong : ((4 * (ep.k + ep.k) + 2 : Nat) : Time) * r.1.ΔAC ≤ longCatchUp r := by
    refine le_trans ?_ (le_max_right _ _)
    have h1 := scale (a := 4 * (ep.k + ep.k) + 3) (b := 12 * ep.k + 7) (by omega)
    have h2 : ((4 * (ep.k + ep.k) + 3 : Nat) : Time) * r.1.ΔAC = ((4 * (ep.k + ep.k) + 2 : Nat) : Time) * r.1.ΔAC + r.1.ΔAC := by push_cast; ring
    have h3 : (1 : Time) ≤ r.1.ΔAC := hΔ
    rw [hback]
    linarith
  have h6 : 6 * r.1.ΔAC ≤ longCatchUp r := le_trans (by rw [catches]; linarith) (le_max_left _ _)
  have hn : 3 * (honest r)ᶜ.ncard < 2 * Nat.card V := by
    have h := hp r.2.horizon hc.valid.horizon_nonneg le_rfl
    unfold EnvPoint.EtaReadyAbove at h
    rw [ite_eq_right (not_le.2 (show 0 < delays r.2 (epbsAdvert ep).params.η from hbpos))] at h
    exact more_honest (World.few_faulty (p := r.2.point) (W := delays r.2 (epbsAdvert ep).params.ahead) (mul_nonneg (Int.natCast_nonneg _) hΔ.le)
      (Finset.subset_union_left.trans Finset.subset_union_left) Finset.subset_union_right h)
  obtain ⟨o, F⟩ := heardRuns (engineRuns r) (longCatchUp r) (lookAhead r) (lookBack r) hc ahead (.inr hb2) hn
  have ho := honest_nonempty hn
  let w := epbsToday r (longCatchUp r) (lookAhead r) (lookBack r)
  have hK : ∀ δ, 0 ≤ δ → δ ≤ lookBack r → r.2.point.SleepyIn (fun t => w.watched (max 0 (t - δ))) (1 / 2) (lookBack r) (longCatchUp r) (lookAhead r) 0 r.2.horizon := hK
  have hK0 : r.2.point.SleepyIn w.watched (1 / 2) (lookBack r) (longCatchUp r) (lookAhead r) 0 r.2.horizon := fun t h0 h1 => by
    have h := hK 0 le_rfl hbpos.le t h0 h1
    dsimp only at h
    rw [sub_zero, max_eq_right h0] at h
    exact h
  have maj : ∀ s, time r (4 * s + 2) ≤ r.2.horizon → (w.others s).card < (w.voters s).card := fun s hh =>
    (World.outnumbered (w := w) (fun s h => ready_voter hc _ h6 (by linarith [ahead (r := r)]) h) (θ := 1 / 2) le_rfl hbpos hK hh (Finset.card_pos.1 (someone hc _ _ _ s))).1
  have h2 : time r 2 ≤ b₀ := by
    have h := scale (a := 2) (b := 4 * ep.k + 6) (by omega)
    change ((2 : Nat) : Time) * r.1.ΔAC ≤ b₀
    linarith
  obtain ⟨m, e, hm, hm', he, he', hme, hem⟩ := outage_slots hk h2 h01 hb
  have fine : ∀ s, s < m ∨ e ≤ s → time r (4 * s + 2) ≤ r.2.horizon → SlotFine r (longCatchUp r) (lookAhead r) (lookBack r) s := by
    rintro s (hs | hs) hh
    · refine fine_slot (g := 0) (fun d hd _ => ?_) hc F ahead (.inr hb2) (prompt_of_syncUntil hnet.1 0) (time_nonneg _) hh (maj s hh)
      have := time_mono (r := r) (show 4 * s + d ≤ 4 * m + 2 by omega)
      linarith
    · exact fine_slot (fun _ _ => reached) hc F ahead (.inr hb2) (prompt_of_psync hnet.2) (he.trans (time_mono (by omega))) hh (maj s hh)
  refine ⟨hn, o, ?_⟩
  dsimp only
  refine ⟨few_heard hc ahead (.inr hb2) hK0, m, e, hm, hm', he, he', fun hh => ?_, fine⟩
  have reach : ∀ {s}, s ≤ e → time r (4 * s + 2) ≤ r.2.horizon := fun h => (time_mono (by omega)).trans hh
  refine ⟨fun i hi => (fine i (.inl hi) (reach (by omega))).1, ?_, ⟨hme, hem⟩, hk, fun s h1 h2 v hv i hik him his => ?_⟩
  · exact onTime_of_prompt hc ho ahead (.inr hb2) (prompt_of_syncUntil hnet.1 0) (time_nonneg _) (by linarith) (maj m (reach hme.le))
  · refine .inl ⟨World.voter_stayed (w := w) (by change 0 ≤ lookAhead r; linarith [ahead (r := r)]) hbpos hlong (reach h2) hv (h2.trans hem) hik him his, ?_⟩
    exact (time_mono (by omega)).trans (reach h2)

end Consensus.Layers.Slots.EpbsRun
end

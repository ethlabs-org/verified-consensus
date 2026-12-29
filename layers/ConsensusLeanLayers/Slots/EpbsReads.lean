module
public import ConsensusLeanLayers.Slots.EpbsFed
public import ConsensusLeanLayers.Slots.EpbsLedger
import ConsensusLeanLayers.Slots.EpbsAsks
import ConsensusLeanLayers.Slots.EpbsCatchUp
import ConsensusLeanLayers.Slots.EpbsPersists
import ConsensusLeanLayers.Slots.EpbsReady
import ConsensusLeanLayers.Slots.EpbsShows
import ConsensusLeanLayers.Slots.EpbsSole
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Liveness
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadClock
import ConsensusLean.Lemmas.Model.SysLog
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-! # From what ePBS nodes show to what the certified statement claims of ledgers

The claims about an output (`Chain/Output`) speak of a node that has just acted, and of slots. The
certified ones speak of ready users, who read at any cut, and of times and transactions. Here the
first give the second, for the sleepy and the healthy situation alike:

* A ready user reads what its node showed after the last event of this node. That is at most one
  step ago, and `display` asks the node then (`asked`).
* So if the output is safe from some slot on, users agree on its tip (`readsAgree`), and with
  `ReadsAgree.readySafe` the ledger is safe.
* One of the `X` slots that start more than a delay after a time has a sole honest proposer
  (`brings`).
* One of the `N` slots that start more than 3 delays after a time is good. There the payload is out,
  and it or the chain before it has all transactions that users gave until then (`filled`). All vote
  for it in the next slot, and users see it 10 delays after the start of the good one. So
  transactions get in within `4 N + 12` delays (`txLive`). -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Model Blocks Chain Epbs TodayEpbs

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {r : (epbsSystem ep V).Run}

/-! ## Times and slots -/

omit [Nonempty V] in
theorem lt_of_time {T T' : Nat} (h : time r T < time r T') : T < T' := by
  by_contra h'
  exact absurd h (not_lt.2 (time_mono (not_lt.1 h')))

omit [Nonempty V] in
/-- The delay in which a time lies. -/
private theorem within_delay {t : Time} (h0 : 0 ≤ t) : time r (t / r.1.ΔAC).toNat ≤ t ∧ t < time r ((t / r.1.ΔAC).toNat + 1) := by
  have hΔ := r.1.ΔAC_pos
  have hq : (((t / r.1.ΔAC).toNat : Nat) : Int) = t / r.1.ΔAC := Int.toNat_of_nonneg (Int.ediv_nonneg h0 hΔ.le)
  constructor
  · change ((t / r.1.ΔAC).toNat : Int) * r.1.ΔAC ≤ t
    rw [hq]
    exact Int.ediv_mul_le _ hΔ.ne'
  · change t < (((t / r.1.ΔAC).toNat + 1 : Nat) : Int) * r.1.ΔAC
    rw [Nat.cast_add, hq, Nat.cast_one]
    exact Int.lt_ediv_add_one_mul_self _ hΔ

omit [Nonempty V] in
/-- The first slot that starts at time `t` or later. -/
theorem first_slot {t : Time} (h0 : 0 ≤ t) : ∃ s, t ≤ time r (4 * s) ∧ time r (4 * s) < t + 4 * r.1.ΔAC := by
  classical
  have hex : ∃ s, t ≤ time r (4 * s) := ⟨(t / r.1.ΔAC).toNat + 1, (within_delay h0).2.le.trans (time_mono (by omega))⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases h : Nat.find hex with _ | s
  · have hΔ := r.1.ΔAC_pos
    have e : time r (4 * 0) = 0 := by unfold time; simp
    rw [e]
    linarith
  · have h1 := not_le.1 (Nat.find_min hex (m := s) (by omega))
    have h2 := time_add (r := r) (4 * s) 4
    rw [show 4 * (s + 1) = 4 * s + 4 by ring, h2]
    push_cast
    linarith

/-! ## The last event of a node -/

open Classical in
/-- The last of the first `i` cuts right after an event of node `v`, or the start. -/
private noncomputable def own (r : (epbsSystem ep V).Run) (v : V) : Nat → Nat
  | 0 => 0
  | i + 1 => if ∃ ev, r.2.events[i]? = some ev ∧ ev.node = v then i + 1 else own r v i

omit [Nonempty V] in
private theorem own_le (v : V) (i : Nat) : own r v i ≤ i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    unfold own
    split
    · exact le_rfl
    · exact ih.trans (Nat.le_succ i)

omit [Nonempty V] in
private theorem own_mono (v : V) : Monotone (own r v) := monotone_nat_of_le_succ fun i => by
  conv_rhs => unfold own
  split
  · exact (own_le v i).trans (Nat.le_succ i)
  · exact le_rfl

omit [Nonempty V] in
/-- **Since then** the node has not changed, and its clock shows the time of this event. -/
private theorem own_spec (hc : Faithful r) (v : V) {i : Nat} (hi : i ≤ r.2.events.length) : Reads.atCut r v (own r v i) = Reads.atCut r v i ∧ (Reads.atCut r v i).time = r.2.cutTime (own r v i) ∧
    ∀ k < i, ∀ ev, r.2.events[k]? = some ev → ev.node = v → evtTime r k ≤ r.2.cutTime (own r v i) := by
  have hv := hc.exec
  induction i with
  | zero =>
    obtain ⟨-, h0, h1, -⟩ := Family.key_time_queuedHeads r hv v (Nat.zero_le _)
    exact ⟨rfl, le_antisymm h1 h0, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ i ih =>
    unfold own
    split
    · rename_i h
      obtain ⟨ev, he, hn⟩ := h
      obtain ⟨-, -, h1, -⟩ := Family.key_time_queuedHeads r hv v hi
      refine ⟨rfl, le_antisymm h1 ?_, fun k hk _ _ _ => evtTime_mono hv (Nat.le_of_lt_succ hk) hi⟩
      exact (evtTime_of_getElem he).le.trans (clock_ge_of_event hv he hn (Nat.lt_succ_self i))
    · rename_i h
      obtain ⟨h1, h2, h3⟩ := ih (Nat.le_of_succ_le hi)
      rw [(event_other (r := r) (y := v) (i := i) fun ev he hn => h ⟨ev, he, hn⟩).2]
      refine ⟨h1, h2, fun k hk ev he hn => ?_⟩
      rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl | hk
      · exact absurd ⟨ev, he, hn⟩ h
      · exact h3 k hk ev he hn

/-- What a node shows depends on its state only. -/
private theorem shown_own (hc : Faithful r) (v : V) {i : Nat} (hi : i ≤ r.2.events.length) : shown r v (own r v i) = shown r v i := by
  unfold shown
  rw [(own_spec hc v hi).1]

/-- **A ready node is asked** after its last event, and this is at most one step ago. -/
private theorem asked (hc : Faithful r) {v : V} {i : Nat} (hi : i ≤ r.2.events.length) (hv : r.2.point.Ready (catchUp r) v (r.2.cutTime i)) : (display r).reads v (own r v i) ∧ step r i ≤ step r (own r v i) + 1 := by
  have hx : r.2.ExecutionValid := hc.exec
  have hΔ := r.1.ΔAC_pos
  have hj := (own_le (r := r) v i).trans hi
  have hjt := cutTime_up hc.exec (own_le (r := r) v i) hi
  obtain ⟨-, e2, e3⟩ := own_spec hc v hi
  obtain ⟨h1, h2⟩ := step_time hc.exec hi
  have c12 := catchUp_ge (r := r)
  have add : ∀ a n : Nat, time r (a + n) = time r a + (n : Time) * r.1.ΔAC := time_add
  have hl : step r i ≤ step r (own r v i) + 1 := by
    rcases h : step r i with _ | n
    · exact Nat.zero_le _
    -- it ticked at the full delay before the last one, and this is over
    rw [h] at h1 h2
    have h3 := (time_lt (r := r) (Nat.lt_succ_self n)).trans_le h1
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 (hx.tick_total v _ (time_nonneg n) (h3.le.trans (cutTime_horizon hc.exec hi)) (fun hf => hv.1 (r.2.point.faultyAt_mono h3.le hf)) (hv.2 _ (max_le (time_nonneg _) (by
      have := add n 2
      push_cast at this
      linarith)) h3.le))
    have hkl := (List.getElem?_eq_some_iff.1 hk).1
    have ek := evtTime_of_getElem hk
    have hki : k < i := by
      by_contra hik
      exact absurd ((cutTime_up hc.exec (i := i) (j := k + 1) (by omega) hkl).trans (ek : evtTime r k = _).le) (not_le.2 h3)
    have := e3 k hki _ hk rfl
    rw [ek] at this
    exact Nat.succ_le_succ (Nat.lt_succ_iff.1 (lt_of_time (this.trans_lt (step_time hc.exec hj).2)))
  refine ⟨?_, hl⟩
  change own r v i ≤ r.2.events.length ∧ (Reads.atCut r v (own r v i)).time = r.2.cutTime (own r v i) ∧ r.2.point.HonestAt v (r.2.cutTime (own r v i)) ∧
    r.2.point.AwakeOnClosed v (time r (4 * (slotAt (step r (own r v i)) - 1))) (r.2.cutTime (own r v i))
  refine ⟨hj, by rw [(own_spec hc v hi).1]; exact e2, fun hf => hv.1 (r.2.point.faultyAt_mono hjt hf), fun u a b => hv.2 u (max_le ((time_nonneg _).trans a) ?_) (b.trans hjt)⟩
  have h4 : time r (step r i + 1) ≤ time r (4 * (slotAt (step r (own r v i)) - 1) + 11) := time_mono (by unfold slotAt; omega)
  rw [add _ 11] at h4
  push_cast at h4
  linarith

/-- The votes of the slot that gives the head have arrived. -/
theorem slot_reached (hc : Faithful r) {v : V} {i : Nat} (h : (display r).reads v i) (h0 : 0 < (display r).slot i) : time r (4 * (display r).slot i + 2) ≤ r.2.horizon := by
  have hi : i ≤ r.2.events.length := h.1
  have hs := (step_time hc.exec hi).1
  refine (time_mono ?_).trans (hs.trans (cutTime_horizon hc.exec hi))
  change 0 < slotAt (step r i) at h0
  change 4 * slotAt (step r i) + 2 ≤ step r i
  unfold slotAt at h0 ⊢
  omega

variable [Ordered r]

/-! ## Safety -/

/-- **Ready users agree on what they read** from time `t₀` on, if the output is safe from slot `first` on. -/
theorem readsAgree (hc : Faithful r) {o : Outcome V (Spot r)} {life g first : Nat} (H : (display r).Safe o life g first)
    (settled : ∀ v i, (display r).reads v i → first ≤ (display r).slot i → o.Settled life g ((display r).slot i)) {t₀ : Time} (h0 : first = 0 ∨ time r (4 * first + 3) ≤ t₀) :
    ReadsAgree r t₀ := by
  have hv := hc.exec
  have key : ∀ v i, i ≤ r.2.events.length → t₀ ≤ r.2.cutTime i → r.2.point.Ready (catchUp r) v (r.2.cutTime i) →
      (display r).reads v (own r v i) ∧ first ≤ (display r).slot (own r v i) ∧ IsGreatest {C | (display r).Shows v (own r v i) C} (shown r v i) ∧ HonestCut r v i := by
    intro v i hi ht hr
    obtain ⟨a, b⟩ := asked hc hi hr
    refine ⟨a, ?_, shown_own hc v hi ▸ shown_read hc a.1 a.2.2.1, hi, hr.1⟩
    rcases h0 with rfl | h0
    · exact Nat.zero_le _
    have := lt_of_time ((h0.trans ht).trans_lt (step_time hv hi).2)
    change first ≤ slotAt (step r (own r v i))
    unfold slotAt
    omega
  constructor
  · intro u v i j hi hj hu hv'
    obtain ⟨a1, a2, a3, a4⟩ := key u i hu.1 hi hu.2
    obtain ⟨b1, b2, b3, b4⟩ := key v j hv'.1 hj hv'.2
    exact ((H u _ _ a2 a1 (settled u _ a1 a2) a3.1).1 v _ _ b2 b1 (settled v _ b1 b2) b3.1).imp (extends_mono hc b4) (extends_mono hc a4)
  · intro v i j hij hi hu hv'
    obtain ⟨a1, a2, a3, a4⟩ := key v i hu.1 hi hu.2
    obtain ⟨b1, b2, b3, b4⟩ := key v j hv'.1 (hi.trans (cutTime_up hv hij hv'.1)) hv'.2
    exact extends_mono hc b4 (b3.2 ((H v _ _ a2 a1 (settled v _ a1 a2) a3.1).2.1 _ (own_mono v hij) b1 (settled v _ b1 b2)))

/-! ## Transactions -/

/-- **Every `X` slots a sole leader comes.** Take any time `t` from the start of slot `a` on. One of the `X` slots that start after `t + ΔAC` has a sole leader. This is so as long as leaders come, until time `z`. -/
@[expose] def Brings (r : (epbsSystem ep V).Run) [Ordered r] (c W η : Time) (X a : Nat) (z : Time) : Prop :=
  ∀ t, time r (4 * a) ≤ t → t + r.1.ΔAC + (X : Time) * (4 * r.1.ΔAC) + r.1.ΔAC ≤ z → ∃ n p Q, a ≤ n ∧ t + r.1.ΔAC < time r (4 * (n + 1)) ∧ time r (4 * (n + 1)) ≤ t + r.1.ΔAC + (X : Time) * (4 * r.1.ΔAC) ∧
    (outcome r c W η).onlyLeader n p Q ∧ slot Q.block.block = n + 1

/-- So a sole leader comes in one of the `X` slots after a slot `s`. -/
theorem Brings.next {c W η z : Time} {X a : Nat} (B : Brings r c W η X a z) {s : Nat} (hs : a ≤ s) (hz : time r (4 * (s + X) + 2) ≤ z) :
    ∃ n p Q, s ≤ n ∧ n < s + X ∧ (outcome r c W η).onlyLeader n p Q ∧ slot Q.block.block = n + 1 := by
  have e : time r (4 * s) + r.1.ΔAC + (X : Time) * (4 * r.1.ΔAC) = time r (4 * (s + X) + 1) := by unfold time; push_cast; ring
  have e' : time r (4 * (s + X) + 1) + r.1.ΔAC = time r (4 * (s + X) + 2) := by unfold time; push_cast; ring
  obtain ⟨n, p, Q, -, h1, h2, h3, h4⟩ := B (time r (4 * s)) (time_mono (by omega)) (by rwa [e, e'])
  rw [e] at h2
  have h1 := lt_of_time ((Int.lt_add_of_pos_right _ r.1.ΔAC_pos).trans h1)
  have h2 := lt_of_time (h2.trans_lt (time_lt (Nat.lt_succ_self _)))
  exact ⟨n, p, Q, by omega, by omega, h3, h4⟩

omit [Nonempty V] [Ordered r] in
/-- A block is proposed when its slot starts. -/
theorem proposed_tick {i : Nat} {B : Beacon (Fintype.card V)} (h : Proposed ep r i B) : evtTime r i = time r (4 * B.slot) :=
  (evtTime_of_getElem h.1).trans (by
    change 4 * r.1.ΔAC * (B.slot : Time) = ((4 * B.slot : Nat) : Time) * r.1.ΔAC
    push_cast
    ring)

/-- **Whoever is selected for slot `n + 1` is honest and ready** when it starts, and honest a delay later. -/
def LedIn (r : (epbsSystem ep V).Run) (n : Nat) : Prop :=
  HonestReadyIn r.2.point r.2.key (fun s => r.2.sel (.proposer s)) (n + 1) (catchUp r) (time r (4 * (n + 1))) (((1 : Nat) : Time) * r.1.ΔAC)

omit [Nonempty V] [Ordered r] in
theorem ledIn_iff {n : Nat} : LedIn r n ↔
    HonestReadyIn r.2.point r.2.key (fun s => r.2.sel (.proposer s)) (n + 1) (catchUp r) (time r (4 * (n + 1))) (((1 : Nat) : Time) * r.1.ΔAC) := by rfl

omit [Nonempty V] [Ordered r] in
/-- **The leaders of today's progress condition**, in slots: a pattern starts in the next `X` slots after a time. -/
theorem leaders_come {cap : Capability} {X : (epbsAdvert ep).Idx} {start z t : Time} (hled : LedOn (epbsLeaders ep) (epbsAdvert ep) r.2 cap X start z) (hz : z ≤ r.2.horizon) (h0 : max start 0 ≤ t)
    (ht : t + (((epbsAdvert ep).progress cap X).len : Time) * (4 * r.1.ΔAC) ≤ z) :
    ∃ n, t < time r (4 * (n + 1)) ∧ time r (4 * (n + 1)) ≤ t + ((X.1 : Nat) : Time) * (4 * r.1.ΔAC) ∧ ∀ j ∈ ((epbsAdvert ep).progress cap X).pattern.offsets, LedIn r (n + j) := by
  let G : TimeGrid := ⟨4 * r.1.ΔAC, Int.mul_pos (by decide) r.1.ΔAC_pos⟩
  have hrec : PatternRecurrence r.2.point r.2.key (fun s => r.2.sel (.proposer s)) G ((epbsAdvert ep).progress cap X) (catchUp r) start z := hled
  have et : ∀ j : Nat, G.slotTime j = time r (4 * j) := fun j => by
    change (j : Time) * (4 * r.1.ΔAC) = ((4 * j : Nat) : Time) * r.1.ΔAC
    push_cast
    ring
  obtain ⟨u, h1, h2, h3⟩ := hrec t h0 ht (ht.trans hz)
  rw [et] at h1 h2
  obtain ⟨n, rfl⟩ : ∃ n : Nat, u = n + 1 := Nat.exists_eq_succ_of_ne_zero (by
    rintro rfl
    have := (le_max_right start 0).trans_lt (h0.trans_lt h1)
    simp [time] at this)
  refine ⟨n, h1, h2, fun j hj => ?_⟩
  have h3 := h3 j hj
  rw [et, show n + 1 + j = n + j + 1 from Nat.add_right_comm n 1 j] at h3
  exact h3

/-- **Such a leader is the only one** in a run in which the votes of the payload committees go round. Its proposer is ready when the slot starts. -/
theorem led_block (hc : Faithful r) {W η : Time} {n : Nat} (hlast : time r (4 * (n + 1) + 1) ≤ r.2.horizon) (h : LedIn r n)
    (passed : Passed (heardRun r (catchUp r) W η) (mail r) n) : ∃ p Q, (outcome r (catchUp r) W η).onlyLeader n p Q ∧
      ∃ k B, Proposed ep r k B ∧ B ∈ HonestBlocks r ∧ B.slot = n + 1 ∧ Q.block = ⟨⟨B.root⟩, .open⟩ ∧ r.2.point.Ready (catchUp r) (r.2.key B.proposer) (time r (4 * (n + 1))) := by
  have hΔ := r.1.ΔAC_pos
  obtain ⟨⟨k, hk⟩, hpick⟩ := h
  obtain ⟨hready, hhon⟩ := hpick k hk
  have hhon : r.2.point.HonestAt (r.2.key k) (time r (4 * (n + 1) + 1)) := by
    have h : r.2.point.HonestAt (r.2.key k) (min (time r (4 * (n + 1)) + ((1 : Nat) : Time) * r.1.ΔAC) r.2.horizon) := hhon
    rwa [← time_add, min_eq_left hlast] at h
  have hkk : r.2.ownKey (r.2.key k) = k := r.2.key.symm_apply_apply k
  have c12 := catchUp_ge (r := r)
  obtain ⟨Q, hQ⟩ := leader_read (catchUp r) W η hc (by linarith) n (r.2.key k) (show r.2.ownKey (r.2.key k) ∈ r.2.sel (.proposer (n + 1)) by rw [hkk]; exact hk) hready hlast hhon passed
  have hl : (r.2.key k, Q) ∈ (run r (catchUp r) W η).leaders (n + 1) := (show (run r (catchUp r) W η).leaders (n + 1) = {(r.2.key k, Q)} from hQ.1.1) ▸ rfl
  obtain ⟨i, o, it, he, -, -, hB, hsl, -, hprop, hQe⟩ := leader_block hc _ _ _ hl
  have hb : Q.block = ⟨⟨(it.beacon ep.genesisRoot (r.2.hash it) (r.2.ownKey (r.2.key k))).root⟩, .open⟩ := by rw [hQe, proposal_eq hc hB]
  have hkey : r.2.key (it.beacon ep.genesisRoot (r.2.hash it) (r.2.ownKey (r.2.key k))).proposer = r.2.key k := r.2.key.apply_symm_apply _
  exact ⟨_, Q, hQ, i, _, hprop, hB, hsl, hb, by rw [hkey]; exact hready⟩

/-- **The leaders of today's progress condition do this** in a run in which the votes of the payload committees go round. -/
theorem brings (hc : Faithful r) {cap : Capability} (hcap : cap ≠ .final) {X : ℕ+} {start z W η : Time} {a : Nat}
    (hled : LedOn (epbsLeaders ep) (epbsAdvert ep) r.2 cap X start z) (hst : start ≤ time r (4 * a)) (hz : z ≤ r.2.horizon)
    (passed : ∀ s ≥ a, time r (4 * s + 2) ≤ r.2.horizon → Passed (heardRun r (catchUp r) W η) (mail r) s) : Brings r (catchUp r) W η X a z := by
  intro t hat hh
  have hΔ := r.1.ΔAC_pos
  have h0 := time_nonneg (r := r) (4 * a)
  have ep' : (epbsAdvert ep).progress cap X = ⟨Pattern.single, X, 1⟩ := by
    change (⟨if cap = .final then _ else _, X, 1⟩ : Recurrence) = _
    rw [ite_eq_right hcap]
  have hlen : ((epbsAdvert ep).progress cap X).len = X := by rw [ep']; simp [Recurrence.len, Pattern.single, Pattern.span]
  obtain ⟨n, h1, h2, h3⟩ := leaders_come hled hz (t := t + r.1.ΔAC) (max_le (by linarith) (by linarith)) (by
    rw [hlen]
    linarith)
  have h2 : time r (4 * (n + 1)) ≤ t + r.1.ΔAC + ((X : Nat) : Time) * (4 * r.1.ΔAC) := h2
  have h5 := lt_of_time (by linarith : time r (4 * a) < time r (4 * (n + 1)))
  have hlast : time r (4 * (n + 1) + 1) ≤ r.2.horizon := by
    rw [time_add, Nat.cast_one, one_mul]
    linarith
  obtain ⟨p, Q, a1, k, B, -, a2, a3, a4, -⟩ := led_block (W := W) (η := η) hc hlast (h3 0 (by rw [ep']; exact List.mem_singleton_self 0)) (passed n (by omega) ((time_mono (by omega)).trans hlast))
  exact ⟨n, p, Q, by omega, h1, h2, a1, by rw [a4]; exact (slot_eq hc ⟨a2, rfl⟩).trans a3⟩

/-! ## Good slots -/

/-- **What a good slot gives**: a sole leader with the block of a good builder, whose payload is out. -/
structure Filled (r : (epbsSystem ep V).Run) [Ordered r] (c W η : Time) (n : Nat) (B : Beacon (Fintype.card V)) : Prop where
  led : ∃ p Q, (outcome r c W η).onlyLeader n p Q ∧ Q.block = ⟨⟨B.root⟩, .open⟩
  honest : B ∈ HonestBlocks r
  slot : B.slot = n + 1
  good : GoodBuilder r.2 B
  binds : ∃ P : Envelope (Fintype.card V), P.Binds B id
  fed : FedIn r c W η n ⟨B.root⟩

/-- **A good slot does this** as long as the network keeps its deadlines and the votes of the payload committees go round. -/
theorem filled (hc : Faithful r) (ho : (honest r).Nonempty) {g W η : Time} (hW : 4 * r.1.ΔAC ≤ W) (P : Prompt r g r.2.horizon) {n : Nat} (hg : g ≤ time r (4 * (n + 1) + 1)) (hz : time r (4 * (n + 1) + 6) ≤ r.2.horizon)
    (passed : Passed (heardRun r (catchUp r) W η) (mail r) n) (h : GoodSlot r.2 (n + 1)) : ∃ B, Filled r (catchUp r) W η n B := by
  have et : 4 * r.1.ΔAC * ((n + 1 : Nat) : Time) = time r (4 * (n + 1)) := by unfold time; push_cast; ring
  obtain ⟨h1, h2, h3⟩ := h
  rw [et] at h1
  obtain ⟨p, Q, a1, k, B, a2, a3, a4, a5, -⟩ := led_block (W := W) (η := η) hc ((time_mono (by omega)).trans hz) h1 passed
  obtain ⟨b1, b2⟩ := h2 B (by
    obtain ⟨htick, o, ho, it, hm, hauth, hBi⟩ := id a2
    exact ⟨_, _, o, it, B.proposer, ⟨k, .inl htick, ho⟩, hm, a4 ▸ hauth, (congrArg Goldilocks.Block.slot hBi).symm.trans a4, hBi⟩)
  refine ⟨B, ⟨p, Q, a1, a5⟩, a3, a4, b1, ?_, fed_of hc ho hW P a2 a4 hg hz b2 h3⟩
  obtain ⟨_, _, E, _, _, _, hE⟩ := b2 (by
    rw [a4, et]
    refine le_trans (le_of_eq ?_) ((time_mono (show 4 * (n + 1) + 1 ≤ 4 * (n + 1) + 6 by omega)).trans hz)
    rw [time_add, Nat.cast_one, one_mul])
  exact ⟨E, hE⟩

omit [Nonempty V] [Ordered r] in
/-- **Good slots come**: one of the next `N` slots after a time is good. -/
theorem good_slot_comes {N : ℕ+} {a b q : Time} (h : GoodSlotsOn r.2 N a b) (ha : max a 0 ≤ q) (hb : q + ((N : Nat) : Time) * (4 * r.1.ΔAC) ≤ b) (hz : q + ((N : Nat) : Time) * (4 * r.1.ΔAC) ≤ r.2.horizon) :
    ∃ n, q < time r (4 * (n + 1)) ∧ time r (4 * (n + 1)) ≤ q + ((N : Nat) : Time) * (4 * r.1.ΔAC) ∧ GoodSlot r.2 (n + 1) := by
  have e : delays r.2 (4 * N) = ((N : Nat) : Time) * (4 * r.1.ΔAC) := by
    change ((4 * (N : Nat) : Nat) : Time) * r.1.ΔAC = _
    push_cast
    ring
  have et : ∀ s : Nat, 4 * r.1.ΔAC * (s : Time) = time r (4 * s) := fun s => by unfold time; push_cast; ring
  obtain ⟨s, h1, h2, h3⟩ := h q ha (by rwa [e]) (by rwa [e])
  rw [et] at h1 h2
  rw [e] at h2
  obtain ⟨n, rfl⟩ : ∃ n : Nat, s = n + 1 := Nat.exists_eq_succ_of_ne_zero (by
    rintro rfl
    have := (le_max_right a 0).trans_lt (ha.trans_lt h1)
    simp [time] at this)
  exact ⟨n, h1, h2, h3⟩

/-- **Transactions reach every ready user** within `4 N + 12` delays from time `t₀` on, after the delay in which a transaction spreads, if every `N` slots have a good one. The good slots may stop 5 delays before the end of the run. -/
theorem txLive (hc : Faithful r) {W η : Time} {life g a : Nat} {N : ℕ+} {start b : Time} (H : Takes r (catchUp r) W η life g) (good : GoodSlotsOn r.2 N start b)
    (fill : ∀ n ≥ a, time r (4 * (n + 1) + 6) ≤ r.2.horizon → GoodSlot r.2 (n + 1) → ∃ B, Filled r (catchUp r) W η n B)
    (settled : ∀ s ≥ a, time r (4 * s + 2) ≤ r.2.horizon → (outcome r (catchUp r) W η).Settled life g s) {t₀ : Time} (ha : time r (4 * a) ≤ t₀) (hs : start ≤ t₀) (hb : r.2.horizon ≤ b + 5 * r.1.ΔAC) :
    (reads r.2).TxLive (catchUp r) Output.confirmed t₀ (delays r.2 (4 * N + 12)) := by
  intro x t t' hx ht hz v hv
  have hx' := hc.exec
  have hΔ := r.1.ΔAC_pos
  change max t t₀ + r.1.ΔAC + ((4 * (N : Nat) + 12 : Nat) : Time) * r.1.ΔAC ≤ t' at ht
  change t' ≤ r.2.horizon at hz
  have hv : r.2.point.Ready (catchUp r) v t' := hv
  push_cast at ht
  have h0 := (time_nonneg (4 * a)).trans ha
  have m1 := le_max_left t t₀
  have m2 := le_max_right t t₀
  obtain ⟨n, c1, c2, c3⟩ := good_slot_comes good (q := max t t₀ + 3 * r.1.ΔAC) (max_le (by linarith) (by linarith)) (by linarith) (by linarith)
  have han : a ≤ n := by
    have := lt_of_time ((ha.trans m2).trans_lt ((le_add_of_nonneg_right (by linarith : (0 : Time) ≤ 3 * r.1.ΔAC)).trans_lt c1))
    omega
  have hlow : time r (4 * (n + 2) + 6) ≤ t' := by
    rw [show 4 * (n + 2) + 6 = 4 * (n + 1) + 10 by ring, time_add]
    push_cast
    linarith
  obtain ⟨B, F⟩ := fill n han ((time_mono (by omega)).trans (hlow.trans hz)) c3
  obtain ⟨p, Q, d1, d2⟩ := F.led
  have st : ∀ s, a ≤ s → s ≤ n + 2 → (outcome r (catchUp r) W η).Settled life g s := fun s h1 h2 => settled s h1 ((time_mono (by omega)).trans (hlow.trans hz))
  have all := H.next n p Q ⟨B.root⟩ (st n han (by omega)) (st _ (by omega) (by omega)) d1 d2 F.fed
  have h0 : 0 ≤ t' := (time_nonneg _).trans hlow
  obtain ⟨a1, a2⟩ := ready_reads hc h0 hz hv
  have a3 : n + 2 < slotAt (step r ((reads r.2).endCut t')) := by
    have hT := lt_of_time (hlow.trans_lt (a2.symm.le.trans_lt (step_time hx' a1.1).2))
    unfold slotAt
    omega
  have hshow := H.voted (n + 2) _ (st _ (by omega) le_rfl) all v _ a3 a1 (settled _ (by change a ≤ slotAt (step r _); omega) (slot_reached hc a1 ((Nat.zero_le _).trans_lt a3)))
  refine mem_read hc F.honest (by have := F.slot; omega) F.binds F.good ⟨h0, hz, hv⟩ ((shown_read hc a1.1 a1.2.2.1).2 hshow) ⟨t, hx, ?_⟩
  rw [F.slot, show 4 * r.1.ΔAC * ((n + 1 : Nat) : Time) = time r (4 * (n + 1)) by unfold time; push_cast; ring]
  linarith

end Consensus.Layers.Slots.EpbsRun
end

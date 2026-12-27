module
public import ConsensusLeanTest.Layers.Slots.EpbsLedger
import ConsensusLeanTest.Layers.Slots.EpbsAsks
import ConsensusLeanTest.Layers.Slots.EpbsPersists
import ConsensusLeanTest.Layers.Slots.EpbsReady
import ConsensusLeanTest.Layers.Slots.EpbsShows
import ConsensusLeanTest.Layers.Slots.EpbsSole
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
* So if the output is safe from some slot on, the ledger is (`readySafe`).
* In every `X` slots a sole honest proposer brings all transactions that users gave before
  (`brings`). So if the output is live, transactions get in within `4 X + 9` delays (`txLive`). -/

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
private theorem own_spec (hc : Clean r) (v : V) {i : Nat} (hi : i ≤ r.2.events.length) : Reads.atCut r v (own r v i) = Reads.atCut r v i ∧ (Reads.atCut r v i).time = r.2.cutTime (own r v i) ∧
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
private theorem shown_own (hc : Clean r) (v : V) {i : Nat} (hi : i ≤ r.2.events.length) : shown r v (own r v i) = shown r v i := by
  unfold shown
  rw [(own_spec hc v hi).1]

/-- **A ready node is asked** after its last event, and this is at most one step ago. -/
private theorem asked (hc : Clean r) {v : V} {i : Nat} (hi : i ≤ r.2.events.length) (hv : r.2.point.Ready (catchUp r) v (r.2.cutTime i)) : (display r).reads v (own r v i) ∧ step r i ≤ step r (own r v i) + 1 := by
  have hx : r.2.ExecutionValid := hc.exec
  have hΔ := r.1.ΔAC_pos
  have hj := (own_le (r := r) v i).trans hi
  have hjt := cutTime_up hc.exec (own_le (r := r) v i) hi
  obtain ⟨-, e2, e3⟩ := own_spec hc v hi
  obtain ⟨h1, h2⟩ := step_time hc.exec hi
  have c19 : catchUp r = 19 * r.1.ΔAC := rfl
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
theorem slot_reached (hc : Clean r) {v : V} {i : Nat} (h : (display r).reads v i) (h0 : 0 < (display r).slot i) : time r (4 * (display r).slot i + 2) ≤ r.2.horizon := by
  have hi : i ≤ r.2.events.length := h.1
  have hs := (step_time hc.exec hi).1
  refine (time_mono ?_).trans (hs.trans (cutTime_horizon hc.exec hi))
  change 0 < slotAt (step r i) at h0
  change 4 * slotAt (step r i) + 2 ≤ step r i
  unfold slotAt at h0 ⊢
  omega

variable [Ordered r]

/-! ## Safety -/

/-- **Ready users read a safe ledger** from time `t₀` on, if the output is safe from slot `first` on. -/
theorem readySafe (hc : Clean r) {o : Outcome V (Spot r)} {life g first : Nat} (H : (display r).Safe o life g first)
    (settled : ∀ v i, (display r).reads v i → first ≤ (display r).slot i → o.Settled life g ((display r).slot i)) {t₀ : Time} (h0 : first = 0 ∨ time r (4 * first + 3) ≤ t₀) :
    (reads r.2).ReadySafe (catchUp r) Output.confirmed t₀ := by
  have hv := hc.exec
  have key : ∀ v i, i ≤ r.2.events.length → t₀ ≤ r.2.cutTime i → r.2.point.Ready (catchUp r) v (r.2.cutTime i) →
      (display r).reads v (own r v i) ∧ first ≤ (display r).slot (own r v i) ∧ IsGreatest {C | (display r).Shows v (own r v i) C} (shown r v i) ∧ HonestCut r v i := by
    intro v i hi ht hr
    obtain ⟨a, b⟩ := asked hc hi hr
    refine ⟨a, ?_, shown_own hc v hi ▸ shownRead hc v _ a.1 a.2.2.1, hi, hr.1⟩
    rcases h0 with rfl | h0
    · exact Nat.zero_le _
    have := lt_of_time ((h0.trans ht).trans_lt (step_time hv hi).2)
    change first ≤ slotAt (step r (own r v i))
    unfold slotAt
    omega
  constructor
  · intro u v i j hi hj hu hv'
    obtain ⟨a1, a2, a3, a4⟩ := key u i hi.1 hi.2 hu
    obtain ⟨b1, b2, b3, b4⟩ := key v j hj.1 hj.2 hv'
    exact ((H u _ _ a2 a1 (settled u _ a1 a2) a3.1).1 v _ _ b2 b1 (settled v _ b1 b2) b3.1).imp (read_mono hc a4 b4) (read_mono hc b4 a4)
  · intro v i j hi hij hj hu hv'
    obtain ⟨a1, a2, a3, a4⟩ := key v i hi.1 hi.2 hu
    obtain ⟨b1, b2, b3, b4⟩ := key v j hj.1 hj.2 hv'
    exact read_mono hc a4 b4 (b3.2 ((H v _ _ a2 a1 (settled v _ a1 a2) a3.1).2.1 _ (own_mono v hij) b1 (settled v _ b1 b2)))

/-! ## Transactions -/

/-- **Every `X` slots a sole leader brings all transactions** that users gave before, in slot `a` and later, until time `z`. -/
@[expose] def Brings (r : (epbsSystem ep V).Run) [Ordered r] (c W η : Time) (X a : Nat) (z : Time) : Prop :=
  ∀ s ≥ a, time r (4 * (s + X) + 1) ≤ z → ∃ n p Q, s ≤ n ∧ n < s + X ∧ (outcome r c W η).onlyLeader n p Q ∧ slot Q.block.block = n + 1 ∧
    ∀ x, r.2.point.SubmittedToSome x (time r (4 * s)) → ∃ k B, Proposed ep r k B ∧ 0 < B.slot ∧ Q.block = ⟨⟨B.root⟩, .open⟩ ∧ x ∈ decodeTxs B.input

/-- **Whoever is selected for slot `n + 1` is honest and ready** when it starts, and honest a delay later. -/
def LedIn (r : (epbsSystem ep V).Run) (n : Nat) : Prop :=
  HonestReadyIn r.2.point r.2.key (fun s => r.2.sel (.proposer s)) (n + 1) (catchUp r) (time r (4 * (n + 1))) (((1 : Nat) : Time) * r.1.ΔAC)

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

/-- **Such a leader is the only one** in a synchronous run in which the votes of the payload committees go round, and its block has all transactions that users gave to an honest node more than a delay before. -/
theorem leads_at (hc : Clean r) {gst W η : Time} {n : Nat} (hs : r.2.log.PSync r.2.point gst) (hg : gst + r.1.ΔAC < time r (4 * (n + 1))) (hlast : time r (4 * (n + 1) + 1) ≤ r.2.horizon) (h : LedIn r n)
    (passed : Passed (heardRun r (catchUp r) W η) (mail r) n) : ∃ p Q, (outcome r (catchUp r) W η).onlyLeader n p Q ∧ slot Q.block.block = n + 1 ∧
      ∃ k B, Proposed ep r k B ∧ B ∈ HonestBlocks r ∧ 0 < B.slot ∧ Q.block = ⟨⟨B.root⟩, .open⟩ ∧ ∀ x t, t + r.1.ΔAC < time r (4 * (n + 1)) → r.2.point.SubmittedToSome x t → x ∈ decodeTxs B.input := by
  have hΔ := r.1.ΔAC_pos
  obtain ⟨⟨k, hk⟩, hpick⟩ := h
  obtain ⟨hready, hhon⟩ := hpick k hk
  have hhon : r.2.point.HonestAt (r.2.key k) (time r (4 * (n + 1) + 1)) := by
    have h : r.2.point.HonestAt (r.2.key k) (min (time r (4 * (n + 1)) + ((1 : Nat) : Time) * r.1.ΔAC) r.2.horizon) := hhon
    rwa [← time_add, min_eq_left hlast] at h
  have hkk : r.2.ownKey (r.2.key k) = k := r.2.key.symm_apply_apply k
  have c19 : catchUp r = 19 * r.1.ΔAC := rfl
  obtain ⟨Q, hQ⟩ := (leaderRead (r := r)) (catchUp r) W η hc (by linarith) n (r.2.key k) (show r.2.ownKey (r.2.key k) ∈ r.2.sel (.proposer (n + 1)) by rw [hkk]; exact hk) hready hlast hhon passed
  have hl : (r.2.key k, Q) ∈ (run r (catchUp r) W η).leaders (n + 1) := (show (run r (catchUp r) W η).leaders (n + 1) = {(r.2.key k, Q)} from hQ.1.1) ▸ rfl
  obtain ⟨i, o, it, he, -, -, hB, hsl, -, hprop, hQe⟩ := leader_block hc _ _ _ hl
  have hb : Q.block = ⟨⟨(it.beacon ep.genesisRoot (r.2.hash it) (r.2.ownKey (r.2.key k))).root⟩, .open⟩ := by rw [hQe, proposal_eq hc hB]
  refine ⟨_, Q, hQ, by rw [hb]; exact (slot_eq hc ⟨hB, rfl⟩).trans hsl, i, _, hprop, hB, hsl ▸ Nat.succ_pos n, hb, fun x t ht ⟨v, τ, b0, b1, b2⟩ => ?_⟩
  have hti : evtTime r i = time r (4 * (n + 1)) := (evtTime_of_getElem he).trans (by
    change 4 * r.1.ΔAC * ((n + 1 : Nat) : Time) = ((4 * (n + 1) : Nat) : Time) * r.1.ΔAC
    push_cast
    ring)
  rw [proposed_input hprop (hsl ▸ Nat.succ_pos n), hti]
  have hkey : r.2.key (it.beacon ep.genesisRoot (r.2.hash it) (r.2.ownKey (r.2.key k))).proposer = r.2.key k := r.2.key.apply_symm_apply _
  rw [hkey]
  exact tx_mem_mempool_of_ready ((sysOf_delivers_iff r.2 _ _).2 hs) (first := max t gst) ⟨v, τ, b0, b1.trans (le_max_left _ _), b2⟩ (le_max_right _ _) (by rcases max_cases t gst with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption) ⟨time_nonneg _, (time_mono (Nat.le_succ _)).trans hlast, hready⟩

/-- **The leaders of today's progress condition do this** in a synchronous run in which the votes of the payload committees go round. -/
theorem brings (hc : Clean r) {cap : Capability} (hcap : cap ≠ .final) {X : ℕ+} {gst start z W η : Time} {a : Nat} (hs : r.2.log.PSync r.2.point gst) (hg : gst ≤ time r (4 * a))
    (hled : LedOn (epbsLeaders ep) (epbsAdvert ep) r.2 cap X start z) (hst : start ≤ time r (4 * a)) (hz : z ≤ r.2.horizon)
    (passed : ∀ s ≥ a, time r (4 * s + 2) ≤ r.2.horizon → Passed (heardRun r (catchUp r) W η) (mail r) s) : Brings r (catchUp r) W η X a z := by
  intro s has hh
  have h4 : time r (4 * a) ≤ time r (4 * s) := time_mono (by omega)
  have el : time r (4 * s) + (((X : Nat) : Time)) * (4 * r.1.ΔAC) = time r (4 * (s + X)) := by unfold time; push_cast; ring
  have ep' : (epbsAdvert ep).progress cap X = ⟨Pattern.single, X, 1⟩ := by
    change (⟨if cap = .final then _ else _, X, 1⟩ : Recurrence) = _
    rw [ite_eq_right hcap]
  have hlen : ((epbsAdvert ep).progress cap X).len = X := by rw [ep']; simp [Recurrence.len, Pattern.single, Pattern.span]
  obtain ⟨n, h1, h2, h3⟩ := leaders_come hled hz (t := time r (4 * s)) (max_le (hst.trans h4) (time_nonneg _)) (by
    rw [hlen, el]
    exact (time_mono (Nat.le_succ _)).trans hh)
  have h2 : time r (4 * (n + 1)) ≤ time r (4 * (s + X)) := h2.trans_eq el
  have h5 := lt_of_time h1
  have h6 := lt_of_time (h2.trans_lt (time_lt (Nat.lt_succ_self _)))
  have h7 : time r (4 * s) + r.1.ΔAC < time r (4 * (n + 1)) := by
    have h7 : time r (4 * s + 1) < time r (4 * (n + 1)) := time_lt (by omega)
    rwa [time_add, Nat.cast_one, one_mul] at h7
  have hlast : time r (4 * (n + 1) + 1) ≤ r.2.horizon := (time_mono (by omega)).trans (hh.trans hz)
  obtain ⟨p, Q, a1, a2, k, B, a3, -, a4, a5, a6⟩ := leads_at (W := W) (η := η) hc hs (by linarith) hlast (h3 0 (by rw [ep']; exact List.mem_singleton_self 0)) (passed n (by omega) ((time_mono (by omega)).trans hlast))
  exact ⟨n, p, Q, by omega, by omega, a1, a2, fun x hx => ⟨k, B, a3, a4, a5, a6 x _ h7 hx⟩⟩

/-- **Transactions reach every ready user** within `4 X + 9` delays from time `t₀` on, after the delay in which a transaction spreads, if the output is live and leaders come. -/
theorem txLive (hc : Clean r) {W η : Time} {life g X a : Nat} (H : (display r).Live ((quick r).either (outcome r (catchUp r) W η)) life g) (B : Brings r (catchUp r) W η X a r.2.horizon)
    (settled : ∀ s ≥ a, time r (4 * s + 2) ≤ r.2.horizon → ((quick r).either (outcome r (catchUp r) W η)).Settled life g s) {t₀ : Time} (ha : time r (4 * a) ≤ t₀) :
    (reads r.2).TxLive (catchUp r) Output.confirmed t₀ (delays r.2 (4 * X + 9)) := by
  intro x t t' hx ht hz v hv
  have hx' := hc.exec
  have hΔ := r.1.ΔAC_pos
  change max t t₀ + r.1.ΔAC + ((4 * X + 9 : Nat) : Time) * r.1.ΔAC ≤ t' at ht
  change t' ≤ r.2.horizon at hz
  have hv : r.2.point.Ready (catchUp r) v t' := hv
  have h1 := le_max_left t t₀
  have h2 := le_max_right t t₀
  obtain ⟨s, h5, h6⟩ := first_slot (r := r) ((time_nonneg _).trans (ha.trans h2))
  have has : a ≤ s := by
    have := lt_of_time ((ha.trans (h2.trans h5)).trans_lt (time_lt (Nat.lt_succ_self _)))
    omega
  have hlow : time r (4 * (s + X) + 6) ≤ t' := by
    have e : time r (4 * (s + X) + 6) = time r (4 * s) + ((4 * X + 6 : Nat) : Time) * r.1.ΔAC := by rw [← time_add]; exact congrArg _ (by ring)
    rw [e]
    push_cast at ht ⊢
    linarith
  have h0 : 0 ≤ t' := (time_nonneg _).trans hlow
  obtain ⟨n, p, Q, h7, h8, h9, -, h10⟩ := B s has ((time_mono (by omega)).trans (hlow.trans hz))
  obtain ⟨u, τ, b0, b1, b2⟩ := hx
  obtain ⟨k, B, hB, hpos, hQ, hin⟩ := h10 x ⟨u, τ, b0, b1.trans (h1.trans h5), b2⟩
  obtain ⟨a1, a2⟩ := ready_reads hc h0 hz hv
  have a3 : s + X + 1 ≤ (display r).slot ((reads r.2).endCut t') := by
    have hT := lt_of_time (hlow.trans_lt (a2.symm.le.trans_lt (step_time hx' a1.1).2))
    change s + X + 1 ≤ slotAt _
    unfold slotAt
    omega
  have hshow := H n p Q (settled n (by omega) ((time_mono (by omega)).trans (hlow.trans hz))) h9 trivial v _ (by omega) a1 (settled _ (by omega) (slot_reached hc a1 (by omega)))
  rw [hQ] at hshow
  exact mem_read hc hB hpos ⟨h0, hz, hv⟩ ((shownRead hc v _ a1.1 a1.2.2.1).2 hshow) hin

end Consensus.Layers.Slots.EpbsRun
end

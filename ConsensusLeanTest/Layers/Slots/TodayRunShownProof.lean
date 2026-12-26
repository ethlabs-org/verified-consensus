module
public import ConsensusLeanTest.Layers.Slots.TodayRunShownHead
public import ConsensusLeanTest.Layers.Check.TodayCallsReads
public import ConsensusLeanTest.Layers.Slots.TodayRunShown
import ConsensusLeanTest.Layers.Combined.TodayCallsRecoveryProof
import ConsensusLeanTest.Layers.Slots.MapProof
import ConsensusLeanTest.Layers.Slots.TodayBlocks
import ConsensusLeanTest.Layers.Slots.TodayProof
import ConsensusLeanTest.Layers.Slots.TodayRunCalls
import ConsensusLeanTest.Layers.Slots.TodayRunEngine
import ConsensusLeanTest.Layers.Slots.TodayRunGood
import ConsensusLeanTest.Layers.Slots.TodayRunOutput
import ConsensusLeanTest.Layers.Slots.TodayRunRecoveryLiveProof
import ConsensusLeanTest.Layers.Slots.TodayRunRecoveryProof
import ConsensusLeanTest.Layers.Slots.TodayVoting
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Engine.ReadPoint
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # What users see once today's engine has recovered: the proof

The output is the common part of two blocks: the head, and the record, or the root if the record is
not in the tree (`shown_iff`). A user can ask in any state between two events (`Asks`), and gets the
head for the votes of some slot `j`.
Let the slots before `j` be good since the chain recovered in slot `a < j`. Then:

* **The head** extends all that everybody voted for in slot `j` (`Healed.head`).
* **The record that counts** extends all that the node confirmed when it counted slot `j - 1`
  (`Healed.kept`), and it is the root, or was confirmed itself in some slot before `j`
  (`Healed.source`).

So the output has what the nodes confirm. It is safe as soon as no record is from before slot `a`.
This is so once all nodes have confirmed a block that is newer than slot `a` (`Healed.voted`).

Slot `j` itself need not be good: the run may end before its count. It is enough that its votes have
arrived (`healthyOnTime`). -/

/-! ## A slot whose votes have arrived -/

namespace Consensus.Layers.Slots.World

variable {V M B : Type} {w : World V M B} [Fintype V] [DecidableEq V]

/-- **In a healthy run a slot is on time as soon as its votes have arrived**, also if the run ends
before the slot is counted. The counting is that of `healthyGood`. -/
theorem healthyOnTime {β βK : ℚ} {g : Time} (hβ : βK ≤ 1 / 2) (hb : w.back ≤ 0) (ha : 0 ≤ w.ahead)
    (hc : 0 ≤ w.catchUp) (hS : w.Sends) (hU : w.Unforged) (hV : w.Voting)
    (hsync : w.log.PSync w.point g) (hH : w.point.HealthyOn β g w.point.horizon)
    (hcomm : w.point.CommitteeHealthyOn w.watched βK (max g 0) w.point.horizon) {s : Nat}
    (hs : max g 0 + w.catchUp + 1 ≤ w.time s 0) (h2h : w.time s 2 ≤ w.point.horizon)
    (hK : (w.committee s).Nonempty) : w.OnTime s := by
  have hg0 : max g 0 ≤ w.time s 0 := by linarith
  refine onTime_of_prompt hS hU hV ha (prompt_of_psync hsync)
    (((le_max_left g 0).trans hg0).trans (w.time_mono s (Nat.zero_le 1))) (by linarith) h2h ?_
  have h02 := w.time_mono s (show 0 ≤ 2 by omega)
  have hl : w.point.lookAhead w.ahead (w.time s 2) ≤ w.point.horizon := min_le_right _ _
  have ho : w.others s ⊆ w.committee s ∩ w.point.faultyAt w.point.horizon := by
    unfold others
    simp only [hb, ite_true]
    intro v hv
    obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hv
    exact Finset.mem_inter.2 ⟨h2, w.point.faultyAt_mono hl h1⟩
  have hv : w.committee s \ w.point.faultyAt w.point.horizon ⊆ w.voters s := by
    intro v hv
    obtain ⟨hK', hF'⟩ := Finset.mem_sdiff.1 hv
    refine ready_subset hS h2h (Finset.mem_inter.2 ⟨?_, hK'⟩)
    have hr : (w.view s).Ready w.catchUp v (w.time s 2) := by
      refine ⟨fun hn => hF' (w.point.faultyAt_mono hl hn), fun u hu hu' => ?_⟩
      refine hH.2 v u ?_ (hu'.trans h2h)
        fun hn => hF' (w.point.faultyAt_mono (hu'.trans h2h) hn)
      have := le_max_right 0 (w.time s 2 - w.catchUp - 1)
      linarith
    simpa [EnvPoint.readyAt] using hr
  have hF : (((w.committee s ∩ w.point.faultyAt w.point.horizon).card : Nat) : ℚ) <
      βK * ((w.committee s).card : ℚ) := by
    rw [Finset.inter_comm]
    exact hcomm (w.time s 2) (hg0.trans h02) h2h hK
  have h2 : 2 * (w.committee s ∩ w.point.faultyAt w.point.horizon).card < (w.committee s).card := by
    have := mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg (α := ℚ) (w.committee s).card)
    have h : (2 : ℚ) * (w.committee s ∩ w.point.faultyAt w.point.horizon).card <
        (w.committee s).card := by linarith
    exact_mod_cast h
  have := Finset.card_sdiff_add_card_inter (w.committee s) (w.point.faultyAt w.point.horizon)
  have := Finset.card_le_card ho
  have := Finset.card_le_card hv
  omega

end Consensus.Layers.Slots.World

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Chain

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V}

/-- **A slot on time in the world is on time in the run**, if the run reaches the time when the
votes have arrived. -/
theorem onTimeRead [Ordered S rho hn] {c W η : Time} (hc : Clean S rho) {s : Nat}
    (hz : time E (4 * s + 2) ≤ rho.horizon) (h : (today S rho c W η).OnTime s) :
    (run S rho hn c W η).outcome.onTime s := by
  have reads : ∀ v ∈ (run S rho hn c W η).paper.up s 2, v ∈ (today S rho c W η).up s 2 ∧ _ :=
    fun v hv => by
      have hv := (upTo_eq c W η hc (s := s) (d := 2) hz).le
        (hv.resolve_right fun h => absurd h.1 (by decide))
      exact ⟨hv, reads_world hc (by omega) (by omega) hz hv⟩
  have hat : ∀ v, (run S rho hn c W η).at v (4 * s + 2) =
      (run S rho hn c W η).state v (4 * s + 2) := fun v => TodayCalls.at_id (by omega)
  refine ⟨fun x hx v hv => ?_, fun x hx v hv hr => ?_, ?_⟩
  · obtain ⟨h1, h2, -⟩ := reads v hv
    change (x, _) ∈ Layers.Node.by' (((run S rho hn c W η).at v (4 * s + 2)).votes s) (4 * s + 6)
    rw [hat]
    exact (h2 _ _).2 (h.arrive x hx v h1)
  · obtain ⟨h1, -, h2, h3⟩ := reads v hv
    change ((run S rho hn c W η).at v (4 * s + 2)).known.root ≤ _ at hr
    change _ ∈ ((run S rho hn c W η).at v (4 * s + 2)).known.chains
    rw [hat] at hr ⊢
    exact (h2 _).2 (h.block x hx v h1 (h3 _ hr))
  · change (↑((today S rho c W η).others s) : Set V).ncard <
      (↑((today S rho c W η).voters s) : Set V).ncard
    rw [Set.ncard_coe_finset, Set.ncard_coe_finset]
    exact h.majority

/-! ## A healed run -/

/-- **What holds in a healthy run from slot `a` on**, in which it has recovered. The nodes were up
since slot `g`. -/
structure Healed (S : Setup) (rho : Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ Fintype.card V) [Ordered S rho hn] (c W : Time) (g a : Nat) : Prop where
  clean : Clean S rho
  valid : (text S rho hn).Valid
  follows : (run S rho hn c W 0).Follows
  start : g ≤ a
  safe : (run S rho hn c W 0).outcome.Safe 1 a
  good : ∀ s ≥ a, time E (4 * s + 6) ≤ rho.horizon → (run S rho hn c W 0).outcome.good s
  onTime : ∀ s ≥ a, time E (4 * s + 2) ≤ rho.horizon → (run S rho hn c W 0).outcome.onTime s
  counts : ∀ s, (run S rho hn c W 0).outcome.Settled 1 a s →
    TodayCalls.CountsWell (run S rho hn c W 0) g s
  reads : ∀ s > a, (∀ i, a ≤ i → i < s → (run S rho hn c W 0).outcome.good i) →
    (run S rho hn c W 0).outcome.onTime s → TodayCalls.Reads (run S rho hn c W 0) g s
  up : ∀ v s d, g ≤ s → time E (4 * s + d) ≤ rho.horizon → rho.point.HonestAt v
    (time E (4 * s + d)) → v ∈ (run S rho hn c W 0).upTo s d
  calm : ∀ v k, (simTraceAt S rho hn).RestartAt (rho.ownKey v) k →
    (simTraceAt S rho hn).time k ≤ time E (4 * g)

/-- **A healthy run is healed in time.** -/
private theorem healed {A : ContractAssumptions S} {X : (goldilocksAdvert A).Idx} {gst W : Time}
    {s₀ : Nat} (hc : Clean S rho) (hW : 4 * E.ΔAC ≤ W) (h : LedRun S rho A X gst s₀) :
    ∃ _ : Ordered S rho hn, ∃ a, InTime S rho A X gst s₀ a ∧
      (healthyRun S rho hn A W).Recovered a ∧
        Healed S rho hn (delays rho (goldilocksAdvert A).params.catchUp) W s₀ a := by
  have hv : rho.ExecutionValid := ⟨hc.valid, hc.signed⟩
  have hΔ := E.ΔAC_pos
  obtain ⟨o, hV, hf, -⟩ := engineRuns (S := S) (rho := rho) (hn := hn)
    (delays rho (goldilocksAdvert A).params.catchUp) W 0 hc hW (.inl le_rfl)
  obtain ⟨H, a, hs, ha, hren⟩ := renews (hn := hn) hc hW h
  obtain ⟨h1, h2⟩ := fewOffend A gst W hc h.healthy
  have hrec := TodayCalls.recovers _ _ _ s₀ H a (params (E := E) S hn).two_le_k
    (params (E := E) S hn).two_le_c hV hf h2 members_in h1 hren
  obtain ⟨r1, r2⟩ := TodayCalls.recovers_reads (params (E := E) S hn).two_le_k
    (params (E := E) S hn).two_le_c hV hf h2 members_in h1 hren hrec.safe
  have hready : max gst 0 + ((19 : Nat) : Time) * E.ΔAC + 1 ≤ time E (4 * s₀) := h.ready
  have h19 : 0 ≤ ((19 : Nat) : Time) * E.ΔAC := Int.mul_nonneg (by norm_num) hΔ.le
  have hawake : ∀ v t, max gst 0 ≤ t → t ≤ rho.horizon → rho.point.HonestAt v t →
      E.awake v t = true := fun v t h1 h2 h3 => h.healthy.2.1.2 _ _ h1 h2 h3
  refine ⟨o, a, ha, hrec, ⟨hc, hV, hf, hs, hrec.safe, fun s hs' hz =>
    healthyGood A X gst W s₀ hc hW h s (hs.trans hs') hz, fun s hs' hz => ?_, r1, r2,
      fun v s d hs' hz hh => ?_, fun v k hk => ?_⟩⟩
  · refine onTimeRead hc hz (World.healthyOnTime (w := today S rho _ W 0)
      (β := (goldilocksAdvert A).params.β) (βK := (goldilocksAdvert A).params.βK) (g := gst)
      le_rfl le_rfl (by change 0 ≤ W; linarith) h19
      (todaySends V E S rho _ W 0 hc.valid hc.signed hc.digests (by linarith) (by
        push_cast
        linarith))
      (todayUnforged V E S rho _ W 0 hc.valid hc.signed hc.digests)
      (todayVoting V E S rho _ W 0 hc.valid hc.signed hc.digests) h.healthy.1 h.healthy.2.1 ?_
      (h.ready.trans (time_le (E := E) (by omega : 4 * s₀ ≤ 4 * s + 0))) hz ?_)
    · have := h.healthy.2.2.2
      rw [watched_eq] at this
      exact this
    · refine Finset.card_pos.1 ?_
      rw [← committee_size (hn := hn) _ _ _ hc s]
      exact committee_pos
  · refine (upTo_eq _ W 0 hc (s := s) (d := d) hz).ge ⟨hh, fun u h3 h4 => ?_⟩
    have h5 := time_le (E := E) (by omega : 4 * s₀ ≤ 4 * s + 0)
    exact hawake v u (by change time E (4 * s + 0) ≤ u at h3; linarith) (h4.trans hz)
      fun hf => hh (rho.point.faultyAt_mono h4 hf)
  · by_contra hlt
    obtain ⟨ℓ, hℓ, -⟩ := id hk
    obtain ⟨hh, -, hz⟩ := call_up S rho hn hv ⟨_, hℓ⟩
    exact no_restart hc hk (time_nonneg (4 * s₀)) (not_le.1 hlt) fun u h3 h4 =>
      hawake v u (by linarith) (h4.le.trans hz) fun hf => hh (rho.point.faultyAt_mono h4.le hf)

/-! ## The record -/

section Record

variable [Ordered S rho hn] {c W : Time} {v : V}

/-- **A node that is up counts the slot.** -/
private theorem counted (hc : Clean S rho) (hf : (run S rho hn c W 0).Follows) {s : Nat}
    (hu : v ∈ (run S rho hn c W 0).upTo s 6) :
    ∃ k ℓ, (simTraceAt S rho hn).CallAt (rho.ownKey v) k (.ac ℓ) ∧ ℓ.call = .tick ∧
      (simTraceAt S rho hn).time k = time E (4 * s + 6) ∧
        AC.joined (par E S hn) ((simTraceAt S rho hn).state (rho.ownKey v) k).ac
          ((simTraceAt S rho hn).time k) := by
  obtain ⟨h1, h2, h3⟩ := hu.1 (4 * s + 6) (by omega) le_rfl
  obtain ⟨k, ℓ, hℓ, hcall, ht⟩ := exists_tick (S := S) (hn := hn) hc h1 h2 h3
  refine ⟨k, ℓ, hℓ, hcall, ht, ?_⟩
  have hbef := fun {i} => before_of_lt_tick (j := i) hc hℓ hcall ht
  have h := agree_pre (c := c) (W := W) (η := 0) (v := v) hc (startAgrees S rho hn)
    (callsAgree S rho hn) (4 * s + 6) k (fun i hi hci => (hbef hci).2 hi)
    fun i hi hci hb => absurd ((hbef hci).1 hb) hi.not_gt
  refine (joined_iff ⟨h.seen.votes, h.seen.came, h.seen.since⟩ (s := s) (by
    rw [ht, slot_time S hn]
    omega) (by omega : (4 * s + 6) / 4 = s + 1)).1 ?_
  have := TodayCalls.up_joined hf (t := 4 * s + 5) (s := s) (d := 6) rfl (by omega) (by omega) hu
  unfold TodayCalls.Run.within TodayCalls.len at this
  rwa [List.take_length] at this

omit [Ordered S rho hn] in
/-- Between two counts the record stays. -/
private theorem record_eq (hc : Clean S rho) {y : Fin (Fintype.card V)} {k k' : Nat} (hk : k ≤ k')
    (h : ∀ j, k ≤ j → j < k' → ∀ s R, ¬ Counts S rho hn y j s R) :
    ((simTraceAt S rho hn).state y k').ac.latestConfirmed =
      ((simTraceAt S rho hn).state y k).ac.latestConfirmed := by
  induction k', hk using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [← ih fun i h1 h2 => h i h1 (h2.trans j.lt_succ_self)]
    exact (record_step hc y j).resolve_right fun ⟨s, R, h1, _⟩ => h j hj j.lt_succ_self s R h1

/-- **What the record extends counts**, if it is on one chain with the root. -/
private theorem le_kept {Φ : TFrame E S hn} {K : Framed.Known (Name S rho hn)}
    (hs : Sees S rho hn Φ K) {A : AC.ACState (par E S hn).n} {X : Name S rho hn}
    (hE : (⟨A.latestConfirmed⟩ : Name S rho hn) ∈ K.chains)
    (hX : X ≤ ⟨A.latestConfirmed⟩) (hr : OneChain X K.root) : X ≤ keptOf S rho hn A Φ := by
  rcases hr with hr | hr
  · exact hr.trans (root_le_kept hs A)
  obtain ⟨B, hB, e⟩ := (hs.chains _).1 ⟨hE, hr.trans hX⟩
  cases h : AC.lookup Φ A.latestConfirmed with
  | none => exact absurd ⟨B, hB, e⟩ (AC.lookup_eq_none h)
  | some D =>
    unfold keptOf
    rw [h]
    exact hX.trans_eq (Name.ext (AC.lookup_eq_some h).2.symm)

end Record

/-! ## What a user reads -/

/-- **What node `v` shows** at cut `k`, when its clock says `τ`. -/
noncomputable def tip (S : Setup) (rho : Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ Fintype.card V) (v : V) (k : Nat) (τ : Time) : Name S rho hn :=
  let n := (simTraceAt S rho hn).state (rho.ownKey v) k
  ⟨(AC.acConfirmed (par E S hn) n.ac n.fg.toFrame τ).root⟩

/-- After event `i` of the run this is today's output for the state of the node. -/
theorem tip_eq (hc : Clean S rho) {v : V} {i : Nat} (hi : i ≤ rho.events.length) (τ : Time) :
    tip S rho hn v (cutMap S rho hn i) τ =
      let n := (Simulation.stateAt S rho hn v i).node
      ⟨((goldilocksNode (params (E := E) S hn)).confirmed n.ac (Node.frame n) τ).root⟩ := by
  unfold tip
  rw [simTraceAt_state_all S rho hn hc.valid v i hi]
  rfl

/-- **A user asks node `v`** between two calls, at cut `k`, when the clock of the node says `τ`.
This is in slot `j`: from 2 delays after its start until its count. -/
structure Asks (S : Setup) (rho : Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ Fintype.card V) [Ordered S rho hn] (c W : Time) (v : V) (τ : Time) (t j k i : Nat) :
    Prop where
  low : time E t ≤ τ
  high : τ < time E (t + 1)
  slot : 4 * j + 2 ≤ t ∧ t ≤ 4 * j + 5
  honest : rho.point.HonestAt v τ
  reached : τ ≤ rho.horizon
  read : ReadAt (S := S) (rho := rho) (hn := hn) c W 0 v t k i

namespace Healed

variable [Ordered S rho hn] {c W : Time} {g a : Nat}

variable (H : Healed S rho hn c W g a) {v : V} {τ : Time} {t j k i : Nat}
  (R : Asks S rho hn c W v τ t j k i)
include H R

private theorem sees_at : Sees S rho hn
    ((simTraceAt S rho hn).state (rho.ownKey v) k).fg.toFrame
      ((run S rho hn c W 0).within v t i).known :=
  R.read.sees H.clean

/-- The node is up until the user asks. -/
private theorem up_at {s d : Nat} (hs : g ≤ s) (hd : 4 * s + d ≤ t) :
    v ∈ (run S rho hn c W 0).upTo s d := by
  have h := (time_le (E := E) hd).trans R.low
  exact H.up v s d hs (h.trans R.reached) fun hf => R.honest (rho.point.faultyAt_mono h hf)

private theorem settled_at {s : Nat} (hs : a ≤ s) (hj : s < j) :
    (run S rho hn c W 0).outcome.Settled 1 a s := by
  have := R.slot
  refine ⟨fun i h1 h2 => H.good i h1 (((time_le (by omega)).trans R.low).trans R.reached), hs,
    .inr (by omega)⟩

private theorem reads_at (hj : a < j) : TodayCalls.Reads (run S rho hn c W 0) g j :=
  H.reads j hj (fun i h1 h2 => (H.settled_at R (h1.trans le_rfl) h2).1 i h1 le_rfl)
    (H.onTime j hj.le (((time_le R.slot.1).trans R.low).trans R.reached))

omit R in
/-- The nodes do not restart. -/
private theorem calm_at (hj : a < j) {τ' : Nat} (h : 4 * j + 2 < τ') (u : V) :
    .restart ∉ (run S rho hn c W 0).calls u τ' := by
  intro h0
  obtain ⟨q, -, hq, hr⟩ := (mem_calls S rho hn).1 h0
  replace hr := restart_of_callsOf hq.1 hr
  have h1 := hq.2
  rw [ite_eq_left hr] at h1
  have h2 := H.start
  obtain ⟨m, rfl⟩ : ∃ m, τ' = m + 1 := ⟨τ' - 1, by omega⟩
  rw [time_step] at h1
  exact absurd (h1.1.trans_le (H.calm u q hr)) (not_lt.2 (time_le (by omega)))

/-- **What a node confirms later votes extend.** -/
private theorem follows_at (hj : a < j) {s : Nat} (hs : a ≤ s) (hsj : s < j) {u : V}
    {C : Name S rho hn} (hC : (run S rho hn c W 0).outcome.confirms u s C) :
    (run S rho hn c W 0).outcome.AllVoteFor j C := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  exact (H.safe s u C (H.settled_at R hs hsj) hC).1 m (by omega)
    (H.settled_at R (by omega) (by omega))

/-- **The head** extends all that everybody voted for. -/
private theorem head (hj : a < j) {C : Name S rho hn}
    (hC : (run S rho hn c W 0).outcome.AllVoteFor j C) :
    let n := (simTraceAt S rho hn).state (rho.ownKey v) k
    C ≤ headOf S rho hn n.ac n.fg.toFrame τ := by
  obtain ⟨t1, t2⟩ := R.slot
  have hg := H.start
  obtain rfl : j = slotAt t := by unfold slotAt; omega
  exact head_has H.clean H.valid R.low R.high (by omega) R.read (H.reads_at R hj)
    (H.up_at R (by omega) (by omega)) (fun τ h => H.calm_at hj h v)
    (locks_voted H.clean R.read (H.reads_at R hj) (H.up_at R (by omega) (by omega))
      fun i h1 h2 => H.up_at R h1 (by omega)) hC

omit H R in
/-- What the node knows at the end of an earlier step, it knows when the user asks. -/
private theorem grows_at {T : Nat} (hT : T ≤ t) :
    TodayCalls.Grows ((run S rho hn c W 0).state v T).known
      ((run S rho hn c W 0).within v t i).known :=
  ((TodayCalls.later_state (r := run S rho hn c W 0) v hT).1.trans hT
    (TodayCalls.later_within (r := run S rho hn c W 0) v t (Nat.zero_le i)).1).grows

/-- A later state is not of an earlier step. -/
private theorem step_le (hj : a < j) {τ' : Time} {t' j' k' i' : Nat} (hkk : k ≤ k')
    (R' : Asks S rho hn c W v τ' t' j' k' i') : t ≤ t' := by
  have := R.slot
  have := H.start
  obtain ⟨d, rfl⟩ : ∃ d, t = 4 * j + d := ⟨t - 4 * j, by omega⟩
  obtain ⟨h1, h2, h3⟩ := (H.up_at R (s := j) (d := d) (by omega) le_rfl).1 (4 * j + d) (by omega)
    le_rfl
  obtain ⟨q, ℓ, hℓ, hcall, ht⟩ := exists_tick (S := S) (hn := hn) H.clean h1 h2 h3
  exact (R'.read.ticks q ℓ _ hℓ hcall ht).1
    (((R.read.ticks q ℓ _ hℓ hcall ht).2 le_rfl).trans_le hkk)

/-- Until the next count the record that counts keeps what everybody voted for. -/
private theorem kept_later (hj : a < j) {τ' : Time} {t' k' i' : Nat} (hkk : k ≤ k')
    (R' : Asks S rho hn c W v τ' t' j k' i') {X : Name S rho hn}
    (hX : (run S rho hn c W 0).outcome.AllVoteFor j X)
    (h : let n := (simTraceAt S rho hn).state (rho.ownKey v) k
      X ≤ keptOf S rho hn n.ac n.fg.toFrame) :
    let n := (simTraceAt S rho hn).state (rho.ownKey v) k'
    X ≤ keptOf S rho hn n.ac n.fg.toFrame := by
  dsimp only at h ⊢
  obtain ⟨t1, t2⟩ := R.slot
  obtain ⟨t3, t4⟩ := R'.slot
  have htt := H.step_le R hj hkk R'
  have hg : TodayCalls.Grows ((run S rho hn c W 0).within v t i).known
      ((run S rho hn c W 0).within v t' i').known := by
    rcases htt.lt_or_eq with h1 | rfl
    · have h2 := (TodayCalls.later_within (r := run S rho hn c W 0) v t
        (Nat.le_add_right i (TodayCalls.len (run S rho hn c W 0) v t))).1
      rw [TodayCalls.within_len (Nat.le_add_left _ i)] at h2
      exact (h2.trans le_rfl ((TodayCalls.succ_view (r := run S rho hn c W 0) v t).later t)).grows
        |>.trans (grows_at h1)
    · refine (TodayCalls.later_within (r := run S rho hn c W 0) v t ?_).1.grows
      obtain ⟨l, hl⟩ := upToCut_prefix (S := S) (rho := rho) (hn := hn) (v := v) (T := t + 1) hkk
      rw [R.read.calls, R'.read.calls, hl, List.length_append]
      exact Nat.le_add_right _ _
  have hrec := record_eq H.clean (y := rho.ownKey v) hkk fun j₀ h1 h2 s B hB => by
    obtain ⟨ℓ, hℓ, hcall⟩ := hB.tick
    have h3 := mt (R.read.ticks j₀ ℓ _ hℓ hcall hB.time).2 h1.not_gt
    have h4 := (R'.read.ticks j₀ ℓ _ hℓ hcall hB.time).1 h2
    omega
  have hs := H.sees_at R
  have hs' := H.sees_at R'
  cases hl : AC.lookup ((simTraceAt S rho hn).state (rho.ownKey v) k).fg.toFrame
      ((simTraceAt S rho hn).state (rho.ownKey v) k).ac.latestConfirmed with
  | none =>
    unfold keptOf at h
    rw [hl] at h
    exact ((h.trans_eq hs.root.symm).trans hg.2).trans (root_le_kept hs' _)
  | some D =>
    unfold keptOf at h
    rw [hl] at h
    obtain ⟨hD, e⟩ := AC.lookup_eq_some hl
    have e : (⟨D.root⟩ : Name S rho hn) =
        ⟨((simTraceAt S rho hn).state (rho.ownKey v) k').ac.latestConfirmed⟩ :=
      Name.ext (e.trans hrec.symm)
    refine le_kept hs' ?_ (h.trans_eq e) ((H.reads_at R' hj).one _ _ hX
      ((H.reads_at R' hj).root v t' i' t4))
    rw [← e]
    exact hg.1 ((hs.chains _).2 ⟨D, hD, rfl⟩).1

/-- **The record that counts** has all that the node confirmed in the last count. -/
private theorem kept (hj : a < j) {X : Name S rho hn}
    (hX : (run S rho hn c W 0).outcome.confirms v (j - 1) X) :
    let n := (simTraceAt S rho hn).state (rho.ownKey v) k
    X ≤ keptOf S rho hn n.ac n.fg.toFrame := by
  intro n
  have hc := H.clean
  have hg := H.start
  obtain ⟨t1, t2⟩ := R.slot
  obtain ⟨q, rfl⟩ : ∃ q, j = q + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hX
  have hs := H.sees_at R
  have hset := H.settled_at R (s := q) (by omega) q.lt_succ_self
  have hone := (H.reads_at R hj).one _ _ (H.follows_at R hj (by omega) q.lt_succ_self hX)
    ((H.reads_at R hj).root v t i t2)
  have hup := H.up_at R (s := q) (d := 6) (by omega) (by omega)
  obtain ⟨k₀, ℓ, hℓ, hcall, ht, hjn⟩ := counted hc H.follows hup
  have hk : k₀ < k := (R.read.ticks k₀ ℓ _ hℓ hcall ht).2 (by omega)
  obtain ⟨-, hres, hkn, hconf⟩ := count_at (c := c) (W := W) (η := 0) hc hℓ hcall ht hjn
  have hgr := grows_at (S := S) (rho := rho) (hn := hn) (c := c) (W := W) (v := v) (i := i)
    (T := 4 * q + 6) (t := t) (by omega)
  rcases hX.2 with ⟨Rn, hRn, hXR, -⟩ | ⟨-, hle⟩
  swap
  · exact (hle.trans hgr.2).trans (root_le_kept hs _)
  obtain ⟨B, hG, rfl⟩ := Option.map_eq_some_iff.1 (hres.symm.trans hRn)
  -- no lock is against the result
  have hnv := (hconf B hG).1 (by
    rcases ((H.counts q hset).result v hup (fun i h1 h2 => H.up_at R h1 (by omega)) _ hRn).2 with
      ⟨R', hR', hle, hb⟩ | ⟨h0, -⟩
    · exact (Option.some.inj (hRn.symm.trans hR')) ▸ hb
    · exact absurd (h0.symm.trans hRn) nofun)
  have hct : Counts S rho hn (rho.ownKey v) k₀ q B := ⟨⟨ℓ, hℓ, hcall⟩, ht, hjn, hG, hnv⟩
  have hrec := record_eq hc (y := rho.ownKey v) hk fun j₀ h1 h2 s B' hB => by
    have h3 := simTraceAt_time_mono S rho hn hc.valid (Nat.le_of_lt h1)
    rw [ht, hB.time] at h3
    have h3 := time_lt (h3.trans_lt (time_lt_succ _))
    obtain ⟨ℓ', hℓ', hcall'⟩ := hB.tick
    have h4 := (R.read.ticks j₀ ℓ' _ hℓ' hcall' hB.time).1 h2
    obtain rfl : s = q := by omega
    have := tick_unique hc hℓ hcall hℓ' hcall' (ht.trans hB.time.symm)
    omega
  have hs₀ := sees hc (simTraceAt_time_nonneg S rho hn hc.valid k₀)
    (fun i hi => simTraceAt_time_mono S rho hn hc.valid hi.le)
    (simTraceAt_call_honest S rho hn hc.valid hℓ) hkn
  have hBt := (AC.deepest_mem hG).1.1
  obtain ⟨D, hD, e, hBD⟩ : ∃ D : TBlock E S hn,
      D ∈ ((simTraceAt S rho hn).state (rho.ownKey v) k₀).fg.toFrame.tree ∧
        D.root = n.ac.latestConfirmed ∧ (⟨B.root⟩ : Name S rho hn) ≤ ⟨D.root⟩ := by
    change ∃ D : TBlock E S hn, D ∈ _ ∧
      D.root = ((simTraceAt S rho hn).state (rho.ownKey v) k).ac.latestConfirmed ∧ _
    rw [hrec]
    rcases record_count hc hct with ⟨D, hD, e, h⟩ | e
    · exact ⟨D, hD, e, (hs₀.le B hBt D hD).2 h⟩
    · exact ⟨B, hBt, e.symm, le_rfl⟩
  have e : (⟨D.root⟩ : Name S rho hn) = ⟨n.ac.latestConfirmed⟩ := Name.ext e
  refine le_kept hs ?_ ((hXR.trans hBD).trans_eq e) hone
  rw [← e]
  exact hgr.1 ((hs₀.chains _).2 ⟨D, hD, rfl⟩).1

/-- **The record that counts is the root, or the node confirmed it.** -/
private theorem source :
    let n := (simTraceAt S rho hn).state (rho.ownKey v) k
    let m := (run S rho hn c W 0).within v t i
    keptOf S rho hn n.ac n.fg.toFrame ≤ m.known.root ∨
      ∃ s < j, (run S rho hn c W 0).outcome.confirms v s (keptOf S rho hn n.ac n.fg.toFrame) ∧
        keptOf S rho hn n.ac n.fg.toFrame ∈
          ((run S rho hn c W 0).state v (4 * s + 6)).known.chains := by
  intro n m
  have hs := H.sees_at R
  cases hl : AC.lookup n.fg.toFrame n.ac.latestConfirmed with
  | none =>
    unfold keptOf
    rw [hl]
    exact .inl hs.root.ge
  | some D =>
    unfold keptOf
    rw [hl]
    obtain ⟨-, e⟩ := AC.lookup_eq_some hl
    rcases recorded H.clean (rho.ownKey v) k with h | ⟨j₀, h1, s, B, hB, e'⟩
    · exact .inl ((Name.ext (e.trans h) : (⟨D.root⟩ : Name S rho hn) = ⊥).trans_le bot_le)
    have e : (⟨D.root⟩ : Name S rho hn) = ⟨B.root⟩ := Name.ext (e.trans e'.symm)
    have := R.slot
    obtain ⟨ℓ, hℓ, hcall⟩ := id hB.tick
    have h4 := (R.read.ticks j₀ ℓ _ hℓ hcall hB.time).1 h1
    obtain ⟨-, -, hkn, -⟩ := count_at (c := c) (W := W) (η := 0) H.clean hℓ hcall hB.time hB.joined
    refine .inr ⟨s, by omega, ?_⟩
    change _ ∧ (⟨D.root⟩ : Name S rho hn) ∈ _
    rw [e]
    exact ⟨e ▸ confirms_count H.clean hB,
      (hkn.chains _).2 ⟨B, (AC.deepest_mem hB.result).1.1.1, rfl⟩⟩

/-- What the output is made of. -/
private theorem tip_iff (C : Name S rho hn) :
    let n := (simTraceAt S rho hn).state (rho.ownKey v) k
    C ≤ tip S rho hn v k τ ↔
      C ≤ keptOf S rho hn n.ac n.fg.toFrame ∧ C ≤ headOf S rho hn n.ac n.fg.toFrame τ :=
  shown_iff (H.sees_at R) C

/-- **The output has what all votes extend** and the node confirmed in its last count. -/
private theorem shows (hj : a < j) {C : Name S rho hn}
    (hC : (run S rho hn c W 0).outcome.AllVoteFor j C)
    (h : (run S rho hn c W 0).outcome.confirms v (j - 1) C) : C ≤ tip S rho hn v k τ :=
  (H.tip_iff R C).2 ⟨H.kept R hj h, H.head R hj hC⟩

/-- **Everybody votes for what the node shows**, once the node has confirmed a block that is newer
than slot `a` in its last count: no record is older then. -/
private theorem voted (hj : a < j) {Q : Name S rho hn} (hQ : a < (text S rho hn).slot Q)
    (h : (run S rho hn c W 0).outcome.confirms v (j - 1) Q) :
    (run S rho hn c W 0).outcome.AllVoteFor j (tip S rho hn v k τ) := by
  have hle := ((H.tip_iff R _).1 le_rfl).1
  rcases H.source R with hr | ⟨s, hs, hc, hin⟩
  · exact fun y hy => (hle.trans hr).trans ((H.reads_at R hj).root v t i R.slot.2 y hy)
  rcases Nat.lt_or_ge s a with hsa | hsa
  · have hin := ((TodayCalls.fine (r := run S rho hn c W 0) v (4 * s + 6)).1.sane).below _ hin Q
      (H.kept R hj h)
    have := slot_le_of_has H.clean H.valid hin
    omega
  · exact fun y hy => hle.trans (H.follows_at R hj hsa hs hc y hy)

omit R in
/-- What a node shows in one slot, every node shows in a later one. -/
private theorem later (hj : a < j) (hC : (run S rho hn c W 0).outcome.AllVoteFor j
    (tip S rho hn v k τ)) {u : V} {τ' : Time} {t' j' k' i' : Nat} (hjj : j < j')
    (R' : Asks S rho hn c W u τ' t' j' k' i') : tip S rho hn v k τ ≤ tip S rho hn u k' τ' := by
  have hg := H.start
  obtain ⟨m, rfl⟩ : ∃ m, j' = m + 1 := ⟨j' - 1, by omega⟩
  have up : ∀ s, a ≤ s → s ≤ m → u ∈ (run S rho hn c W 0).outcome.awake s := fun s h1 h2 =>
    H.up_at R' (by omega) (by have := R'.slot; omega)
  have hconf := (H.counts j (H.settled_at R' hj.le hjj)).all _ hC u (up j hj.le (by omega))
  refine H.shows R' (by omega) (H.follows_at R' (by omega) hj.le hjj hconf) ?_
  rw [Nat.add_sub_cancel]
  rcases (Nat.lt_succ_iff.1 hjj).lt_or_eq with h | rfl
  · exact (H.safe j u _ (H.settled_at R' hj.le hjj) hconf).2.1 m h
      (H.settled_at R' (by omega) m.lt_succ_self) u (up m (by omega) le_rfl)
  · exact hconf

omit R in
/-- **From the count of slot `p` on, everybody votes for what a node shows**, if every node has then
confirmed a block that is newer than slot `a`. -/
theorem settled {p : Nat} (hp : a < p) {Q : Name S rho hn}
    (hQ : a < (text S rho hn).slot Q)
    (h : ∀ n ≥ p, time E (4 * n + 6) ≤ rho.horizon → ∀ v ∈ (run S rho hn c W 0).outcome.awake n,
      (run S rho hn c W 0).outcome.confirms v n Q)
    (R : Asks S rho hn c W v τ t j k i) (hj : p < j) :
    (run S rho hn c W 0).outcome.AllVoteFor j (tip S rho hn v k τ) := by
  have := H.start
  have := R.slot
  exact H.voted R (by omega) hQ (h _ (by omega) (((time_le (by omega)).trans R.low).trans R.reached)
    v (H.up_at R (by omega) (by omega)))

omit R in
/-- **Two outputs are on one chain** if everybody votes for them. -/
theorem compatible (hj : a < j) (hC : (run S rho hn c W 0).outcome.AllVoteFor j
    (tip S rho hn v k τ)) (R : Asks S rho hn c W v τ t j k i) {u : V} {τ' : Time}
    {t' j' k' i' : Nat} (hj' : a < j') (hC' : (run S rho hn c W 0).outcome.AllVoteFor j'
      (tip S rho hn u k' τ')) (R' : Asks S rho hn c W u τ' t' j' k' i') :
    OneChain (tip S rho hn v k τ) (tip S rho hn u k' τ') := by
  rcases Nat.lt_trichotomy j j' with h | rfl | h
  · exact .inl (H.later hj hC h R')
  · exact (H.reads_at R hj).one _ _ hC hC'
  · exact .inr (H.later hj' hC' h R)

/-- **The output of a node only grows.** -/
theorem grows (hj : a < j) (hC : (run S rho hn c W 0).outcome.AllVoteFor j
    (tip S rho hn v k τ)) {τ' : Time} {t' j' k' i' : Nat} (hkk : k ≤ k')
    (R' : Asks S rho hn c W v τ' t' j' k' i') : tip S rho hn v k τ ≤ tip S rho hn v k' τ' := by
  have := H.step_le R hj hkk R'
  have := R.slot
  have := R'.slot
  rcases (by omega : j ≤ j').lt_or_eq with h | rfl
  · exact H.later hj hC h R'
  · exact (H.tip_iff R' _).2 ⟨H.kept_later R hj hkk R' hC ((H.tip_iff R _).1 le_rfl).1,
      H.head R' hj hC⟩

omit R in
/-- **A user can ask at any time**, and then gets what the node shows at the end of this time. -/
private theorem asks {m : Nat} (hm : g ≤ m) (hτ : time E (4 * m + 2) ≤ τ) (hz : τ ≤ rho.horizon)
    (hh : rho.point.HonestAt v τ) :
    ∃ t j i, m ≤ j ∧ shown S rho hn v τ =
      tip S rho hn v (cutMap S rho hn ((Consensus.reads rho).endCut τ)) τ ∧
        Asks S rho hn c W v τ t j (cutMap S rho hn ((Consensus.reads rho).endCut τ)) i := by
  have hc := H.clean
  obtain ⟨T, hT⟩ := exists_within (E := E) ((time_nonneg _).trans hτ)
  have hm2 := time_lt (hτ.trans_lt hT.2)
  obtain ⟨T, rfl⟩ : ∃ t, T = t + 1 := ⟨T - 1, by omega⟩
  have hlow : time E T ≤ τ := time_step (E := E) T ▸ hT.1
  have h0 := (time_nonneg (E := E) T).trans hlow
  have hI : (Consensus.reads rho).endCut τ ≤ rho.events.length := Nat.findGreatest_le _
  have haf : ∀ j ≥ cutMap S rho hn ((Consensus.reads rho).endCut τ),
      (simTraceAt S rho hn).IsCall (rho.ownKey v) j → τ < (simTraceAt S rho hn).time j := by
    rintro j hj ⟨l, hl⟩
    by_contra h
    exact absurd (lt_cutMap_endCut S rho hn (by rw [← simTraceAt_eq, hl.2]; exact nofun)
      (not_lt.1 h)) (not_lt.2 hj)
  obtain ⟨d, hd⟩ : ∃ d, T = 4 * m + d := ⟨T - 4 * m, by omega⟩
  obtain ⟨u1, u2, u3⟩ := (H.up v m d hm (hd ▸ hlow.trans hz) (hd ▸ fun hf =>
    hh (rho.point.faultyAt_mono hlow hf))).1 (4 * m + d) (by omega) le_rfl
  rw [← hd] at u1 u2 u3
  obtain ⟨t, i, ht, hR⟩ := readAt (hn := hn) hc c W 0 (v := v) hlow hT.2 hh hz u2 (fun q hq e => by
      have h1 := H.calm v q hq
      rw [e] at h1
      have := time_lt (h1.trans_lt (time_lt_succ _))
      omega)
    (fun j hj => (time_le_of_lt_cutMap S rho hn hc.valid hI hj).trans (cutTime_endCut_le S rho h0))
    (fun j hj hcj => (haf j hj hcj).le)
    (Goldilocks.Obligations.Growing.cutMap_boundary S rho hn _ _) (by omega)
  -- the node has ticked
  obtain rfl : t = T := ht.resolve_right fun ⟨h1, h2⟩ => by
    obtain ⟨q, ℓ, hℓ, hcall, hq⟩ := exists_tick (S := S) (hn := hn) hc u1 u2 u3
    have h3 := mt (hR.ticks q ℓ _ hℓ hcall hq).1 (by omega)
    exact absurd (haf q (not_lt.1 h3) ⟨_, hℓ⟩) (not_lt.2 (hq.trans h2.symm).le)
  refine ⟨t, (t - 2) / 4, i, by omega, ?_, hlow, hT.2, by omega, hh, hz, hR⟩
  unfold shown
  rw [today_stateAt, tip_eq hc hI]

omit R in
/-- **The output is safe** once every node has confirmed a block that is newer than slot `a`. -/
theorem shownSafe {p : Nat} (hp : a < p) {Q : Name S rho hn} (hQ : a < (text S rho hn).slot Q)
    (h : ∀ n ≥ p, time E (4 * n + 6) ≤ rho.horizon → ∀ v ∈ (run S rho hn c W 0).outcome.awake n,
      (run S rho hn c W 0).outcome.confirms v n Q) : ShownSafe S rho hn (time E (4 * p + 6)) := by
  have hg := H.start
  constructor
  · intro u v τ τ' h1 h2 h3 h4 h5 h6
    obtain ⟨t, j, i, hj, e, R⟩ := H.asks (m := p + 1) (by omega) h1 h3 h5
    obtain ⟨t', j', i', hj', e', R'⟩ := H.asks (m := p + 1) (by omega) h2 h4 h6
    rw [e, e']
    exact H.compatible (by omega) (H.settled hp hQ h R hj) R (by omega)
      (H.settled hp hQ h R' hj') R'
  · intro v τ τ' h1 h2 h3 h4
    have hh : rho.point.HonestAt v τ := fun hf => h4 (rho.point.faultyAt_mono h2 hf)
    obtain ⟨t, j, i, hj, e, R⟩ := H.asks (m := p + 1) (by omega) h1 (h2.trans h3) hh
    obtain ⟨t', j', i', hj', e', R'⟩ := H.asks (m := p + 1) (by omega) (h1.trans h2) h3 h4
    rw [e, e']
    exact H.grows R (by omega) (H.settled hp hQ h R hj)
      (cutMap_mono S rho hn (show (Consensus.reads rho).endCut τ ≤ (Consensus.reads rho).endCut τ'
        from Nat.findGreatest_mono_left (fun _ h => le_trans h h2) _)) R'
  · intro u v τ τ' h1 h2 h3 h4 h5
    have h6 : τ ≤ τ' := by
      have := E.ΔAC_pos
      linarith
    obtain ⟨t, j, i, hj, e, R⟩ := H.asks (m := p + 1) (by omega) h1 (h6.trans h3) h4
    obtain ⟨t', j', i', hj', e', R'⟩ := H.asks (m := p + 1) (by omega) (h1.trans h6) h3 h5
    have htt : time E (t + 4) < time E (t' + 1) := by
      have e : time E (t + 4) = time E t + 4 * E.ΔAC := by
        unfold time
        push_cast
        ring
      have := R.low
      have := R'.high
      linarith
    have := time_lt htt
    have := R.slot
    have := R'.slot
    rw [e, e']
    exact H.later (by omega) (H.settled hp hQ h R hj) (by omega) R'

end Healed

/-! ## The two claims -/

/-- **By the heal point every node has confirmed a new block**, from the count of some slot `p`
on. -/
theorem settles {A : ContractAssumptions S} {X : (goldilocksAdvert A).Idx} {gst : Time} {s₀ : Nat}
    (hc : Clean S rho) (h : LedRun S rho A X gst s₀) :
    ∃ _ : Ordered S rho hn, ∃ a p,
      4 * p ≤ 4 * s₀ + 32 * S.k + 44 * (X.1 : Nat) + 24 * S.δt + 5 * A.signGap + 50 ∧
        time E (4 * p + 7) ≤ healFrom (goldilocksAdvert A) rho .available X gst ∧ a < p ∧
          Healed S rho hn (delays rho (goldilocksAdvert A).params.catchUp) (4 * E.ΔAC) s₀ a ∧
            ∃ Q, a < (text S rho hn).slot Q ∧ ∀ n ≥ p, time E (4 * n + 6) ≤ rho.horizon →
              ∀ v ∈ (healthyRun S rho hn A (4 * E.ΔAC)).outcome.awake n,
                (healthyRun S rho hn A (4 * E.ΔAC)).outcome.confirms v n Q := by
  obtain ⟨o, a, ha, hrec, H⟩ := healed (hn := hn) hc (W := 4 * E.ΔAC) le_rfl h
  -- the slots up to `a + X` are over by the heal point
  have h0 := ha.1
  have hheal : time E (4 * (a + (X.1 : Nat)) + 7) ≤
      healFrom (goldilocksAdvert A) rho .available X gst :=
    (time_le (by omega)).trans (by_heal h le_rfl)
  obtain ⟨Q, h1, h2, -, h3⟩ := new_block hc le_rfl h h.led h.reached H.start hrec H.good
    (s := a) le_rfl ((time_le (by omega)).trans hheal)
    ((time_le (by omega)).trans (hheal.trans h.reached))
  exact ⟨o, a, (text S rho hn).slot Q, by omega, (time_le (by omega)).trans hheal, h1, H, Q, h1, h3⟩

/-- **What users see is safe by the heal point.** -/
theorem engineShownSafe : EngineShownSafe S rho hn := by
  intro A X gst s₀ hc h
  obtain ⟨o, a, p, h1, h2, h3, H, Q, h4, h5⟩ := settles (hn := hn) hc h
  exact ⟨o, p, h1, (time_le (by omega)).trans h2, H.shownSafe h3 h4 h5⟩

/-- **Users see their transactions within a bounded time.** -/
theorem engineShownLive : EngineShownLive S rho hn := by
  intro A X gst s₀ hc h hled
  obtain ⟨o, a, ha, hrec, H⟩ := healed (hn := hn) hc (W := 4 * E.ΔAC) le_rfl h
  refine ⟨o, a, ha, fun s hs v τ h1 h2 h3 x hx => ?_⟩
  obtain ⟨b, h4, h5, h6, h7⟩ := new_block hc le_rfl h hled le_rfl H.start hrec H.good hs
    ((time_le (by omega)).trans (h1.trans h2)) ((time_le (by omega)).trans (h1.trans h2))
  have hg := H.start
  obtain ⟨t, j, i, hj, e, R⟩ := H.asks (m := s + (X.1 : Nat) + 1) (by omega) h1 h2 h3
  have hsl := R.slot
  have hconf := h7 (j - 1) (by omega) (((time_le (by omega)).trans R.low).trans h2) v
    (H.up_at R (by omega) (by omega))
  have hb := H.shows R (by omega) (H.follows_at R (by omega) (by omega) (by omega) hconf) hconf
  obtain ⟨a', B, h8, h9, h10⟩ := h6 x hx
  exact ⟨a', B, (show (a' : Name S rho hn) ≤ b from h8).trans (hb.trans_eq e.symm), h9, h10⟩

end Consensus.Layers.Slots.TodayRun

set_option linter.style.whitespace false
set_option linter.style.longLine false

/-- info: 'Consensus.Layers.Slots.TodayRun.engineShownSafe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.engineShownSafe

/-- info: 'Consensus.Layers.Slots.TodayRun.engineShownLive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.engineShownLive
end

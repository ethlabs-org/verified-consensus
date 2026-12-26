module
public import ConsensusLeanTest.Layers.Slots.TodayRunOrder
public import ConsensusLeanTest.Layers.Slots.TodayRunReads
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.TryVote
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Tick
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Events
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Groups
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Schedule
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Trace
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Cuts
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.HandlerCuts
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Groups
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Handlers

public section

/-! # The steps of a run, cut by cut

`Agree` holds before each tick (`agree_pre`), and at each cut within a step (`agree_within`), if the
nodes start alike and each call keeps them in agreement.

* `Before` orders the cuts of a node by its ticks: restarts at the time of a tick come before it,
  and all else at this time after it. By `inStep_iff`, `InStep` says that a cut lies between two
  ticks.
* `upToCut` lists the calls of a step up to a cut, and `step_eq` says that these are the calls that
  the run gives the node. A block that a node makes itself is there the first call of the step, and
  in the trace it comes after the tick and the proposal. These give no calls then, so the lists are
  the same.
* `beforeAct` is the state of a node here before it acts at the end of a step. -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Goldilocks.AC

/-- A block that a node makes comes right after the tick and the proposal, when a slot starts. -/
private theorem own_start {P : Goldilocks.Params} {A : NodeAC P} {proposer : Nat → Fin P.n}
    {dg : Digest (List (FG.Att P.n)) A.Payload} {H : Set (Fin P.n)} {sg : A.Msg → Fin P.n}
    {tr : RunTrace A} {ini : Fin P.n → A.State} {y : Fin P.n} {k : Nat} {B : A.Blk}
    (h : Goldilocks.Node.LocalRun proposer dg H sg tr ini) (hy : y ∈ H)
    (hB : tr.CallAt y k (.fg (.block B true))) (hp : tr.pos k ≠ 0) :
    ∃ j ℓ ℓ', k = j + 2 ∧ tr.time j = tr.time k ∧ tr.CallAt y j (.ac ℓ) ∧ ℓ.call = .tick ∧
      tr.CallAt y (j + 1) (.ac ℓ') ∧ ℓ'.call = .proposal ∧ ℓ'.emits = [] ∧
      tr.time k = P.slotTime (P.slotOf (tr.time k)) := by
  rcases Compose.blockCall_cases h hy hB with hg | ⟨j, x, f, rfl, hg, hpr, -⟩
  · exact absurd (hg.2.1 0 (List.length_pos_of_ne_nil hg.1)).2.2.2.1 hp
  obtain ⟨ℓ, hℓc, hℓ, he⟩ := Compose.tick_first_cut proposer dg y hg
  have h1 := (Compose.group_cut hg
    (Compose.onTick_getElem_one_of_proposes proposer dg y _ _ x f hpr)).1
  exact ⟨j, ℓ, _, rfl, he, hℓ, hℓc, h1, rfl, rfl, hpr.2.1⟩

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} {on : Bool}

/-! ## The order of the cuts of a node -/

section Order

variable {y : Fin (Fintype.card V)} {v : V} {T i j k : Nat}

/-- The cut comes before the tick at the end of step `T`. -/
@[expose] def Before (S : Setup) (rho : Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (y : Fin (Fintype.card V)) (T j : Nat) : Prop :=
  (simTraceAt S rho hn).time j < time E T ∨
    (simTraceAt S rho hn).time j = time E T ∧ (simTraceAt S rho hn).RestartAt y j

theorem Before.of_lt (hc : Clean S rho on) (h : Before S rho hn y T j)
    (hi : (simTraceAt S rho hn).IsCall y i) (hij : i < j) : Before S rho hn y T i := by
  have hle := simTraceAt_time_mono S rho hn hc.valid hij.le
  rcases h with h | ⟨h, hr⟩
  · exact .inl (hle.trans_lt h)
  rcases (hle.trans_eq h).lt_or_eq with h' | h'
  · exact .inl h'
  · obtain ⟨ℓ, hℓ, -⟩ := id hr
    exact .inr ⟨h', restart_before (simTraceAt_goldilocksRun S rho hn ⟨hc.valid, hc.signed⟩)
      (simTraceAt_call_honest S rho hn hc.valid hℓ) hr hi (h'.trans h.symm) hij⟩

omit [Fintype V] [DecidableEq V] in
theorem time_lt_succ (T : Nat) : time E T < time E (T + 1) := by
  have := time_step (E := E) T
  linarith [E.ΔAC_pos]

private theorem Before.succ (h : Before S rho hn y T j) : Before S rho hn y (T + 1) j :=
  .inl (h.elim (fun h => h.trans (time_lt_succ T)) fun h => h.1.trans_lt (time_lt_succ T))

/-- The cuts of step `T + 1` are those between two ticks. -/
theorem inStep_iff (hj : (simTraceAt S rho hn).node j = rho.ownKey v) :
    InStep S rho hn v (T + 1) j ↔ ¬ Before S rho hn (rho.ownKey v) T j ∧
      Before S rho hn (rho.ownKey v) (T + 1) j := by
  unfold InStep Before
  dsimp only
  rw [time_step, and_iff_right hj]
  split_ifs with hr
  · constructor
    · exact fun ⟨h1, h2⟩ => ⟨fun h => h.elim h1.not_gt fun h => h1.ne' h.1,
        h2.lt_or_eq.imp id fun h => ⟨h, hr⟩⟩
    · rintro ⟨h1, h2⟩
      push Not at h1
      exact ⟨h1.1.lt_of_ne fun h => h1.2 h.symm hr, h2.elim le_of_lt fun h => h.1.le⟩
  · constructor
    · exact fun ⟨h1, h2⟩ => ⟨fun h => h.elim h1.not_gt fun h => hr h.2, .inl h2⟩
    · rintro ⟨h1, h2⟩
      push Not at h1
      exact ⟨h1.1, h2.resolve_right fun h => hr h.2⟩

/-- **At each tick time at which a node is up it ticks**, after all that came before. -/
theorem exists_tick (hc : Clean S rho on) (hu : rho.point.HonestAt v (time E T))
    (ha : E.awake v (time E T) = true) (hh : time E T ≤ rho.horizon) :
    ∃ j ℓ, (simTraceAt S rho hn).CallAt (rho.ownKey v) j (.ac ℓ) ∧ ℓ.call = .tick ∧
      (simTraceAt S rho hn).time j = time E T := by
  have hkey : rho.key (rho.ownKey v) = v := rho.key.apply_symm_apply v
  obtain ⟨j, x, f, hg⟩ := simTraceAt_tick_of_awake S rho hn hc.valid
    (honest_key S rho hu) (time_nonneg T) ⟨(T : Int), mul_comm _ _⟩
    ((simTraceAt_awake_bounds S rho hn _ _).2 ⟨hkey.symm ▸ ha, time_nonneg T, hh⟩)
  obtain ⟨ℓ, h1, h2, h3⟩ := Compose.tick_first_cut _ _ _ hg
  exact ⟨j, ℓ, h2, h1, h3⟩

variable {ℓ : ACLabel (goldilocksNode (params (E := E) S hn))}

theorem before_of_lt_tick (hc : Clean S rho on)
    (hℓ : (simTraceAt S rho hn).CallAt y k (.ac ℓ)) (ht : ℓ.call = .tick)
    (hT : (simTraceAt S rho hn).time k = time E T) (hj : (simTraceAt S rho hn).IsCall y j) :
    Before S rho hn y T j ↔ j < k := by
  have hrun := simTraceAt_goldilocksRun S rho hn ⟨hc.valid, hc.signed⟩
  constructor
  · intro h
    by_contra hkj
    have hle := simTraceAt_time_mono S rho hn hc.valid (not_lt.1 hkj)
    rcases h with h | ⟨h, hr⟩
    · exact absurd (hT ▸ hle) (not_le.2 h)
    have hr' : (simTraceAt S rho hn).RestartAt y k := by
      rcases (not_lt.1 hkj).lt_or_eq with hlt | rfl
      · obtain ⟨ℓ', hℓ', -⟩ := id hr
        exact restart_before hrun (simTraceAt_call_honest S rho hn hc.valid hℓ') hr ⟨_, hℓ⟩
          (hT.trans h.symm) hlt
      · exact hr
    obtain ⟨ℓ', hℓ', hr'⟩ := hr'
    cases Option.some.inj (hℓ.2.symm.trans hℓ'.2)
    exact absurd (ht.symm.trans hr') nofun
  · intro h
    rcases ((simTraceAt_time_mono S rho hn hc.valid h.le).trans_eq hT).lt_or_eq with h' | h'
    · exact .inl h'
    · exact .inr ⟨h', restart_of_tick hc hℓ ht h hj (h'.trans hT.symm)⟩

/-- There is a first cut after all that comes before a tick. -/
private theorem exists_boundary (hc : Clean S rho on) (T : Nat) {b : Nat}
    (hb : ∀ j, b ≤ j → (simTraceAt S rho hn).IsCall y j → ¬ Before S rho hn y T j) :
    ∃ a ≤ b, (∀ j < a, (simTraceAt S rho hn).IsCall y j → Before S rho hn y T j) ∧
      ∀ j, a ≤ j → (simTraceAt S rho hn).IsCall y j → ¬ Before S rho hn y T j := by
  classical
  have hex : ∃ a, ∀ j, a ≤ j → (simTraceAt S rho hn).IsCall y j → ¬ Before S rho hn y T j :=
    ⟨b, hb⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hb, fun j hj hcj => ?_, Nat.find_spec hex⟩
  obtain ⟨i, hi, hci, hbi⟩ : ∃ i, j ≤ i ∧ (simTraceAt S rho hn).IsCall y i ∧
      Before S rho hn y T i := by
    have := Nat.find_min hex hj
    push Not at this
    exact this
  rcases hi.lt_or_eq with hlt | rfl
  · exact hbi.of_lt hc hcj hlt
  · exact hbi

end Order

/-! ## The calls of a step, cut by cut -/

section Step

variable [Ordered S rho hn] {c W η : Time} {v : V} {T k : Nat}

/-- Two states of today's node with the same votes, blocks and locks agree with the same nodes. -/
theorem Agree.congr {n n' : NodeState (goldilocksNode (params (E := E) S hn))}
    {m : TodayCalls.State (protocol S rho hn c W η on)} (h : Agree c W η n T m) (e1 : n'.fg = n.fg)
    (e2 : n'.ac = n.ac) : Agree c W η n' T m := by
  obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, ⟨c1, c2, c3, c4⟩⟩ := h
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  all_goals try first | rw [e1] | rw [e2]
  all_goals assumption

/-- Later, fewer locks and results matter. -/
private theorem SameLocks.later {n : NodeState (goldilocksNode (params (E := E) S hn))}
    {m : TodayCalls.State (protocol S rho hn c W η on)} {T' : Nat} (h : SameLocks c W η n T m)
    (h1 : (T - 1) / 4 ≤ (T' - 1) / 4) (h2 : (T - 2) / 4 ≤ (T' - 2) / 4) :
    SameLocks c W η n T' m :=
  ⟨fun i L a b => h.fast i L a (h1.trans b), fun i l C a b d => h.slow i l C a b (h1.trans d),
    h.passed, fun i a => h.results i (h2.trans a)⟩

theorem Agree.later {n : NodeState (goldilocksNode (params (E := E) S hn))}
    {m : TodayCalls.State (protocol S rho hn c W η on)} {T' : Nat} (h : Agree c W η n T m)
    (h1 : (T - 1) / 4 ≤ (T' - 1) / 4) (h2 : (T - 2) / 4 ≤ (T' - 2) / 4) : Agree c W η n T' m :=
  ⟨h.known, h.seen, h.locks.later h1 h2⟩

variable (S rho hn) in
/-- The calls of a cut, with the block that it accepts also if this is the node's own. -/
@[expose] noncomputable def took (k : Nat) : List (TodayCalls.Call V (Name S rho hn)) :=
  match (simTraceAt S rho hn).label k with
  | some (.fg (.block B true)) => [.block ⟨B.root⟩]
  | _ => callsOf S rho hn k

omit [Ordered S rho hn] in
theorem took_accept {B : Blk (params (E := E) S hn)}
    (h : (simTraceAt S rho hn).label k = some (.fg (.block B true))) :
    took S rho hn k = [.block ⟨B.root⟩] := by
  unfold took
  rw [h]

omit [Ordered S rho hn] in
theorem took_other
    (h : ∀ B, (simTraceAt S rho hn).label k ≠ some (.fg (.block B true))) :
    took S rho hn k = callsOf S rho hn k := by
  unfold took
  split
  · next B hB => exact absurd hB (h B)
  · rfl

open Classical in
variable (S rho hn) in
/-- The calls of step `T` in the cuts before `k`. -/
@[expose] noncomputable def upToCut (v : V) (T k : Nat) :
    List (TodayCalls.Call V (Name S rho hn)) :=
  ((List.range k).filter (InStep S rho hn v T)).flatMap (took S rho hn)

omit [Ordered S rho hn] in
theorem upToCut_in (h : InStep S rho hn v T k) :
    upToCut S rho hn v T (k + 1) = upToCut S rho hn v T k ++ took S rho hn k := by
  classical
  unfold upToCut
  rw [List.range_succ, List.filter_append, List.flatMap_append]
  congr 1
  simp [h]

omit [Ordered S rho hn] in
theorem upToCut_out (h : ¬ InStep S rho hn v T k) :
    upToCut S rho hn v T (k + 1) = upToCut S rho hn v T k := by
  classical
  unfold upToCut
  rw [List.range_succ, List.filter_append, List.flatMap_append]
  simp [h]

omit [Ordered S rho hn] in
private theorem took_none (h : (simTraceAt S rho hn).label k = none) : took S rho hn k = [] := by
  unfold took callsOf
  rw [h]

omit [Ordered S rho hn] in
/-- Cuts outside the step do not matter. -/
theorem upToCut_eq {a b : Nat} (hab : a ≤ b)
    (h : ∀ j, a ≤ j → j < b → (simTraceAt S rho hn).IsCall (rho.ownKey v) j →
      ¬ InStep S rho hn v T j) : upToCut S rho hn v T b = upToCut S rho hn v T a := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hb ih =>
    rw [← ih fun j h1 h2 => h j h1 (h2.trans b.lt_succ_self)]
    by_cases hi : InStep S rho hn v T b
    · rw [upToCut_in hi, took_none, List.append_nil]
      by_contra hl
      obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 hl
      exact h b hb b.lt_succ_self ⟨l, hi.1, hl⟩ hi
    · exact upToCut_out hi

/-- A node has nothing between a block that it accepts and the call of its chain part. -/
@[expose] def Between (S : Setup) (rho : Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ Fintype.card V) (y : Fin (Fintype.card V)) (k : Nat) : Prop :=
  ∃ j B, k = j + 1 ∧ (simTraceAt S rho hn).AcceptAt y j B

omit [Ordered S rho hn] in
theorem between_of_block (hc : Clean S rho on) {y : Fin (Fintype.card V)}
    {ℓ : ACLabel (goldilocksNode (params (E := E) S hn))}
    (hℓ : (simTraceAt S rho hn).CallAt y k (.ac ℓ)) {B : Blk (params (E := E) S hn)}
    (hB : ℓ.call = .block B) : Between S rho hn y k := by
  have h0 := simTraceAt_time_nonneg S rho hn hc.valid k
  have hrun := ((simTraceAt_goldilocksRun S rho hn ⟨hc.valid, hc.signed⟩).upTo h0).toLocalRun
  obtain ⟨j, rfl, hj, -⟩ := Compose.acBlock_prev hrun
    (simTraceAt_call_honest S rho hn hc.valid hℓ) ((Trace.upTo_callAt _).2 ⟨le_rfl, hℓ⟩) hB
  exact ⟨j, B, rfl, ((Trace.upTo_callAt _).1 hj).2⟩

/-- **Cuts of one step keep the nodes in agreement.** -/
private theorem agree_cuts (hc : Clean S rho on) (ho : CallsAgree S rho hn on)
    {m : TodayCalls.State (protocol S rho hn c W η on)} {a : Nat}
    (ha : ¬ Between S rho hn (rho.ownKey v) a)
    (h : Agree c W η ((simTraceAt S rho hn).state (rho.ownKey v) a) T
      ((upToCut S rho hn v T a).foldl (TodayCalls.State.take T) m)) {b : Nat} (hab : a ≤ b)
    (hin : ∀ j, a ≤ j → j < b → (simTraceAt S rho hn).IsCall (rho.ownKey v) j →
      InStep S rho hn v T j)
    (hti : ∀ j ℓ, a ≤ j → j < b → (simTraceAt S rho hn).CallAt (rho.ownKey v) j (.ac ℓ) →
      ℓ.call ≠ .tick) :
    (¬ Between S rho hn (rho.ownKey v) b →
      Agree c W η ((simTraceAt S rho hn).state (rho.ownKey v) b) T
        ((upToCut S rho hn v T b).foldl (TodayCalls.State.take T) m)) ∧
    ∀ j B, b = j + 1 → (simTraceAt S rho hn).AcceptAt (rho.ownKey v) j B →
      Agree c W η ((simTraceAt S rho hn).state (rho.ownKey v) j) T
        ((upToCut S rho hn v T j).foldl (TodayCalls.State.take T) m) := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨fun _ => h, fun j B e hj => absurd ⟨j, B, e, hj⟩ ha⟩
  | succ b hb ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun j h1 h2 => hin j h1 (h2.trans b.lt_succ_self))
      fun j ℓ h1 h2 => hti j ℓ h1 (h2.trans b.lt_succ_self)
    by_cases hb' : Between S rho hn (rho.ownKey v) b
    · -- the chain part gets the block
      obtain ⟨j, B, rfl, hj⟩ := hb'
      obtain ⟨ℓ, hℓ, hℓb, -⟩ := accept_next hc hj
      have hj1 : a ≤ j := Nat.lt_succ_iff.1 (hb.lt_of_ne fun e => ha ⟨j, B, e, hj⟩)
      have i1 := hin j hj1 (by omega) ⟨_, hj⟩
      have i2 := hin (j + 1) hb (j + 1).lt_succ_self ⟨_, hℓ⟩
      have hno : ∀ B, (simTraceAt S rho hn).label (j + 1) ≠ some (.fg (.block B true)) :=
        fun B hB => absurd (hℓ.2.symm.trans hB) (by simp)
      refine ⟨fun _ => ?_, fun j' B' e hj' => ?_⟩
      · rw [upToCut_in i2, upToCut_in i1, took_accept hj.2, took_other hno, List.foldl_append,
          List.foldl_append]
        exact ho.block c W η hc v T j B _ i1 hj (ih2 j B rfl hj)
      · obtain rfl : j' = j + 1 := by omega
        exact absurd hj'.2 (hno B')
    have ih1 := ih1 hb'
    by_cases hx : (simTraceAt S rho hn).IsCall (rho.ownKey v) b
    swap
    · refine ⟨fun _ => ?_, fun j B e hj => ?_⟩
      · rw [upToCut_eq b.le_succ fun j h1 h2 hj => absurd
          ((by omega : j = b) ▸ hj) hx, Trace.state_succ_of_not _ fun l hl => hx ⟨l, hl⟩]
        exact ih1
      · obtain rfl : j = b := by omega
        exact absurd ⟨_, hj⟩ hx
    have i1 := hin b hb b.lt_succ_self hx
    refine ⟨fun hn' => ?_, fun j B e hj => ?_⟩
    · have hno : ∀ B, ¬ (simTraceAt S rho hn).AcceptAt (rho.ownKey v) b B :=
        fun B hB => hn' ⟨b, B, rfl, hB⟩
      rw [upToCut_in i1, took_other fun B hB => hno B ⟨i1.1, hB⟩, List.foldl_append]
      refine ho.other c W η hc v T b _ i1 hno (fun ℓ hℓ => ⟨hti b ℓ hb b.lt_succ_self
        ⟨i1.1, hℓ⟩, fun B hB => hb' (between_of_block hc ⟨i1.1, hℓ⟩ hB)⟩) ih1
    · obtain rfl : j = b := by omega
      exact ih1

/-! ### A node's own block -/

omit [Ordered S rho hn] in
/-- A tick comes at the end of a step. -/
theorem tick_time (hc : Clean S rho on) {y : Fin (Fintype.card V)}
    {ℓ : ACLabel (goldilocksNode (params (E := E) S hn))}
    (hℓ : (simTraceAt S rho hn).CallAt y k (.ac ℓ)) (ht : ℓ.call = .tick) :
    ∃ q, (simTraceAt S rho hn).time k = time E q := by
  have h0 := simTraceAt_time_nonneg S rho hn hc.valid k
  have hy := simTraceAt_call_honest S rho hn hc.valid hℓ
  have hrun := ((simTraceAt_goldilocksRun S rho hn ⟨hc.valid, hc.signed⟩).upTo h0).toLocalRun
  obtain ⟨q, hq⟩ := hrun.tick_public y hy _ _
    (tick_start hrun hy ((Trace.upTo_callAt _).2 ⟨le_rfl, hℓ⟩) ht)
  have hq : (simTraceAt S rho hn).time k = E.ΔAC * q := hq
  have hq0 : 0 ≤ q := by
    by_contra hneg
    have := mul_neg_of_pos_of_neg E.ΔAC_pos (not_le.1 hneg)
    linarith
  refine ⟨q.toNat, ?_⟩
  rw [hq, time, Int.toNat_of_nonneg hq0, mul_comm]

omit [Ordered S rho hn] in
/-- A tick at the start of a slot casts no vote. -/
theorem tick_silent (hc : Clean S rho on) {y : Fin (Fintype.card V)}
    {ℓ : ACLabel (goldilocksNode (params (E := E) S hn))}
    (hℓ : (simTraceAt S rho hn).CallAt y k (.ac ℓ)) (ht : ℓ.call = .tick)
    (hs : (simTraceAt S rho hn).time k ≠ (params (E := E) S hn).ts
      ((params (E := E) S hn).slot ((simTraceAt S rho hn).time k)) + E.ΔAC) : ℓ.emits = [] := by
  have h := congrArg Prod.snd (ac_cut hc hℓ).2.1
  rw [ht] at h
  refine h.symm.trans ?_
  change (acOnTick _ _ _ _ _).2 = []
  rw [acOnTick_emissions_eq]
  exact ite_eq_right fun h => hs h.2

omit [Ordered S rho hn] in
/-- **A block that a node makes** comes right after the tick and the proposal. -/
theorem own_cuts (hc : Clean S rho on) {y : Fin (Fintype.card V)}
    {B : Blk (params (E := E) S hn)} (ha : (simTraceAt S rho hn).AcceptAt y k B)
    (hp : (simTraceAt S rho hn).pos k ≠ 0) : ∃ j ℓ ℓ', k = j + 2 ∧
      (simTraceAt S rho hn).time j = (simTraceAt S rho hn).time k ∧
      (simTraceAt S rho hn).CallAt y j (.ac ℓ) ∧ ℓ.call = .tick ∧ ℓ.emits = [] ∧
      (simTraceAt S rho hn).CallAt y (j + 1) (.ac ℓ') ∧ ℓ'.call = .proposal ∧ ℓ'.emits = [] ∧
      ∃ q : Nat, (simTraceAt S rho hn).time k = time E (4 * q) := by
  have h0 := simTraceAt_time_nonneg S rho hn hc.valid k
  have hy := simTraceAt_call_honest S rho hn hc.valid ha
  have hrun := ((simTraceAt_goldilocksRun S rho hn ⟨hc.valid, hc.signed⟩).upTo h0).toLocalRun
  obtain ⟨j, ℓ, ℓ', rfl, he, hℓ, h1, hℓ', h2, h3, hs⟩ :=
    own_start hrun hy ((Trace.upTo_callAt _).2 ⟨le_rfl, ha⟩) hp
  have hℓ := ((Trace.upTo_callAt _).1 hℓ).2
  have he : (simTraceAt S rho hn).time j = (simTraceAt S rho hn).time (j + 2) := he
  have hs : (simTraceAt S rho hn).time (j + 2) = 4 * E.ΔAC * ((params (E := E) S hn).slot
      ((simTraceAt S rho hn).time (j + 2)) : Time) := hs
  refine ⟨j, ℓ, ℓ', rfl, he, hℓ, h1, tick_silent hc hℓ h1 ?_, ((Trace.upTo_callAt _).1 hℓ').2,
    h2, h3, (params (E := E) S hn).slot ((simTraceAt S rho hn).time (j + 2)), ?_⟩
  · rw [he]
    intro h
    change _ = 4 * E.ΔAC * _ + _ at h
    have := E.ΔAC_pos
    linarith
  · refine hs.trans ?_
    unfold time
    push_cast
    ring

omit [Ordered S rho hn] in
/-- A node ticks once at a time. -/
theorem tick_unique (hc : Clean S rho on) {y : Fin (Fintype.card V)} {j j' : Nat}
    {ℓ ℓ' : ACLabel (goldilocksNode (params (E := E) S hn))}
    (hℓ : (simTraceAt S rho hn).CallAt y j (.ac ℓ)) (ht : ℓ.call = .tick)
    (hℓ' : (simTraceAt S rho hn).CallAt y j' (.ac ℓ')) (ht' : ℓ'.call = .tick)
    (he : (simTraceAt S rho hn).time j = (simTraceAt S rho hn).time j') : j = j' := by
  obtain ⟨q, hq⟩ := tick_time hc hℓ ht
  have h1 := fun i hi => (before_of_lt_tick (j := i) hc hℓ ht hq hi).symm.trans
    (before_of_lt_tick (j := i) hc hℓ' ht' (he.symm.trans hq) hi)
  have h2 := h1 j ⟨_, hℓ⟩
  have h3 := h1 j' ⟨_, hℓ'⟩
  omega

omit [Ordered S rho hn] in
/-- A node makes one block at a time. -/
theorem own_unique (hc : Clean S rho on) {y : Fin (Fintype.card V)} {k' : Nat}
    {B B' : Blk (params (E := E) S hn)} (ha : (simTraceAt S rho hn).AcceptAt y k B)
    (hp : (simTraceAt S rho hn).pos k ≠ 0) (ha' : (simTraceAt S rho hn).AcceptAt y k' B')
    (hp' : (simTraceAt S rho hn).pos k' ≠ 0)
    (ht : (simTraceAt S rho hn).time k = (simTraceAt S rho hn).time k') : k = k' ∧ B = B' := by
  obtain ⟨j, ℓ, -, rfl, he, hℓ, hℓt, -⟩ := own_cuts hc ha hp
  obtain ⟨j', ℓ', -, rfl, he', hℓ', hℓt', -⟩ := own_cuts hc ha' hp'
  obtain rfl := tick_unique hc hℓ hℓt hℓ' hℓt' (he.trans (ht.trans he'.symm))
  refine ⟨rfl, ?_⟩
  have := ha.2.symm.trans ha'.2
  simpa using this

open Classical in
/-- **The calls of a step** are those of its cuts, in their order. A node's own block comes first,
since the cuts before it give nothing. -/
theorem step_eq (hc : Clean S rho on) {b : Nat}
    (hb : ∀ j, b ≤ j → (simTraceAt S rho hn).IsCall (rho.ownKey v) j →
      ¬ InStep S rho hn v (T + 1) j) :
    (run S rho hn c W η on).step v T = upToCut S rho hn v (T + 1) b := by
  have hN : upToCut S rho hn v (T + 1) b =
      upToCut S rho hn v (T + 1) (cutMap S rho hn rho.events.length) := by
    rcases le_total b (cutMap S rho hn rho.events.length) with h | h
    · exact (upToCut_eq h fun j h1 _ hj => hb j h1 hj).symm
    · refine upToCut_eq h fun j h1 _ ⟨l, hl⟩ => ?_
      exact absurd (lt_cuts S rho hn (by rw [hl.2]; exact nofun)) (not_lt.2 h1)
  rw [hN]
  change ((own S rho hn v T).toList.map (.block ·)) ++ calls S rho hn v (T + 1) = _
  unfold calls upToCut
  have hstep : ∀ k, InStep S rho hn v (T + 1) k →
      ¬ (simTraceAt S rho hn).RestartAt (rho.ownKey v) k →
        time E T ≤ (simTraceAt S rho hn).time k ∧
          (simTraceAt S rho hn).time k < time E (T + 1) := by
    intro k h hr
    have := h.2
    rwa [ite_eq_right hr, time_step] at this
  have hacc : ∀ {k B}, (simTraceAt S rho hn).AcceptAt (rho.ownKey v) k B →
      ¬ (simTraceAt S rho hn).RestartAt (rho.ownKey v) k := by
    rintro k B hB ⟨ℓ, hℓ, -⟩
    exact absurd (hB.2.symm.trans hℓ.2) (by simp)
  have hsame : ∀ k, InStep S rho hn v (T + 1) k → (∀ B, (simTraceAt S rho hn).AcceptAt
      (rho.ownKey v) k B → (simTraceAt S rho hn).pos k ≠ 0 →
        (simTraceAt S rho hn).time k ≠ time E T) →
      callsOf S rho hn k = took S rho hn k := by
    intro k hk hno
    by_cases hB : ∃ B, (simTraceAt S rho hn).label k = some (.fg (.block B true))
    swap
    · exact (took_other fun B h => hB ⟨B, h⟩).symm
    obtain ⟨B, hB⟩ := hB
    rw [took_accept hB]
    unfold callsOf
    rw [hB]
    dsimp only
    rw [ite_eq_left]
    by_contra hp
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, q, hq⟩ := own_cuts hc ⟨hk.1, hB⟩ hp
    obtain ⟨h1, h2⟩ := hstep k hk (hacc ⟨hk.1, hB⟩)
    rw [hq] at h1 h2
    have h3 := time_lt h2
    refine hno B ⟨hk.1, hB⟩ hp (hq.trans (congrArg _ ?_))
    by_contra hne
    have := time_lt_succ (E := E) (4 * q)
    have := time_le (E := E) (by omega : 4 * q + 1 ≤ T)
    linarith
  by_cases hown : ∃ B k, (simTraceAt S rho hn).AcceptAt (rho.ownKey v) k B ∧
      (simTraceAt S rho hn).pos k ≠ 0 ∧ (simTraceAt S rho hn).time k = time E T
  swap
  · rw [show own S rho hn v T = none from dite_eq_right hown]
    refine List.flatMap_congr fun k hk => hsame k ?_ fun B h1 h2 h3 => hown ⟨B, k, h1, h2, h3⟩
    simpa using (List.mem_filter.1 hk).2
  obtain ⟨k, hB, hp, ht⟩ := hown.choose_spec
  rw [show own S rho hn v T = some ⟨hown.choose.root⟩ from dite_eq_left hown]
  generalize hown.choose = B at hB
  have hk : InStep S rho hn v (T + 1) k := by
    refine ⟨hB.1, ?_⟩
    rw [ite_eq_right (hacc hB), time_step, ht]
    exact ⟨le_rfl, time_lt_succ T⟩
  have hempty : ∀ i < k, InStep S rho hn v (T + 1) i →
      callsOf S rho hn i = [] ∧ took S rho hn i = [] := by
    intro i hik hi
    obtain ⟨j, ℓ, ℓ', rfl, he, hℓ, hℓt, hℓe, hℓ', hℓt', hℓe', -⟩ := own_cuts hc hB hp
    by_cases hl : (simTraceAt S rho hn).label i = none
    · exact ⟨by unfold callsOf; rw [hl], took_none hl⟩
    obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 hl
    have hij : ¬ i < j := fun h => ((inStep_iff hi.1).1 hi).1
      ((before_of_lt_tick hc hℓ hℓt (he.trans ht) ⟨l, hi.1, hl⟩).2 h)
    have key : ∀ {ℓ : ACLabel (goldilocksNode (params (E := E) S hn))},
        (simTraceAt S rho hn).CallAt (rho.ownKey v) i (.ac ℓ) →
          ℓ.call = .tick ∨ ℓ.call = .proposal → ℓ.emits = [] →
            callsOf S rho hn i = [] ∧ took S rho hn i = [] := by
      intro ℓ hℓ h1 h2
      have h3 : callsOf S rho hn i = [] := by
        unfold callsOf
        rw [hℓ.2]
        dsimp only
        rw [h2]
        rcases h1 with h1 | h1 <;> rw [h1] <;> rfl
      exact ⟨h3, by rw [took_other fun B hB => absurd (hℓ.2.symm.trans hB) (by simp), h3]⟩
    obtain rfl | rfl : i = j ∨ i = j + 1 := by omega
    · exact key hℓ (.inl hℓt) hℓe
    · exact key hℓ' (.inr hℓt') hℓe'
  have hkN : k + 1 ≤ cutMap S rho hn rho.events.length :=
    lt_cuts S rho hn (by rw [hB.2]; exact nofun)
  generalize cutMap S rho hn rho.events.length = N at hkN
  induction N, hkN using Nat.le_induction with
  | base =>
    rw [List.range_succ, List.filter_append, List.flatMap_append, List.flatMap_append]
    have h1 : ∀ f : Nat → List (TodayCalls.Call V (Name S rho hn)),
        (∀ i < k, InStep S rho hn v (T + 1) i → f i = []) →
          ((List.range k).filter (InStep S rho hn v (T + 1))).flatMap f = [] := by
      intro f hf
      refine List.flatMap_eq_nil_iff.2 fun i hi => ?_
      have := List.mem_filter.1 hi
      exact hf i (List.mem_range.1 this.1) (by simpa using this.2)
    rw [h1 _ fun i h h' => (hempty i h h').1, h1 _ fun i h h' => (hempty i h h').2]
    have h2 : [k].filter (InStep S rho hn v (T + 1)) = [k] := by simp [hk]
    have h3 : callsOf S rho hn k = [] := by
      unfold callsOf
      rw [hB.2]
      dsimp only
      rw [ite_eq_right hp]
    rw [h2, List.flatMap_singleton, List.flatMap_singleton, h3, took_accept hB.2]
    rfl
  | succ N hN ih =>
    rw [List.range_succ, List.filter_append, List.flatMap_append, List.flatMap_append, ← ih,
      List.append_assoc]
    congr 2
    by_cases hi : InStep S rho hn v (T + 1) N
    · have h2 : [N].filter (InStep S rho hn v (T + 1)) = [N] := by simp [hi]
      rw [h2, List.flatMap_singleton, List.flatMap_singleton]
      refine hsame N hi fun B' h1 h3 h4 => ?_
      have := (own_unique hc hB hp h1 h3 (ht.trans h4.symm)).1
      omega
    · have h2 : [N].filter (InStep S rho hn v (T + 1)) = [] := by simp [hi]
      rw [h2]
      rfl

/-! ### All steps -/

variable (S rho hn c W η) in
/-- The state of a node before it acts at the end of step `T`. -/
@[expose] noncomputable def beforeAct (v : V) : Nat → TodayCalls.State (protocol S rho hn c W η on)
  | 0 => .fresh
  | T + 1 => ((run S rho hn c W η on).step v T).foldl (TodayCalls.State.take (T + 1))
      ((run S rho hn c W η on).state v T)

theorem state_up (hu : (run S rho hn c W η on).up v T) :
    (run S rho hn c W η on).state v T = (beforeAct S rho hn (on := on) c W η v T).act T := by
  cases T with
  | zero =>
    unfold TodayCalls.State.act
    rw [ite_eq_right fun h => absurd h.1 (by omega)]
    rfl
  | succ T => exact ite_eq_left hu

private theorem state_down (hu : ¬ (run S rho hn c W η on).up v T) :
    (run S rho hn c W η on).state v T = beforeAct S rho hn (on := on) c W η v T := by
  cases T with
  | zero => rfl
  | succ T => exact ite_eq_right hu

omit [Ordered S rho hn] in
private theorem state_same {y : Fin (Fintype.card V)} {a b : Nat} (hab : a ≤ b)
    (h : ∀ j, a ≤ j → j < b → ¬ (simTraceAt S rho hn).IsCall y j) :
    (simTraceAt S rho hn).state y b = (simTraceAt S rho hn).state y a := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hb ih =>
    rw [Trace.state_succ_of_not _ fun l hl => h b hb b.lt_succ_self ⟨l, hl⟩]
    exact ih fun j h1 h2 => h j h1 (h2.trans b.lt_succ_self)

omit [Ordered S rho hn] in
/-- A cut that comes before a tick is not between a block and the chain part. -/
private theorem not_between (hc : Clean S rho on) {y : Fin (Fintype.card V)} {a : Nat}
    (h1 : ∀ j < a, (simTraceAt S rho hn).IsCall y j → Before S rho hn y T j)
    (h2 : ∀ j, a ≤ j → (simTraceAt S rho hn).IsCall y j → ¬ Before S rho hn y T j) :
    ¬ Between S rho hn y a := by
  rintro ⟨j, B, rfl, hj⟩
  obtain ⟨ℓ, hℓ, -, ht⟩ := accept_next hc hj
  refine h2 (j + 1) le_rfl ⟨_, hℓ⟩ (.inl ?_)
  rcases h1 j j.lt_succ_self ⟨_, hj⟩ with h | ⟨-, ℓ', hℓ', -⟩
  · exact ht ▸ h
  · exact absurd (hj.2.symm.trans hℓ'.2) (by simp)

/-- What holds before the tick of `T` holds at all cuts of step `T + 1`. -/
theorem agree_within (hc : Clean S rho on) (ho : CallsAgree S rho hn on)
    (hpre : ∀ a, (∀ j < a, (simTraceAt S rho hn).IsCall (rho.ownKey v) j →
        Before S rho hn (rho.ownKey v) T j) →
      (∀ j, a ≤ j → (simTraceAt S rho hn).IsCall (rho.ownKey v) j →
        ¬ Before S rho hn (rho.ownKey v) T j) →
      Agree c W η ((simTraceAt S rho hn).state (rho.ownKey v) a) T
        (beforeAct S rho hn (on := on) c W η v T))
    {b : Nat} (h1 : ∀ j < b, (simTraceAt S rho hn).IsCall (rho.ownKey v) j →
      Before S rho hn (rho.ownKey v) (T + 1) j)
    (h2 : ∀ j, b ≤ j → (simTraceAt S rho hn).IsCall (rho.ownKey v) j →
      ¬ Before S rho hn (rho.ownKey v) T j)
    (h3 : ∀ j ℓ, (simTraceAt S rho hn).CallAt (rho.ownKey v) j (.ac ℓ) → ℓ.call = .tick →
      (simTraceAt S rho hn).time j = time E T → j < b)
    (hb : ¬ Between S rho hn (rho.ownKey v) b) :
    Agree c W η ((simTraceAt S rho hn).state (rho.ownKey v) b) (T + 1)
      ((upToCut S rho hn v (T + 1) b).foldl (TodayCalls.State.take (T + 1))
        ((run S rho hn c W η on).state v T)) := by
  obtain ⟨a, hab, a1, a2⟩ := exists_boundary hc T h2
  have base := hpre a a1 a2
  -- a tick in the step is that of `T`
  have hticks : ∀ j ℓ, a ≤ j → j < b → (simTraceAt S rho hn).CallAt (rho.ownKey v) j (.ac ℓ) →
      ℓ.call = .tick → (simTraceAt S rho hn).time j = time E T := by
    intro j ℓ hj1 hj2 hℓ ht
    obtain ⟨q, hq⟩ := tick_time hc hℓ ht
    have hr : ¬ (simTraceAt S rho hn).RestartAt (rho.ownKey v) j := by
      rintro ⟨ℓ', hℓ', hr⟩
      cases Option.some.inj (hℓ.2.symm.trans hℓ'.2)
      exact absurd (ht.symm.trans hr) nofun
    have q1 : time E q < time E (T + 1) :=
      hq ▸ (h1 j hj2 ⟨_, hℓ⟩).resolve_right fun h => hr h.2
    have q2 : ¬ time E q < time E T := fun h => a2 j hj1 ⟨_, hℓ⟩ (.inl (hq ▸ h))
    have q3 := time_lt q1
    have q4 : T ≤ q := by
      by_contra h
      exact q2 ((time_le (E := E) (by omega : q ≤ T)).lt_of_ne fun h' => by
        have := time_lt_succ (E := E) q
        have := time_le (E := E) (by omega : q + 1 ≤ T)
        linarith)
    rw [hq, show q = T by omega]
  by_cases hu : (run S rho hn c W η on).up v T
  · obtain ⟨j₀, ℓ₀, hℓ₀, ht₀, he₀⟩ := exists_tick (S := S) (hn := hn) hc hu.1 hu.2.1 hu.2.2
    have hb₀ := h3 j₀ ℓ₀ hℓ₀ ht₀ he₀
    have hbef := fun {j} => before_of_lt_tick (j := j) hc hℓ₀ ht₀ he₀
    have ha₀ : a ≤ j₀ := by
      by_contra h
      exact lt_irrefl _ ((hbef ⟨_, hℓ₀⟩).1 (a1 j₀ (not_le.1 h) ⟨_, hℓ₀⟩))
    have hst := state_same (y := rho.ownKey v) ha₀ fun j h h' hcj => a2 j h hcj ((hbef hcj).2 h')
    rw [← hst] at base
    have htick := ho.tick c W η hc v T j₀ _ ℓ₀ hℓ₀ ht₀ he₀ base
    have hin₀ : InStep S rho hn v (T + 1) j₀ := (inStep_iff hℓ₀.1).2
      ⟨fun h => lt_irrefl _ ((hbef ⟨_, hℓ₀⟩).1 h), h1 j₀ hb₀ ⟨_, hℓ₀⟩⟩
    have hup : upToCut S rho hn v (T + 1) (j₀ + 1) = callsOf S rho hn j₀ := by
      rw [upToCut_in hin₀, took_other fun B hB => absurd (hℓ₀.2.symm.trans hB) (by simp),
        upToCut_eq (Nat.zero_le j₀) fun j _ h hcj hi =>
          ((inStep_iff hi.1).1 hi).1 ((hbef hcj).2 h)]
      rfl
    rw [← hup, ← state_up hu] at htick
    refine (agree_cuts hc ho ?_ htick hb₀ (fun j h h' hcj => (inStep_iff ?_).2
      ⟨fun h'' => ?_, h1 j h' hcj⟩) fun j ℓ h h' hℓ ht => ?_).1 hb
    · rintro ⟨j, B, e, hj⟩
      obtain rfl : j₀ = j := by omega
      exact absurd (hℓ₀.2.symm.trans hj.2) (by simp)
    · obtain ⟨l, hl⟩ := hcj
      exact hl.1
    · have := (hbef hcj).1 h''
      omega
    · have he := hticks j ℓ (by omega) h' hℓ ht
      exact lt_irrefl _ ((hbef ⟨_, hℓ₀⟩).1
        ((before_of_lt_tick hc hℓ ht he ⟨_, hℓ₀⟩).2 (by omega)))
  · rw [state_down hu]
    have hup : upToCut S rho hn v (T + 1) a = [] := by
      rw [upToCut_eq (Nat.zero_le a) fun j _ h hcj hi =>
        ((inStep_iff hi.1).1 hi).1 (a1 j h hcj)]
      rfl
    refine (agree_cuts hc ho (not_between hc a1 a2) ?_ hab (fun j h h' hcj => (inStep_iff ?_).2
      ⟨a2 j h hcj, h1 j h' hcj⟩) fun j ℓ h h' hℓ ht => ?_).1 hb
    · rw [hup]
      exact base.later (by omega) (by omega)
    · obtain ⟨l, hl⟩ := hcj
      exact hl.1
    · have he := hticks j ℓ h h' hℓ ht
      have hx := call_up S rho hn ⟨hc.valid, hc.signed⟩ ⟨_, hℓ⟩
      rw [he] at hx
      exact hu hx

/-- **Before each tick the nodes agree.** -/
theorem agree_pre (hc : Clean S rho on) (hs : StartAgrees S rho hn on)
    (ho : CallsAgree S rho hn on) (T : Nat) : ∀ a,
      (∀ j < a, (simTraceAt S rho hn).IsCall (rho.ownKey v) j →
        Before S rho hn (rho.ownKey v) T j) →
      (∀ j, a ≤ j → (simTraceAt S rho hn).IsCall (rho.ownKey v) j →
        ¬ Before S rho hn (rho.ownKey v) T j) →
      Agree c W η ((simTraceAt S rho hn).state (rho.ownKey v) a) T
        (beforeAct S rho hn (on := on) c W η v T) := by
  induction T with
  | zero =>
    intro a h1 _
    rw [state_same (Nat.zero_le a) fun j _ hj hcj => ?_]
    · exact hs c W η hc v
    have h0 := simTraceAt_time_nonneg S rho hn hc.valid j
    have e0 : time E 0 = 0 := by simp [time]
    rcases h1 j hj hcj with h | ⟨h, hr⟩
    · exact absurd (h.trans_eq e0) (not_lt.2 h0)
    · obtain ⟨l, hl⟩ := hcj
      obtain ⟨u, hu, hu', -⟩ := (simTraceAt_goldilocksRun S rho hn
        ⟨hc.valid, hc.signed⟩).sleep_of_restart _ j
          (simTraceAt_call_honest S rho hn hc.valid hl) hr
      rw [h, e0] at hu'
      exact absurd hu' (not_lt.2 hu)
  | succ T ih =>
    intro a h1 h2
    have h := agree_within hc ho ih h1 (fun j hj hcj hb => h2 j hj hcj hb.succ)
      (fun j ℓ hℓ _ he => by
        by_contra hj
        exact h2 j (not_lt.1 hj) ⟨_, hℓ⟩ (.inl (he ▸ time_lt_succ T))) (not_between hc h1 h2)
    rw [← step_eq (c := c) (W := W) (η := η) hc fun j hj hcj hi =>
      h2 j hj hcj ((inStep_iff hi.1).1 hi).2] at h
    exact h

end Step

end Consensus.Layers.Slots.TodayRun
end

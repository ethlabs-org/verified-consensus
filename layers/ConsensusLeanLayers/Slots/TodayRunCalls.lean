module
public import ConsensusLeanLayers.Slots.TodayRunVote
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Invariant
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Trace
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.NoColl
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Schedule
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Trace
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # One call keeps the nodes in agreement

`startAgrees` and `callsAgree` are `StartAgrees` and `CallsAgree` of `TodayRunObligations`. The
parts on finality are the lemmas `known_*`, and those on votes and times `times_*`. What is new is
that the locks stay the same and that both nodes vote at the same calls:

* `vote_block` and `vote_other`: a block or a message may make a node vote early. `receipt` says
  that it does so on both sides or on neither. Outside the first delay of a slot it never does
  (`waits`). This includes a message at the same time as the tick: the tick came first, and with it
  the vote.
* `vote_tick`: at a tick both vote, count or do nothing. Only today's node also votes in slot 0,
  before it holds any lock.

The own vote of a node comes to it as a call of the next step, or right after the call that set it
off (`own_vote`). Then it has voted already, so this sets off no vote. But it can complete the votes
that the node needs to confirm a block early.

With either setting of the switch, a node checks after each message or block whether it can confirm
a block early, and looks for a vote after that. -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Framed

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} {on : Bool}

/-! ## What a call hands to the vote -/

section Received

variable {y : Fin (par E S hn).n} {A : AC.ACState (par E S hn).n} {Φ : TFrame E S hn} {t : Time}

omit [DecidableEq V] in
/-- What a call brings changes neither locks, results, the last vote nor the last restart. -/
theorem received_same (c : (goldilocksNode (par E S hn)).Call) :
    let B := received S E hn A t c
    B.locks = A.locks ∧ B.saved = A.saved ∧ B.votedSlot = A.votedSlot ∧
      B.restartTime = A.restartTime := by
  cases c with
  | message x =>
    dsimp only [received]
    rw [AC.admitVote_state]
    exact ⟨rfl, rfl, rfl, rfl⟩
  | _ => exact ⟨rfl, rfl, rfl, rfl⟩

omit [DecidableEq V] in
/-- Nor the record. -/
theorem received_record (c : (goldilocksNode (par E S hn)).Call) :
    (received S E hn A t c).latestConfirmed = A.latestConfirmed := by
  cases c with
  | message x =>
    dsimp only [received]
    rw [AC.admitVote_state]
  | _ => rfl

omit [DecidableEq V] in
theorem admit_pool (v : AC.Vote (par E S hn).n) (s : Nat) :
    A.pool s ⊆ (AC.admitVote (par E S hn) A t v).pool s := by
  unfold AC.admitVote
  split_ifs
  · exact List.Subset.refl _
  · exact List.Subset.refl _
  · intro w hw
    change w ∈ (Function.update A.entries v.slot (A.entries v.slot ++ [(v, t)]) s).map _
    rw [Function.update_apply]
    split_ifs with h
    · rw [List.map_append]
      exact List.mem_append_left _ (h ▸ hw)
    · exact hw

omit [DecidableEq V] in
theorem pool_congr {A B : AC.ACState (par E S hn).n} (h : A.entries = B.entries) (s : Nat) :
    A.pool s = B.pool s := by
  unfold AC.ACState.pool
  rw [h]

omit [DecidableEq V] in
/-- When it looks for a vote, a node keeps its votes and the times of its blocks. -/
theorem tryVote_keeps : let B := (AC.tryVote (par E S hn) y A Φ t).1
    B.blockStamp = A.blockStamp ∧ ∀ s, A.pool s ⊆ B.pool s := by
  refine ⟨tryVote_same.2.1, fun s => ?_⟩
  rcases tryVote_cases (y := y) (A := A) (Φ := Φ) (t := t) with
    ⟨-, e⟩ | ⟨-, e | ⟨e, -, -, e'⟩⟩
  · rw [e]
  · rw [e]
    dsimp only
    rw [AC.votePoint_pool]
  · rw [e']
    dsimp only
    rw [pool_congr optConf_same.1]
    refine List.Subset.trans ?_ (admit_pool _ s)
    rw [AC.votePoint_pool]

omit [DecidableEq V] in
/-- One delay into the slot, a tick is a look for a vote. -/
theorem onTick_vote (ht : t = (par E S hn).ts ((par E S hn).slot t) + (par E S hn).Δ) :
    AC.acOnTick (par E S hn) y A Φ t = AC.tryVote (par E S hn) y A Φ t := by
  rcases onTick_cases (y := y) (A := A) (Φ := Φ) (t := t) with
    ⟨e, hj | hj⟩ | ⟨-, ⟨-, e⟩ | ⟨h, -⟩⟩
  · exact e.trans (AC.tryVote_wait fun h => hj h.joined).symm
  · exact absurd ht hj.1
  · exact e
  · have hd : (0 : Time) < (par E S hn).Δ := E.ΔAC_pos
    have := ht.symm.trans h
    linarith

/-- After a call, a node has got each block no earlier than its parent. -/
theorem stamps_after (hc : Faithful S rho on) {y : Fin (Fintype.card V)} {k : Nat}
    {ℓ : ACLabel (goldilocksNode (params (E := E) S hn))}
    (hℓ : (simTraceAt S rho hn).CallAt y k (.ac ℓ)) :
    StampsGrow ((simTraceAt S rho hn).state y (k + 1)).ac
      ((simTraceAt S rho hn).state y k).fg.toFrame := by
  have h0 := simTraceAt_time_nonneg S rho hn hc.valid k
  have hy := simTraceAt_call_honest S rho hn hc.valid hℓ
  have hrun := simTraceAt_goldilocksRun S rho hn ⟨hc.valid, hc.signed⟩
  have hacr := Compose.Growing.acRun_upTo hrun
    (noCollRun_simTraceAt S rho hn hc.valid hc.digests) h0
  have hcall : ((simTraceAt S rho hn).projAC.upTo ((simTraceAt S rho hn).time k)).CallAt y k ℓ :=
    (Trace.upTo_callAt _).2 ⟨le_rfl, Compose.projAC_callAt.2 hℓ⟩
  have h := AC.stamp_parent _ _ y _ hacr.localRun.coherent (hacr.vstart y) _ _ _
    (localRun_reachable hacr.localRun y hy k ℓ hcall)
  have e := Compose.projAC_state (hrun.upTo h0).toLocalRun hy (k + 1)
  have hle : ∀ i < k + 1, (simTraceAt S rho hn).time i ≤ (simTraceAt S rho hn).time k :=
    fun i hi => simTraceAt_time_mono S rho hn hc.valid (Nat.lt_succ_iff.1 hi)
  rw [RunTrace.upTo_projAC, Trace.state_succ_of_call _ hcall,
    Trace.upTo_state (simTraceAt S rho hn) y hle] at e
  rw [(ac_cut hc hℓ).1] at h
  rwa [← e]

end Received

/-! ## The state in which a call looks for a vote -/

section Look

variable [Ordered S rho hn] {c Y η : Time} {y : Fin (Fintype.card V)} {k s T : Nat}
  {m : TodayCalls.State (protocol S rho hn c Y η on)}
  {ℓ : ACLabel (goldilocksNode (params (E := E) S hn))}

/-- The state of today's node once it has noted what the call at cut `k` brings. -/
noncomputable abbrev noted (S : Setup) (rho : Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ Fintype.card V) (y : Fin (Fintype.card V)) (k : Nat)
    (ℓ : ACLabel (goldilocksNode (params (E := E) S hn))) :
    NodeState (goldilocksNode (par E S hn)) :=
  { (simTraceAt S rho hn).state y k with
    ac := received S E hn ((simTraceAt S rho hn).state y k).ac ((simTraceAt S rho hn).time k)
      ℓ.call }

/-- What it holds after it has checked whether it can confirm a block early. -/
noncomputable abbrev checked (S : Setup) (rho : Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ Fintype.card V) (y : Fin (Fintype.card V)) (k : Nat)
    (ℓ : ACLabel (goldilocksNode (params (E := E) S hn))) : AC.ACState (par E S hn).n :=
  AC.optimisticConfirmation (par E S hn) (noted S rho hn y k ℓ).ac
    ((simTraceAt S rho hn).state y k).fg.toFrame ((simTraceAt S rho hn).time k)

omit [Ordered S rho hn] in
/-- **What a node has noted** has blocks no earlier than their parents, and votes only of the
committee. -/
theorem noted_facts (c Y η : Time) (hc : Faithful S rho on)
    (hℓ : (simTraceAt S rho hn).CallAt y k (.ac ℓ))
    (hcall : (∃ x, ℓ.call = .message x) ∨ (∃ B, ℓ.call = .block B) ∨ ℓ.call = .tick) :
    StampsGrow (noted S rho hn y k ℓ).ac ((simTraceAt S rho hn).state y k).fg.toFrame ∧
      ∀ σ, ∀ v ∈ (noted S rho hn y k ℓ).ac.pool σ,
        rho.key v.val ∈ (today S rho c Y η).committee σ := by
  have h0 := simTraceAt_time_nonneg S rho hn hc.valid k
  have hy := simTraceAt_call_honest S rho hn hc.valid hℓ
  have hres := congrArg Prod.fst (call_result hc hℓ)
  dsimp only at hres
  -- what the call leaves has the votes and the times of what it brings
  have hafter : ((simTraceAt S rho hn).state y (k + 1)).ac.blockStamp =
      (noted S rho hn y k ℓ).ac.blockStamp ∧ ∀ σ, (noted S rho hn y k ℓ).ac.pool σ ⊆
        ((simTraceAt S rho hn).state y (k + 1)).ac.pool σ := by
    have early {A : AC.ACState (par E S hn).n} {Φ : TFrame E S hn} {t : Time} :
        let B := (AC.tryVote (par E S hn) y (AC.optimisticConfirmation (par E S hn) A Φ t) Φ t).1
        B.blockStamp = A.blockStamp ∧ ∀ s, A.pool s ⊆ B.pool s := by
      refine ⟨tryVote_keeps.1.trans optConf_same.2.1, fun s => ?_⟩
      have := (tryVote_keeps (y := y) (A := AC.optimisticConfirmation (par E S hn) A Φ t)
        (Φ := Φ) (t := t)).2 s
      rwa [pool_congr optConf_same.1] at this
    rw [hres]
    dsimp only [noted]
    rcases hcall with ⟨x, h⟩ | ⟨B, h⟩ | h <;> rw [h]
    · exact early
    · exact early
    · dsimp only [afterCall, received]
      rcases onTick_cases (y := y) (A := ((simTraceAt S rho hn).state y k).ac)
        (Φ := ((simTraceAt S rho hn).state y k).fg.toFrame) (t := (simTraceAt S rho hn).time k) with
        ⟨e, -⟩ | ⟨-, ⟨-, e⟩ | ⟨-, -, e⟩⟩ <;> rw [e]
      · exact ⟨rfl, fun _ => List.Subset.refl _⟩
      · exact tryVote_keeps
      · dsimp only
        rw [AC.updateConfirmation_state]
        exact ⟨rfl, fun _ => List.Subset.refl _⟩
  refine ⟨?_, fun σ v hv => ?_⟩
  · unfold StampsGrow
    rw [← hafter.1]
    exact stamps_after hc hℓ
  · exact pool_committee c Y η hc h0 hy
      (fun i hi => simTraceAt_time_mono S rho hn hc.valid (Nat.lt_succ_iff.1 hi))
      (hafter.2 σ hv)

theorem SameTimes.congr {n : NodeState (goldilocksNode (par E S hn))}
    {A : AC.ACState (par E S hn).n} (h : SameTimes c Y η n m) (h1 : A.entries = n.ac.entries)
    (h2 : A.blockStamp = n.ac.blockStamp) (h3 : A.restartTime = n.ac.restartTime) :
    SameTimes c Y η { n with ac := A } m := by
  obtain ⟨a, b, c⟩ := h
  constructor <;> simp only [h1, h2, h3] <;> assumption

omit [Ordered S rho hn] in
theorem Holds.congr {n : NodeState (goldilocksNode (par E S hn))} {A : AC.ACState (par E S hn).n}
    (h : Holds S rho hn n T) (h1 : A.entries = n.ac.entries)
    (h2 : A.blockStamp = n.ac.blockStamp) : Holds S rho hn { n with ac := A } T := by
  obtain ⟨⟨t, ht, hp⟩, hs, a, b, c, d, e⟩ := h
  refine ⟨⟨t, ht, ?_⟩, ?_, a, b, c, d, e⟩
  · unfold Pools AC.ACState.pool
    rw [show ({ n with ac := A } : NodeState _).ac.entries = _ from h1]
    exact hp
  · dsimp only
    rw [h2]
    exact hs

/-- **A call up to one delay into slot `s + 1` finds both nodes ready to look for a vote**, if they
agree so far. `A` is what today's node has then. -/
theorem looks_at (hc : Faithful S rho on) (hℓ : (simTraceAt S rho hn).CallAt y k (.ac ℓ))
    (hs : (par E S hn).slot ((simTraceAt S rho hn).time k) = s + 1)
    (hcall : (∃ x, ℓ.call = .message x) ∨ (∃ B, ℓ.call = .block B) ∨ ℓ.call = .tick)
    {A : AC.ACState (par E S hn).n} (h1 : A.entries = (noted S rho hn y k ℓ).ac.entries)
    (h2 : A.blockStamp = (noted S rho hn y k ℓ).ac.blockStamp)
    (h3 : A.restartTime = (noted S rho hn y k ℓ).ac.restartTime)
    (hh : AC.joined (par E S hn) (noted S rho hn y k ℓ).ac ((simTraceAt S rho hn).time k) →
      Holds S rho hn (noted S rho hn y k ℓ) (4 * s + 5))
    (known : SameKnown ((simTraceAt S rho hn).state y k) m.known)
    (times : SameTimes c Y η (noted S rho hn y k ℓ) m) (hin : LocksIn rho on s A)
    (locks : SameLocks c Y η { (simTraceAt S rho hn).state y k with ac := A } (4 * s + 5) m)
    (voted : SameVoted { (simTraceAt S rho hn).state y k with ac := A } m) :
    Looks s ((simTraceAt S rho hn).time k) { (simTraceAt S rho hn).state y k with ac := A } m := by
  have h0 := simTraceAt_time_nonneg S rho hn hc.valid k
  have hy := simTraceAt_call_honest S rho hn hc.valid hℓ
  have hle : ∀ i < k, (simTraceAt S rho hn).time i ≤ (simTraceAt S rho hn).time k :=
    fun i hi => simTraceAt_time_mono S rho hn hc.valid hi.le
  obtain ⟨g1, g2⟩ := noted_facts c Y η hc hℓ hcall
  refine ⟨⟨known.chains, known.root, known.justified, known.greatest⟩,
    SameTimes.congr (n := noted S rho hn y k ℓ) times h1 h2 h3, locks, voted,
      sees hc h0 hle hy known, hin, ?_, fun σ v hv => g2 σ v ?_, hs, fun hj =>
        Holds.congr (n := noted S rho hn y k ℓ) (hh ?_) h1 h2⟩
  · unfold StampsGrow
    rw [h2]
    exact g1
  · rwa [pool_congr h1] at hv
  · unfold AC.joined at hj ⊢
    rwa [← h3]

omit [Fintype V] [DecidableEq V] [Ordered S rho hn] in
theorem time_next (T : Nat) : time E T < time E (T + 1) := by
  have := time_step (E := E) T
  linarith [E.ΔAC_pos]

omit [Ordered S rho hn] in
/-- What a call brings comes at its time. -/
theorem pools_received (hc : Faithful S rho on)
    (ℓ : ACLabel (goldilocksNode (params (E := E) S hn))) :
    Pools (noted S rho hn y k ℓ).ac ((simTraceAt S rho hn).time k) := by
  have hp := pools (y := y) (hn := hn) hc k fun j hj _ =>
    simTraceAt_time_mono S rho hn hc.valid (Nat.le_of_lt hj)
  dsimp only [noted]
  cases ℓ.call with
  | message x => exact hp.admit (simTraceAt_time_nonneg S rho hn hc.valid k) le_rfl x
  | _ => exact hp.congr rfl

/-- What is known of today's locks when no count of slot `j` can have come yet. -/
theorem kept_at (hc : Faithful S rho on) (y : Fin (Fintype.card V)) (k j : Nat)
    (h : (simTraceAt S rho hn).time k < countTime E j) :
    LocksIn rho on j ((simTraceAt S rho hn).state y k).ac :=
  (kept hc y k).locks j fun _ hi _ _ _ =>
    (simTraceAt_time_mono S rho hn hc.valid (Nat.le_of_lt hi)).trans_lt h

theorem tryEarly_votes (m : TodayCalls.State (protocol S rho hn c Y η on)) (T : Nat) :
    (m.tryEarly T).votes = m.votes := by
  obtain ⟨v, l, e⟩ := tryEarly_eq m T
  rw [e]

/-- What a node here does with a vote that comes in: it notes it or not, and looks for a vote. -/
theorem take_vote (m : TodayCalls.State (protocol S rho hn c Y η on)) (T : Nat)
    (x : AC.Vote (Fintype.card V)) :
    ∃ w, m.take T (voteCall S rho hn x) = ({ m with votes := w }).tryEarly T := by
  unfold voteCall TodayCalls.State.take
  dsimp only
  split_ifs
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- **A node takes its own vote**, after it has voted. This sets off no other vote. `A` is what
today's node has when it has voted. -/
theorem own_vote (hc : Faithful S rho on) {t : Time} (h0 : 0 ≤ t) (hw : Within E T t)
    {n : NodeState (goldilocksNode (par E S hn))} {A : AC.ACState (par E S hn).n}
    (hk : SameKnown n m.known) (hs : Sees S rho hn n.fg.toFrame m.known)
    (hm : SameTimes c Y η { n with ac := A } m)
    (hh : AC.joined (par E S hn) A t → Holds S rho hn { n with ac := A } T)
    (hpools : Pools A t) {i : Nat} (hin : LocksIn rho on i A)
    (locks : SameLocks c Y η { n with ac := A } T m) (voted : SameVoted { n with ac := A } m)
    (x : AC.Vote (Fintype.card V)) (hp : ∀ σ, ∀ v ∈ (AC.admitVote (par E S hn) A t x).pool σ,
      rho.key v.val ∈ (today S rho c Y η).committee σ) (hq : T % 4 ≠ 1 ∨ m.voted = T / 4) :
    let B := AC.optimisticConfirmation (par E S hn) (AC.admitVote (par E S hn) A t x) n.fg.toFrame t
    let m' := m.take T (voteCall S rho hn x)
    SameLocks c Y η { n with ac := B } T m' ∧ SameVoted { n with ac := B } m' ∧
      (⟨B.latestConfirmed⟩ : Name S rho hn) =
        recordCall T m ⟨A.latestConfirmed⟩ (voteCall S rho hn x) := by
  intro B m'
  obtain ⟨w, hw'⟩ := take_vote m T x
  obtain ⟨a1, a2, a3, a4, a5⟩ := admit_same (A := A) (t := t) x
  obtain ⟨l, hl⟩ := TodayCalls.confirm_eq { m with votes := w } T
  have quiet : m' = ({ m with votes := w } : TodayCalls.State _).confirm T := by
    refine hw'.trans ((tryEarly_check _ T).trans (ite_eq_right ?_))
    rw [hl]
    rintro ⟨h1, h2, h3, -⟩
    have h2 := h2.1
    have h3 : m.voted ≠ _ := h3
    omega
  have hv := SameVotes.admit h0 hw hpools hm.votes x
  rw [hw', tryEarly_votes] at hv
  have hm₂ : SameTimes c Y η { n with ac := AC.admitVote (par E S hn) A t x }
      { m with votes := w } := by
    refine ⟨hv, ?_, ?_⟩
    · dsimp only
      rw [a2]
      exact hm.came
    · dsimp only
      rw [a5]
      exact hm.since
  have hh₂ : AC.joined (par E S hn) (AC.admitVote (par E S hn) A t x) t →
      Holds S rho hn { n with ac := AC.admitVote (par E S hn) A t x } T := fun hj => by
    have hj : AC.joined (par E S hn) A t := by
      unfold AC.joined at hj ⊢
      rwa [a5] at hj
    obtain ⟨-, q2, q3, q4, q5, q6, q7⟩ := hh hj
    refine ⟨⟨t, hw.2, hpools.admit h0 le_rfl x⟩, ?_, q3, q4, q5, q6, q7⟩
    dsimp only
    rw [a2]
    exact q2
  have key := check_same (n := { n with ac := AC.admitVote (par E S hn) A t x })
    (m := { m with votes := w }) hc h0 hw ⟨hk.chains, hk.root, hk.justified, hk.greatest⟩ hm₂ hs
      hh₂ hp (committee_size c Y η hc) (locks.congr a1 a3 rfl rfl) (hin.congr a1 a3)
  have hrec := record_check (n := { n with ac := AC.admitVote (par E S hn) A t x })
    (m := { m with votes := w }) hc h0 hw ⟨hk.chains, hk.root, hk.justified, hk.greatest⟩ hm₂ hs
      hh₂ hp (committee_size c Y η hc) (locks.congr a1 a3 rfl rfl) (hin.congr a1 a3)
  refine ⟨quiet ▸ key, fun s => ?_, ?_⟩
  · rw [quiet, hl]
    refine (voted s).trans (iff_of_eq (congrArg (· = _) ?_))
    exact (optConf_same.2.2.2.1.trans a4).symm
  · refine hrec.trans ?_
    unfold recordCall
    dsimp only
    rw [show m.take T (voteCall S rho hn x) = _ from quiet, hl, AC.admitVote_state]

omit [Ordered S rho hn] in
/-- Outside the first delay of a slot no message and no block makes today's node vote. -/
theorem waits (hc : Faithful S rho on) (hℓ : (simTraceAt S rho hn).CallAt y k (.ac ℓ))
    (h1 : ℓ.call ≠ .restart) (h2 : ℓ.call ≠ .tick)
    (hw : Within E T ((simTraceAt S rho hn).time k)) (hT : ¬ (T % 4 = 1 ∧ 5 ≤ T))
    {L : Set AC.Lock} : ¬ AC.VoteReady (par E S hn) L (checked S rho hn y k ℓ)
      ((simTraceAt S rho hn).state y k).fg.toFrame ((simTraceAt S rho hn).time k) := by
  intro h
  have h0 := simTraceAt_time_nonneg S rho hn hc.valid k
  have hsl : (par E S hn).slot ((simTraceAt S rho hn).time k) = (T - 1) / 4 := hw.slot h0
  obtain ⟨-, -, e3, e4⟩ := received_same (A := ((simTraceAt S rho hn).state y k).ac)
    (t := (simTraceAt S rho hn).time k) ℓ.call
  have e3 : (checked S rho hn y k ℓ).votedSlot = _ := optConf_same.2.2.2.1.trans e3
  have e4 : (checked S rho hn y k ℓ).restartTime = _ := optConf_same.2.2.2.2.trans e4
  have hts := ts_time (E := E) S hn ((T - 1) / 4) 1
  rw [Nat.cast_one, one_mul] at hts
  have hle := h.time_le
  rw [hsl, hts] at hle
  have h3 : T ≠ 0 := by
    rintro rfl
    have := hw.2
    rw [show time E 0 = 0 from zero_mul _] at this
    linarith
  by_cases h4 : T = 1
  · subst h4
    refine AC.headReady_iff.1 h.head ⟨?_, .inl hsl⟩
    rw [hsl, hts]
    exact hw.2
  -- the time of the tick of step `T - 1`
  obtain ⟨T, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h3
  have h5 : time E T ≤ (simTraceAt S rho hn).time k := (time_step (E := E) T).ge.trans hw.1
  have h6 : T ≤ 4 * ((T + 1 - 1) / 4) + 1 := by
    by_contra hlt
    have h7 := time_le (E := E) (show 4 * ((T + 1 - 1) / 4) + 1 + 1 ≤ T by omega)
    have := time_step (E := E) (4 * ((T + 1 - 1) / 4) + 1)
    linarith [E.ΔAC_pos]
  obtain ⟨q, rfl⟩ : ∃ q, T = 4 * q + 1 := ⟨T / 4, by omega⟩
  have hq : (4 * q + 1 + 1 - 1) / 4 = q := by omega
  rw [hq] at hle hsl
  refine h.not_voted ?_
  rw [hsl]
  refine e3.trans (voted_after_tick hc hℓ h1 h2 (le_antisymm hle h5) ?_)
  have := h.joined
  unfold AC.joined at this ⊢
  rwa [e4] at this

/-- **A message or a block keeps the locks and the last vote the same.** `m` is the node here once
it has noted what the call brings. -/
theorem receipt (hc : Faithful S rho on) (hℓ : (simTraceAt S rho hn).CallAt y k (.ac ℓ))
    (hcall : (∃ x, ℓ.call = .message x) ∨ ∃ B, ℓ.call = .block B)
    (hw : Within E T ((simTraceAt S rho hn).time k))
    (known : SameKnown ((simTraceAt S rho hn).state y k) m.known)
    (times : SameTimes c Y η (noted S rho hn y k ℓ) m)
    (locks : SameLocks c Y η ((simTraceAt S rho hn).state y k) T m)
    (voted : SameVoted ((simTraceAt S rho hn).state y k) m) :
    let m' := ((ℓ.emits.map (·.msg)).map (voteCall S rho hn)).foldl (TodayCalls.State.take T)
      (m.tryEarly T)
    SameLocks c Y η ((simTraceAt S rho hn).state y (k + 1)) T m' ∧
      SameVoted ((simTraceAt S rho hn).state y (k + 1)) m' ∧ (∀ e ∈ ℓ.emits, ∀ s,
        e.msg.slot = s + 1 →
          Casts s ((simTraceAt S rho hn).state y k) e.readPoint (m.tryEarly T)) ∧
      (⟨((simTraceAt S rho hn).state y (k + 1)).ac.latestConfirmed⟩ : Name S rho hn) =
        recordCalls T (m.tryEarly T)
          (renewsTo m T ⟨((simTraceAt S rho hn).state y k).ac.latestConfirmed⟩)
            ((ℓ.emits.map (·.msg)).map (voteCall S rho hn)) := by
  classical
  intro m'
  have h1 : ℓ.call ≠ .restart := by
    rcases hcall with ⟨x, h⟩ | ⟨B, h⟩ <;> rw [h] <;> exact nofun
  have h2 : ℓ.call ≠ .tick := by
    rcases hcall with ⟨x, h⟩ | ⟨B, h⟩ <;> rw [h] <;> exact nofun
  have h0 := simTraceAt_time_nonneg S rho hn hc.valid k
  have hy := simTraceAt_call_honest S rho hn hc.valid hℓ
  have hle : ∀ i < k, (simTraceAt S rho hn).time i ≤ (simTraceAt S rho hn).time k :=
    fun i hi => simTraceAt_time_mono S rho hn hc.valid hi.le
  have hres : (((simTraceAt S rho hn).state y (k + 1)).ac, ℓ.emits) =
      AC.tryVote (par E S hn) y (checked S rho hn y k ℓ)
        ((simTraceAt S rho hn).state y k).fg.toFrame ((simTraceAt S rho hn).time k) := by
    rw [call_result hc hℓ]
    dsimp only [checked, noted]
    rcases hcall with ⟨x, h⟩ | ⟨B, h⟩ <;> rw [h] <;> rfl
  obtain ⟨q1, q2, q3, -⟩ := received_same (A := ((simTraceAt S rho hn).state y k).ac)
    (t := (simTraceAt S rho hn).time k) ℓ.call
  obtain ⟨p1, p2, p3, p4, p5⟩ := optConf_same (A := (noted S rho hn y k ℓ).ac)
    (Φ := ((simTraceAt S rho hn).state y k).fg.toFrame) (t := (simTraceAt S rho hn).time k)
  have hholds := holds_received hc hℓ hw.2
  have hsees := sees hc h0 hle hy known
  have hfacts := noted_facts c Y η hc hℓ (hcall.imp_right .inl)
  have hin (j : Nat) (hj : (simTraceAt S rho hn).time k < countTime E j) :
      LocksIn rho on j (noted S rho hn y k ℓ).ac := (kept_at hc y k j hj).congr q1 q2
  -- first both check whether they can confirm a block early
  have hcheck : SameLocks c Y η { (simTraceAt S rho hn).state y k with
      ac := checked S rho hn y k ℓ } T (m.confirm T) :=
    check_same (n := noted S rho hn y k ℓ) hc h0 hw
      ⟨known.chains, known.root, known.justified, known.greatest⟩ times hsees (fun _ => hholds)
        hfacts.2 (committee_size c Y η hc) (locks.congr q1 q2 rfl rfl)
          (hin T (hw.2.trans_le (time_le (by omega))))
  have hrec : (⟨(checked S rho hn y k ℓ).latestConfirmed⟩ : Name S rho hn) =
      renewsTo m T ⟨((simTraceAt S rho hn).state y k).ac.latestConfirmed⟩ := by
    refine (record_check (n := noted S rho hn y k ℓ) hc h0 hw
      ⟨known.chains, known.root, known.justified, known.greatest⟩ times hsees (fun _ => hholds)
        hfacts.2 (committee_size c Y η hc) (locks.congr q1 q2 rfl rfl)
          (hin T (hw.2.trans_le (time_le (by omega))))).trans (congrArg _ (Name.ext ?_))
    exact received_record ℓ.call
  obtain ⟨l, hl⟩ := TodayCalls.confirm_eq m T
  have hvoted : SameVoted { (simTraceAt S rho hn).state y k with
      ac := checked S rho hn y k ℓ } (m.confirm T) := by
    rw [hl]
    exact fun s' => (voted s').trans (iff_of_eq (congrArg (· = _) (p4.trans q3).symm))
  by_cases hT : T % 4 = 1 ∧ 5 ≤ T
  · obtain ⟨s, rfl⟩ : ∃ s, T = 4 * s + 5 := ⟨T / 4 - 1, by omega⟩
    have hk' : SameKnown ((simTraceAt S rho hn).state y k) (m.confirm (4 * s + 5)).known := by
      rw [hl]
      exact known
    have ht' : SameTimes c Y η (noted S rho hn y k ℓ) (m.confirm (4 * s + 5)) := by
      rw [hl]
      exact ⟨times.votes, times.came, times.since⟩
    have hlook := looks_at hc hℓ (s := s) ((hw.slot h0).trans (by omega))
      (hcall.imp_right .inl) p1 p2 p5 (fun _ => hholds) hk' ht'
        (LocksIn.check hc.optimistic hsees
          (hin s (hw.2.trans (time_next (E := E) (4 * s + 5)))) _) hcheck hvoted
    have := hlook.early hc y hw
    rw [← tryEarly_check, ← hres] at this
    obtain ⟨P, ⟨e1, e2, e3, e5⟩, g1, g2, g3, ⟨v, l', e4⟩, h | ⟨h5, hC, e, hR, ⟨he, -⟩, h⟩⟩ :=
      this
    · have e5 : P.latestConfirmed = (checked S rho hn y k ℓ).latestConfirmed := e5
      obtain ⟨u1, u2⟩ := Prod.mk.inj h
      have hm : m' = m.tryEarly (4 * s + 5) := by
        change ((ℓ.emits.map _).map _).foldl _ _ = _
        rw [u2]
        rfl
      rw [hm]
      subst u1
      refine ⟨g2.congr rfl rfl rfl rfl, g3, fun e he => absurd (u2 ▸ he) List.not_mem_nil, ?_⟩
      rw [u2, ← hrec]
      exact Name.ext e5
    · obtain ⟨u1, u2⟩ := Prod.mk.inj h
      have hm : m' = (m.tryEarly (4 * s + 5)).take (4 * s + 5) (voteCall S rho hn e.msg) := by
        change ((ℓ.emits.map _).map _).foldl _ _ = _
        rw [u2]
        rfl
      have hent : ((simTraceAt S rho hn).state y (k + 1)).ac.entries =
          (AC.admitVote (par E S hn) P ((simTraceAt S rho hn).time k) e.msg).entries := by
        rw [u1]
        exact optConf_same.1
      have hkn : (m.tryEarly (4 * s + 5)).known = m.known := by rw [e4, hl]
      have hst : SameTimes c Y η { (simTraceAt S rho hn).state y k with ac := P }
          (m.tryEarly (4 * s + 5)) := by
        have := SameTimes.congr (n := noted S rho hn y k ℓ) times (e1.trans p1) (e2.trans p2)
          (e3.trans p5)
        rw [e4, hl]
        exact ⟨this.votes, this.came, this.since⟩
      have hpl := pools hc k (y := y) (hn := hn)
        fun j hj _ => simTraceAt_time_mono S rho hn hc.valid (Nat.le_of_lt hj)
      have := own_vote hc h0 hw (n := (simTraceAt S rho hn).state y k) (hkn ▸ known)
        (hkn ▸ hsees) hst (fun _ => Holds.congr (n := noted S rho hn y k ℓ) hholds
          (e1.trans p1) (e2.trans p2)) (Pools.congr (pools_received hc ℓ) (e1.trans p1)) g1 g2 g3
            e.msg (fun σ v hv => pool_committee c Y η hc h0 hy (k := k + 1)
              (fun i hi => simTraceAt_time_mono S rho hn hc.valid (Nat.lt_succ_iff.1 hi))
                (by rwa [pool_congr hent])) (.inr (h5.trans (by omega)))
      rw [hm]
      refine ⟨this.1.congr (congrArg _ u1) (congrArg _ u1) rfl rfl, fun s' => ?_, ?_, ?_⟩
      · rw [u1]
        exact this.2.1 s'
      · intro e' he' s' hs'
        obtain rfl := List.mem_singleton.1 (u2 ▸ he')
        obtain rfl : s' = s := by omega
        rw [hR]
        exact ⟨hC.settles, hC.agree, hC.settled⟩
      · rw [u1, u2, ← hrec, ← e5]
        exact this.2.2
  · rw [AC.tryVote_wait (waits hc hℓ h1 h2 hw hT)] at hres
    obtain ⟨u1, u2⟩ := Prod.mk.inj hres
    have hm : m' = m.confirm T := by
      change ((ℓ.emits.map _).map _).foldl _ _ = _
      rw [u2]
      refine (tryEarly_check m T).trans (ite_eq_right ?_)
      rintro ⟨h3, h4, -⟩
      have := h4.1
      omega
    rw [hm]
    refine ⟨hcheck.congr (congrArg _ u1) (congrArg _ u1) rfl rfl, fun s' => ?_,
      fun e he => absurd (u2 ▸ he) List.not_mem_nil, ?_⟩
    · rw [u1]
      exact hvoted s'
    · rw [u1, u2]
      exact hrec

end Look

/-! ## The three kinds of calls -/

section Calls

variable [Ordered S rho hn] {c Y η : Time} {v : V} {k T : Nat}
  {m : TodayCalls.State (protocol S rho hn c Y η on)}
  {ℓ : ACLabel (goldilocksNode (params (E := E) S hn))}

omit [Ordered S rho hn] in
private theorem callsOf_label (hℓ : (simTraceAt S rho hn).label k = some (.ac ℓ)) :
    callsOf S rho hn k = (match ℓ.call with
      | .restart => [.restart]
      | .message x => [voteCall S rho hn x]
      | _ => []) ++ (ℓ.emits.map (·.msg)).map (voteCall S rho hn) := by
  unfold callsOf
  rw [hℓ, List.map_map]
  rfl

/-- A block can only raise the root and add to the blocks, and then fewer locks matter. -/
theorem SameLocks.grow {n n' : NodeState (goldilocksNode (par E S hn))}
    {m' : TodayCalls.State (protocol S rho hn c Y η on)} (h : SameLocks c Y η n T m)
    (h1 : n'.ac = n.ac) (h2 : m'.locks = m.locks) (hr : m.known.root ≤ m'.known.root)
    (hc : m.known.chains ⊆ m'.known.chains) : SameLocks c Y η n' T m' where
  fast i L hL hl hk := by rw [h1, h2]; exact h.fast i L (hr.trans hL) hl hk
  slow i x C hC hL hl := by rw [h1, h2]; exact h.slow i x C hC (hr.trans hL) hl
  passed i L hL := by
    rw [h2] at hL
    obtain ⟨q1, q2⟩ := h.passed i L hL
    exact ⟨q1.imp_right fun h => h.imp_right fun h => h.trans_le hr, hc q2⟩
  results i hi := by rw [h1, h2]; exact h.results i hi

/-- **A block**, as `CallsAgree.block` asks. -/
theorem vote_block (hc : Faithful S rho on) {B : TBlock E S hn} (hT : InStep S rho hn v T k)
    (ha : (simTraceAt S rho hn).AcceptAt (rho.ownKey v) k B)
    (h : Agree c Y η ((simTraceAt S rho hn).state (rho.ownKey v) k) T m) :
    let m' := (.block ⟨B.root⟩ :: callsOf S rho hn (k + 1)).foldl (TodayCalls.State.take T) m
    SameLocks c Y η ((simTraceAt S rho hn).state (rho.ownKey v) (k + 2)) T m' ∧
      SameVoted ((simTraceAt S rho hn).state (rho.ownKey v) (k + 2)) m' ∧
        (∀ ℓ, (simTraceAt S rho hn).CallAt (rho.ownKey v) (k + 1) (.ac ℓ) → ∀ e ∈ ℓ.emits, ∀ s,
          e.msg.slot = s + 1 → Casts s ((simTraceAt S rho hn).state (rho.ownKey v) (k + 1))
            e.readPoint (m.take T (.block ⟨B.root⟩))) ∧
          (⟨((simTraceAt S rho hn).state (rho.ownKey v) (k + 2)).ac.latestConfirmed⟩ :
            Name S rho hn) = recordCalls T m
              ⟨((simTraceAt S rho hn).state (rho.ownKey v) k).ac.latestConfirmed⟩
                (.block ⟨B.root⟩ :: callsOf S rho hn (k + 1)) := by
  classical
  have hw := hT.within fun ⟨ℓ, hℓ, _⟩ => absurd (ha.2.symm.trans hℓ.2) (by simp)
  obtain ⟨ℓ, hℓ, hb, ht⟩ := accept_next hc ha
  have hac : ((simTraceAt S rho hn).state (rho.ownKey v) (k + 1)).ac = _ :=
    ac_same hc fun ℓ hℓ => absurd (ha.2.symm.trans hℓ.2) (by simp)
  obtain ⟨l1, l2⟩ := learn_grows (text S rho hn) m.known ⟨B.root⟩
  let m₁ : TodayCalls.State (protocol S rho hn c Y η on) := { m with
    known := TodayCalls.learn (text S rho hn) m.known ⟨B.root⟩
    came := Function.update m.came ⟨B.root⟩ T }
  have e : m.take T (.block ⟨B.root⟩) = m₁.tryEarly T := ite_eq_right
    (show ¬ TodayCalls.Refuses (protocol S rho hn c Y η on).text m.known _ _ from
      not_refuses hc hT ha h.known)
  have hcalls : callsOf S rho hn (k + 1) = (ℓ.emits.map (·.msg)).map (voteCall S rho hn) := by
    rw [callsOf_label hℓ.2, hb]
    rfl
  intro m'
  have hm' : m' = ((ℓ.emits.map (·.msg)).map (voteCall S rho hn)).foldl (TodayCalls.State.take T)
      (m₁.tryEarly T) := by
    change (callsOf S rho hn (k + 1)).foldl _ (m.take T _) = _
    rw [e, hcalls]
  rw [hm', e]
  refine And.imp_right (And.imp_right (And.imp (fun key ℓ' hℓ' => by
    cases Option.some.inj (hℓ.2.symm.trans hℓ'.2)
    exact key) fun key => by
      refine key.trans ?_
      change _ = recordCalls T (m.take T (.block ⟨B.root⟩)) (recordCall T m _ _) _
      unfold recordCall
      rw [e, hcalls, hac]
      obtain ⟨v', l', e'⟩ := tryEarly_eq m₁ T
      rw [e']
      exact congrArg (fun C => recordCalls _ _ C _) (renewsTo_congr (m' := m₁)
        (m := { m₁ with voted := v', locks := m.locks }) rfl rfl rfl rfl rfl)))
      (receipt hc hℓ (.inr ⟨B, hb⟩) (ht ▸ hw) (known_learn hc ha h.known) ⟨?_, ?_, ?_⟩
      (h.locks.grow hac rfl l2 (l1.symm ▸ Set.subset_insert _ _)) ?_)
  · dsimp only [noted]
    rw [hb, hac]
    exact h.seen.votes
  · dsimp only [noted]
    rw [hb, hac, ht]
    intro a ha' hra T' hT'
    change a ∈ (TodayCalls.learn (text S rho hn) m.known ⟨B.root⟩).chains at ha'
    rw [l1] at ha'
    change Function.update m.came _ T a ≤ T' ↔
      Function.update ((simTraceAt S rho hn).state (rho.ownKey v) k).ac.blockStamp B.root _ _ < _
    by_cases hab : a = ⟨B.root⟩
    · subst hab
      rw [Function.update_self, Function.update_self, etime_lt]
      exact hw.le_iff
    · rw [Function.update_of_ne hab, Function.update_of_ne fun h => hab (Name.ext h)]
      exact h.seen.came a (ha'.resolve_left hab) (l2.trans hra) T' hT'
  · dsimp only [noted]
    rw [hb, hac]
    exact h.seen.since
  · intro s
    rw [hac]
    exact h.seen.voted s

/-- **Any other call but the tick**, as `CallsAgree.other` asks. -/
theorem vote_other (hc : Faithful S rho on) (hT : InStep S rho hn v T k)
    (hno : ∀ B, ¬ (simTraceAt S rho hn).AcceptAt (rho.ownKey v) k B)
    (hl : ∀ ℓ, (simTraceAt S rho hn).label k = some (.ac ℓ) →
      ℓ.call ≠ .tick ∧ ∀ B, ℓ.call ≠ .block B)
    (h : Agree c Y η ((simTraceAt S rho hn).state (rho.ownKey v) k) T m) :
    let m' := (callsOf S rho hn k).foldl (TodayCalls.State.take T) m
    SameLocks c Y η ((simTraceAt S rho hn).state (rho.ownKey v) (k + 1)) T m' ∧
      SameVoted ((simTraceAt S rho hn).state (rho.ownKey v) (k + 1)) m' ∧
        (∀ ℓ x, (simTraceAt S rho hn).label k = some (.ac ℓ) → ℓ.call = .message x →
          ∀ e ∈ ℓ.emits, ∀ s, e.msg.slot = s + 1 →
            Casts s ((simTraceAt S rho hn).state (rho.ownKey v) k) e.readPoint
              (m.take T (voteCall S rho hn x))) ∧
          (⟨((simTraceAt S rho hn).state (rho.ownKey v) (k + 1)).ac.latestConfirmed⟩ :
            Name S rho hn) = recordCalls T m
              ⟨((simTraceAt S rho hn).state (rho.ownKey v) k).ac.latestConfirmed⟩
                (callsOf S rho hn k) := by
  intro m'
  by_cases hx : ∃ ℓ, (simTraceAt S rho hn).CallAt (rho.ownKey v) k (.ac ℓ)
  swap
  · have e : callsOf S rho hn k = [] := by
      unfold callsOf
      split
      · next B hB => exact absurd ⟨hT.1, hB⟩ (hno B)
      · next ℓ hℓ => exact absurd ⟨ℓ, hT.1, hℓ⟩ hx
      · rfl
    have e' := ac_same hc fun ℓ hℓ => hx ⟨ℓ, hℓ⟩
    rw [show m' = m by change (callsOf S rho hn k).foldl _ _ = _; rw [e]; rfl]
    exact ⟨h.locks.grow e' rfl le_rfl subset_rfl, fun s => by rw [e']; exact h.seen.voted s,
      fun ℓ _ hℓ => absurd ⟨ℓ, hT.1, hℓ⟩ hx, by rw [e, e']; rfl⟩
  obtain ⟨ℓ, hℓ⟩ := hx
  obtain ⟨h1, h2⟩ := hl ℓ hℓ.2
  have hcalls := callsOf_label hℓ.2
  have hres := call_result hc hℓ
  -- a call that is no vote coming in
  have none (hcall : ∀ x, ℓ.call ≠ .message x) : ∀ ℓ' x,
      (simTraceAt S rho hn).label k = some (.ac ℓ') → ℓ'.call = .message x → ∀ e ∈ ℓ'.emits, ∀ s,
        e.msg.slot = s + 1 → Casts s ((simTraceAt S rho hn).state (rho.ownKey v) k) e.readPoint
          (m.take T (voteCall S rho hn x)) := fun ℓ' x hℓ' hx => by
    cases Option.some.inj (hℓ.2.symm.trans hℓ')
    exact absurd hx (hcall x)
  -- a call that does nothing
  have idle (hcall : ℓ.call = .proposal ∨ ℓ.call = .toFG) :
      SameLocks c Y η ((simTraceAt S rho hn).state (rho.ownKey v) (k + 1)) T m' ∧
        SameVoted ((simTraceAt S rho hn).state (rho.ownKey v) (k + 1)) m' ∧
          (⟨((simTraceAt S rho hn).state (rho.ownKey v) (k + 1)).ac.latestConfirmed⟩ :
            Name S rho hn) = recordCalls T m
              ⟨((simTraceAt S rho hn).state (rho.ownKey v) k).ac.latestConfirmed⟩
                (callsOf S rho hn k) := by
    have hres : (((simTraceAt S rho hn).state (rho.ownKey v) (k + 1)).ac, ℓ.emits) =
        (((simTraceAt S rho hn).state (rho.ownKey v) k).ac, []) := by
      rw [hres]
      rcases hcall with h | h <;> rw [h] <;> rfl
    obtain ⟨e1, e2⟩ := Prod.mk.inj hres
    have hm : m' = m := by
      change (callsOf S rho hn k).foldl _ _ = _
      rw [hcalls, e2]
      rcases hcall with h | h <;> rw [h] <;> rfl
    rw [hm]
    refine ⟨h.locks.grow e1 rfl le_rfl subset_rfl, fun s => by rw [e1]; exact h.seen.voted s, ?_⟩
    rw [hcalls, e2, e1]
    rcases hcall with h | h <;> rw [h] <;> rfl
  cases hcall : ℓ.call with
  | tick => exact absurd hcall h1
  | block B => exact absurd hcall (h2 B)
  | proposal =>
    obtain ⟨i1, i2, i3⟩ := idle (.inl hcall)
    exact ⟨i1, i2, none (by rw [hcall]; exact nofun), i3⟩
  | toFG =>
    obtain ⟨i1, i2, i3⟩ := idle (.inr hcall)
    exact ⟨i1, i2, none (by rw [hcall]; exact nofun), i3⟩
  | restart =>
    rw [hcall] at hres hcalls
    obtain ⟨e1, e2⟩ := Prod.mk.inj hres
    have hm : m' = m.take T .restart := by
      change (callsOf S rho hn k).foldl _ _ = _
      rw [hcalls, e2]
      rfl
    rw [hm]
    refine ⟨(locks_restart h.locks (rho.ownKey v) T).congr (congrArg _ e1) (congrArg _ e1) rfl rfl,
      fun s => ?_, none (by rw [hcall]; exact nofun), ?_⟩
    · rw [e1]
      change 0 = s + 1 ↔ (-1 : Int) = _
      omega
    · rw [e1, hcalls, e2]
      exact (record_restart m T _).symm
  | message x =>
    have hw := hT.within fun ⟨ℓ', hℓ', hr⟩ => by
      cases Option.some.inj (hℓ.2.symm.trans hℓ'.2)
      cases hcall.symm.trans hr
    obtain ⟨w, hw'⟩ := take_vote m T x
    have hm : m' = ((ℓ.emits.map (·.msg)).map (voteCall S rho hn)).foldl (TodayCalls.State.take T)
        (({ m with votes := w }).tryEarly T) := by
      change (callsOf S rho hn k).foldl _ _ = _
      rw [hcalls, hcall, ← hw']
      rfl
    rw [hm]
    have hp := pools hc k (y := rho.ownKey v) (hn := hn)
      fun j hj _ => simTraceAt_time_mono S rho hn hc.valid (Nat.le_of_lt hj)
    have hv := SameVotes.admit (simTraceAt_time_nonneg S rho hn hc.valid k) hw hp h.seen.votes x
    rw [hw', tryEarly_votes] at hv
    refine And.imp_right (And.imp_right (And.imp (fun key ℓ' x' hℓ' hx' => by
      cases Option.some.inj (hℓ.2.symm.trans hℓ')
      cases hcall.symm.trans hx'
      rw [hw']
      exact key) fun key => by
        refine key.trans ?_
        rw [hcalls, hcall]
        change _ = recordCalls T (m.take T (voteCall S rho hn x)) (recordCall T m _ _) _
        unfold recordCall
        rw [hw']
        obtain ⟨v', l', e'⟩ := tryEarly_eq { m with votes := w } T
        rw [e']
        refine congrArg (fun C => recordCalls _ _ C _) ?_
        exact renewsTo_congr rfl rfl rfl rfl rfl))
        (receipt hc hℓ (.inl ⟨x, hcall⟩) hw h.known ⟨?_, ?_, ?_⟩
        (h.locks.congr rfl rfl rfl rfl) h.seen.voted)
    · dsimp only [noted]
      rw [hcall]
      exact hv
    · dsimp only [noted]
      rw [hcall]
      dsimp only [received]
      rw [AC.admitVote_state]
      exact h.seen.came
    · dsimp only [noted]
      rw [hcall]
      dsimp only [received]
      rw [AC.admitVote_state]
      exact h.seen.since

/-- **The tick**, as `CallsAgree.tick` asks: at the end of step `T` both vote, count or do
nothing. -/
theorem vote_tick (hc : Faithful S rho on)
    (hℓ : (simTraceAt S rho hn).CallAt (rho.ownKey v) k (.ac ℓ))
    (hcall : ℓ.call = .tick) (ht : (simTraceAt S rho hn).time k = time E T)
    (h : Agree c Y η ((simTraceAt S rho hn).state (rho.ownKey v) k) T m) :
    let m' := (callsOf S rho hn k).foldl (TodayCalls.State.take (T + 1)) (m.act T)
    SameLocks c Y η ((simTraceAt S rho hn).state (rho.ownKey v) (k + 1)) (T + 1) m' ∧
      SameVoted ((simTraceAt S rho hn).state (rho.ownKey v) (k + 1)) m' ∧ (∀ e ∈ ℓ.emits, ∀ s,
        e.msg.slot = s + 1 →
          Casts s ((simTraceAt S rho hn).state (rho.ownKey v) k) e.readPoint (m.act T)) ∧
      (¬ (T % 4 = 2 ∧ 6 ≤ T) →
        (⟨((simTraceAt S rho hn).state (rho.ownKey v) (k + 1)).ac.latestConfirmed⟩ :
          Name S rho hn) = recordCalls (T + 1) (m.act T)
            ⟨((simTraceAt S rho hn).state (rho.ownKey v) k).ac.latestConfirmed⟩
              (callsOf S rho hn k)) := by
  classical
  intro m'
  have h0 := simTraceAt_time_nonneg S rho hn hc.valid k
  have hy := simTraceAt_call_honest S rho hn hc.valid hℓ
  have hle : ∀ i < k, (simTraceAt S rho hn).time i ≤ (simTraceAt S rho hn).time k :=
    fun i hi => simTraceAt_time_mono S rho hn hc.valid hi.le
  have hsl : (par E S hn).slot ((simTraceAt S rho hn).time k) = T / 4 := by
    rw [ht, slot_time S hn]
  have hcalls := callsOf_label hℓ.2
  rw [hcall] at hcalls
  have hres := call_result hc hℓ
  rw [hcall] at hres
  have hres : (((simTraceAt S rho hn).state (rho.ownKey v) (k + 1)).ac, ℓ.emits) =
    AC.acOnTick (par E S hn) _ _ _ _ := hres
  have htimes : SameTimes c Y η ((simTraceAt S rho hn).state (rho.ownKey v) k) m :=
    ⟨h.seen.votes, h.seen.came, h.seen.since⟩
  have hsees := sees hc h0 hle hy h.known
  have hpl := pools hc k (y := rho.ownKey v) (hn := hn)
    fun j hj _ => simTraceAt_time_mono S rho hn hc.valid (Nat.le_of_lt hj)
  -- what follows from the state after the tick, if it casts no vote
  have finish {A : AC.ACState (par E S hn).n}
      (hr : (((simTraceAt S rho hn).state (rho.ownKey v) (k + 1)).ac, ℓ.emits) = (A, []))
      (h1 : SameLocks c Y η { (simTraceAt S rho hn).state (rho.ownKey v) k with ac := A } T
        (m.act T))
      (h2 : SameVoted { (simTraceAt S rho hn).state (rho.ownKey v) k with ac := A } (m.act T))
      (h4 : ¬ (T % 4 = 2 ∧ 6 ≤ T) →
        A.latestConfirmed = ((simTraceAt S rho hn).state (rho.ownKey v) k).ac.latestConfirmed) :
      SameLocks c Y η ((simTraceAt S rho hn).state (rho.ownKey v) (k + 1)) (T + 1) m' ∧
        SameVoted ((simTraceAt S rho hn).state (rho.ownKey v) (k + 1)) m' ∧ (∀ e ∈ ℓ.emits, ∀ s,
          e.msg.slot = s + 1 →
            Casts s ((simTraceAt S rho hn).state (rho.ownKey v) k) e.readPoint (m.act T)) ∧
            (¬ (T % 4 = 2 ∧ 6 ≤ T) →
              (⟨((simTraceAt S rho hn).state (rho.ownKey v) (k + 1)).ac.latestConfirmed⟩ :
                Name S rho hn) = recordCalls (T + 1) (m.act T)
                  ⟨((simTraceAt S rho hn).state (rho.ownKey v) k).ac.latestConfirmed⟩
                    (callsOf S rho hn k)) := by
    obtain ⟨u1, u2⟩ := Prod.mk.inj hr
    subst u1
    have : m' = m.act T := by
      change (callsOf S rho hn k).foldl _ _ = _
      rw [hcalls, u2]
      rfl
    rw [this]
    have h3 : SameLocks c Y η ((simTraceAt S rho hn).state (rho.ownKey v) (k + 1)) T (m.act T) :=
      h1.congr rfl rfl rfl rfl
    refine ⟨h3.mono T.le_succ, h2, fun e he => absurd (u2 ▸ he) List.not_mem_nil, fun h5 => ?_⟩
    rw [hcalls, u2]
    exact Name.ext (h4 h5)
  -- and if it does: then the own vote comes in at once
  have own {A : AC.ACState (par E S hn).n} {e : (goldilocksNode (par E S hn)).Em}
      (hr : (((simTraceAt S rho hn).state (rho.ownKey v) (k + 1)).ac, ℓ.emits) =
        (AC.optimisticConfirmation (par E S hn) (AC.admitVote (par E S hn) A
          ((simTraceAt S rho hn).time k) e.msg) ((simTraceAt S rho hn).state (rho.ownKey v)
            k).fg.toFrame ((simTraceAt S rho hn).time k), [e]))
      (he : T % 4 = 1)
      (e1 : A.entries = ((simTraceAt S rho hn).state (rho.ownKey v) k).ac.entries)
      (e2 : A.blockStamp = ((simTraceAt S rho hn).state (rho.ownKey v) k).ac.blockStamp)
      (e3 : A.restartTime = ((simTraceAt S rho hn).state (rho.ownKey v) k).ac.restartTime)
      (e5 : A.latestConfirmed =
        ((simTraceAt S rho hn).state (rho.ownKey v) k).ac.latestConfirmed)
      (e4 : ∃ v l, m.act T = { m with voted := v, locks := l }) {i : Nat}
      (hin : LocksIn rho on i A)
      (h1 : SameLocks c Y η { (simTraceAt S rho hn).state (rho.ownKey v) k with ac := A } T
        (m.act T))
      (h2 : SameVoted { (simTraceAt S rho hn).state (rho.ownKey v) k with ac := A } (m.act T))
      (hC : ∀ s, e.msg.slot = s + 1 →
        Casts s ((simTraceAt S rho hn).state (rho.ownKey v) k) e.readPoint (m.act T)) :
      SameLocks c Y η ((simTraceAt S rho hn).state (rho.ownKey v) (k + 1)) (T + 1) m' ∧
        SameVoted ((simTraceAt S rho hn).state (rho.ownKey v) (k + 1)) m' ∧ (∀ e ∈ ℓ.emits, ∀ s,
          e.msg.slot = s + 1 →
            Casts s ((simTraceAt S rho hn).state (rho.ownKey v) k) e.readPoint (m.act T)) ∧
            (¬ (T % 4 = 2 ∧ 6 ≤ T) →
              (⟨((simTraceAt S rho hn).state (rho.ownKey v) (k + 1)).ac.latestConfirmed⟩ :
                Name S rho hn) = recordCalls (T + 1) (m.act T)
                  ⟨((simTraceAt S rho hn).state (rho.ownKey v) k).ac.latestConfirmed⟩
                    (callsOf S rho hn k)) := by
    obtain ⟨u1, u2⟩ := Prod.mk.inj hr
    obtain ⟨w, l, e4⟩ := e4
    have hm : m' = (m.act T).take (T + 1) (voteCall S rho hn e.msg) := by
      change (callsOf S rho hn k).foldl _ _ = _
      rw [hcalls, u2]
      rfl
    have hent : ((simTraceAt S rho hn).state (rho.ownKey v) (k + 1)).ac.entries =
        (AC.admitVote (par E S hn) A ((simTraceAt S rho hn).time k) e.msg).entries := by
      rw [u1]
      exact optConf_same.1
    have hw : Within E (T + 1) ((simTraceAt S rho hn).time k) :=
      ⟨(time_step T).le.trans ht.ge, ht.trans_lt (time_next T)⟩
    have hkn : (m.act T).known = m.known := by rw [e4]
    have hst : SameTimes c Y η { (simTraceAt S rho hn).state (rho.ownKey v) k with ac := A }
        (m.act T) := by
      have := htimes.congr e1 e2 e3
      rw [e4]
      exact ⟨this.votes, this.came, this.since⟩
    have := own_vote hc h0 hw (n := (simTraceAt S rho hn).state (rho.ownKey v) k) (hkn ▸ h.known)
      (hkn ▸ hsees) hst (fun hj => ?_) (hpl.congr e1) hin (h1.mono T.le_succ) h2
        e.msg (fun σ v' hv => pool_committee c Y η hc h0 hy (k := k + 1)
          (fun i hi => simTraceAt_time_mono S rho hn hc.valid (Nat.lt_succ_iff.1 hi))
            (by rwa [pool_congr hent])) (.inl (by omega))
    · rw [hm]
      refine ⟨this.1.congr (congrArg _ u1) (congrArg _ u1) rfl rfl, fun s' => ?_, ?_, fun _ => ?_⟩
      · rw [u1]
        exact this.2.1 s'
      · intro e' he'
        obtain rfl := List.mem_singleton.1 (u2 ▸ he')
        exact hC
      · rw [u1, hcalls, u2, ← e5]
        exact this.2.2
    · have hh := holds_tick hc hℓ hcall ht (by
        unfold AC.joined at hj ⊢
        rwa [← e3])
      refine Holds.congr ?_ e1 e2
      obtain ⟨⟨t, ht', q1⟩, q2, q3, q4, q5, q6, q7⟩ := hh
      exact ⟨⟨t, ht'.trans (time_next T), q1⟩, fun A hA => ⟨(q2 A hA).1.trans
        (etime_lt.2 (time_next T)), (q2 A hA).2⟩, q3, q4, q5, q6, q7⟩
  have hts (d : Nat) := ts_time (E := E) S hn (T / 4) d
  have hd : (0 : Time) < (par E S hn).Δ := E.ΔAC_pos
  have hcases := onTick_cases (y := rho.ownKey v)
    (A := ((simTraceAt S rho hn).state (rho.ownKey v) k).ac)
    (Φ := ((simTraceAt S rho hn).state (rho.ownKey v) k).fg.toFrame)
    (t := (simTraceAt S rho hn).time k)
  by_cases h1 : T % 4 = 1 ∧ 5 ≤ T
  · -- the vote
    obtain ⟨s, rfl⟩ : ∃ s, T = 4 * s + 5 := ⟨T / 4 - 1, by omega⟩
    have hn' : noted S rho hn (rho.ownKey v) k ℓ =
        (simTraceAt S rho hn).state (rho.ownKey v) k := by
      dsimp only [noted]
      rw [hcall]
      rfl
    have hl := looks_at (m := m) hc hℓ (s := s) (hsl.trans (by omega)) (.inr (.inr hcall))
      (A := ((simTraceAt S rho hn).state (rho.ownKey v) k).ac) (by rw [hn']) (by rw [hn'])
        (by rw [hn']) (by rw [hn']; exact fun hj => holds_tick hc hℓ hcall ht hj) h.known
          (hn' ▸ htimes) (kept_at hc _ k s (ht.trans_lt (time_next _))) h.locks h.seen.voted
    have hdl : (simTraceAt S rho hn).time k = (par E S hn).ts ((par E S hn).slot
        ((simTraceAt S rho hn).time k)) + (par E S hn).Δ := by
      have := hts 1
      rw [Nat.cast_one, one_mul] at this
      rw [hsl, this, ht]
      exact congrArg _ (by omega)
    have hvote := hl.deadline hc (rho.ownKey v) ht
    rw [← onTick_vote hdl, ← hres] at hvote
    obtain ⟨A, ⟨e1, e2, e3, e5⟩, g1, g2, g3, e4, hr | ⟨-, hC, e, hR, ⟨he, -⟩, hr⟩⟩ := hvote
    · exact finish hr g2 g3 fun _ => e5
    · refine own hr h1.1 e1 e2 e3 e5 e4 g1 g2 g3 fun s' hs' => ?_
      obtain rfl : s' = s := by omega
      exact hR ▸ hC
  by_cases h2 : T % 4 = 2 ∧ 6 ≤ T
  · -- the count
    obtain ⟨j, rfl⟩ : ∃ j, T = 4 * j + 6 := ⟨T / 4 - 1, by omega⟩
    have hj4 : (4 * j + 6) / 4 = j + 1 := by omega
    have hjoin := joined_iff htimes (hsl.trans hj4) hj4
    have hdl : (simTraceAt S rho hn).time k = (par E S hn).ts ((par E S hn).slot
        ((simTraceAt S rho hn).time k)) + 2 * (par E S hn).Δ := by
      have := hts 2
      rw [hsl]
      refine ht.trans (Eq.trans ?_ this.symm)
      exact congrArg _ (by omega)
    rcases hcases with ⟨e, hj | hj⟩ | ⟨hj, ⟨h5, -⟩ | ⟨-, -, e⟩⟩
    · refine finish (hres.trans e) ?_ ?_ (fun h => absurd h2 h) <;>
        rw [show m.act (4 * j + 6) = m from ite_eq_right (mt hjoin.1 hj)]
      · exact h.locks
      · exact h.seen.voted
    · exact absurd ⟨hdl, by rw [hsl]; omega⟩ hj.2
    · have := hdl.symm.trans h5
      linarith
    · have hJ := hjoin.2 hj
      have hact : m.act (4 * j + 6) = m.count j := by
        unfold TodayCalls.State.act
        rw [ite_eq_left hJ, ite_eq_right (by omega), ite_eq_left (by omega)]
        exact congrArg _ (by omega)
      rw [hsl, show (4 * j + 6) / 4 - 1 = j by omega] at e
      have hsince : m.since ≤ 4 * j := by
        have := hJ.2
        omega
      have hh := holds_tick hc hℓ hcall ht hj
      have hkept := kept (hn := hn) hc (rho.ownKey v) k
      have hin : LocksIn rho on j ((simTraceAt S rho hn).state (rho.ownKey v) k).ac :=
        hkept.locks j fun i hi ℓ' hℓ' ht' => by
          refine (hle i hi).trans_eq ht |>.lt_of_ne fun he => ?_
          obtain ⟨ℓ₂, h3, h4⟩ := restart_of_tick hc hℓ hcall hi ⟨_, hℓ'⟩ (he.trans ht.symm)
          cases Option.some.inj (hℓ'.2.symm.trans h3.2)
          cases ht'.symm.trans h4
      have hsv : SavedIn m.known ((simTraceAt S rho hn).state (rho.ownKey v) k).ac :=
        ⟨hkept.neg, fun i R hR => (h.known.chains _).2 (hkept.known i R hR)⟩
      obtain ⟨h3, -⟩ := locks_count hsees h.locks hin (hsl.trans hj4) hsv
        (view_count hh h.known htimes hsince) (committee_size c Y η hc j)
      refine finish (hres.trans e) ?_ ?_ (fun h => absurd h2 h) <;> rw [hact]
      · exact h3
      · intro s
        dsimp only
        rw [AC.updateConfirmation_state]
        exact h.seen.voted s
  · -- nothing, but for a vote in slot 0
    have hact : m.act T = m := by
      unfold TodayCalls.State.act
      by_cases hJ : m.Joined T
      · have := hJ.1
        rw [ite_eq_left hJ, ite_eq_right (by omega), ite_eq_right (by omega)]
      · exact ite_eq_right hJ
    rcases hcases with ⟨e, -⟩ | ⟨-, ⟨h5, e⟩ | ⟨h5, h6, -⟩⟩
    · refine finish (hres.trans e) ?_ ?_ (fun _ => rfl) <;> rw [hact]
      · exact h.locks
      · exact h.seen.voted
    · have hT1 : T = 1 := by
        have h7 := hts 1
        rw [Nat.cast_one, one_mul] at h7
        rw [hsl, h7, ht] at h5
        have h8 := time_lt (E := E) (T := 4 * (T / 4) + 1) (T' := T + 1) (by
          have := time_step (E := E) T
          linarith [E.ΔAC_pos])
        have h9 := time_lt (E := E) (T := T) (T' := 4 * (T / 4) + 1 + 1) (by
          have := time_step (E := E) (4 * (T / 4) + 1)
          linarith [E.ΔAC_pos])
        omega
      subst hT1
      have hs0 : (par E S hn).slot ((simTraceAt S rho hn).time k) = 0 := hsl
      let A := voted S hn ((simTraceAt S rho hn).state (rho.ownKey v) k).ac
        ((simTraceAt S rho hn).state (rho.ownKey v) k).fg.toFrame ((simTraceAt S rho hn).time k)
      have hA : A.locks = _ := AC.votePoint_locks ..
      rw [hs0, ite_eq_right (lt_irrefl _)] at hA
      have g2 : SameLocks c Y η { (simTraceAt S rho hn).state (rho.ownKey v) k with ac := A } 1
          m := h.locks.congr hA voted_saved rfl rfl
      have g3 : SameVoted { (simTraceAt S rho hn).state (rho.ownKey v) k with ac := A } m := by
        intro s
        have q3 : A.votedSlot = _ := AC.votePoint_votedSlot ..
        dsimp only
        rw [q3, hs0]
        have hvo := voted_le (hn := hn) hc (rho.ownKey v) k
        rw [hs0] at hvo
        have := h.seen.voted s
        omega
      rcases tryVote_cases (y := rho.ownKey v)
        (A := ((simTraceAt S rho hn).state (rho.ownKey v) k).ac)
        (Φ := ((simTraceAt S rho hn).state (rho.ownKey v) k).fg.toFrame)
        (t := (simTraceAt S rho hn).time k) with ⟨-, q2⟩ | ⟨-, q2 | ⟨x, -, hx, q2⟩⟩
      · refine finish (hres.trans (e.trans q2)) ?_ ?_ (fun _ => rfl) <;> rw [hact]
        · exact h.locks
        · exact h.seen.voted
      · exact finish (hres.trans (e.trans q2)) (by rw [hact]; exact g2) (by rw [hact]; exact g3)
          fun _ => AC.votePoint_latestConfirmed ..
      · exact own (hres.trans (e.trans q2)) rfl (AC.votePoint_entries ..)
          (AC.votePoint_blockStamp ..) (AC.votePoint_restartTime ..)
          (AC.votePoint_latestConfirmed ..) ⟨m.voted, m.locks, hact⟩
            ((kept_at hc _ k 1 ((ht.trans_lt (time_next 1)).trans_le (time_le (by omega)))).congr
              hA voted_saved) (by rw [hact]; exact g2) (by rw [hact]; exact g3)
                fun s hs => absurd (hx.1.symm.trans hs) (by omega)
    · have h7 := hts 2
      rw [hsl] at h5 h6
      rw [show (par E S hn).ts (T / 4 : Nat) + 2 * (par E S hn).Δ = _ from h7, ht] at h5
      have h8 := time_lt (E := E) (T := 4 * (T / 4) + 2) (T' := T + 1) (by
        have := time_step (E := E) T
        linarith [E.ΔAC_pos])
      have h9 := time_lt (E := E) (T := T) (T' := 4 * (T / 4) + 2 + 1) (by
        have := time_step (E := E) (4 * (T / 4) + 2)
        linarith [E.ΔAC_pos])
      omega

end Calls

/-! ## All calls -/

variable (S rho hn)

/-- **The nodes start alike.** -/
theorem startAgrees : StartAgrees S rho hn on := by
  intro _ c Y η hc v
  obtain ⟨f, e⟩ := ac_start (S := S) (rho := rho) (hn := hn) (y := rho.ownKey v)
  obtain ⟨h1, h2, h3⟩ := times_start (S := S) (rho := rho) (hn := hn) c Y η v
  refine ⟨known_start c Y η hc v, ⟨h1, h2, h3, fun s => ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    (try rw [e])
  · change 0 = s + 1 ↔ (-1 : Int) = _
    omega
  · exact fun i L _ _ _ => ⟨fun h => h.elim, fun h => h.elim⟩
  · exact fun i x C _ _ _ => ⟨fun ⟨_, h, _⟩ => h.elim, fun ⟨_, _, h⟩ => h.elim⟩
  · exact fun i L h => h.elim
  · exact fun i _ => rfl

/-- **One call keeps a node here and today's node in agreement.** -/
theorem callsAgree : CallsAgree S rho hn on where
  block c Y η hc v T k B m hT ha h := by
    obtain ⟨h1, h2, -⟩ := vote_block hc hT ha h
    obtain ⟨t1, t2, t3⟩ := times_block hc hT ha h.known
      ⟨h.seen.votes, h.seen.came, h.seen.since⟩
    exact ⟨known_block hc hT ha h.known, ⟨t1, t2, t3, h2⟩, h1⟩
  other c Y η hc v T k m hT hno hl h := by
    obtain ⟨h1, h2, -⟩ := vote_other hc hT hno hl h
    obtain ⟨t1, t2, t3⟩ := times_other hc hT hno hl h.known
      ⟨h.seen.votes, h.seen.came, h.seen.since⟩
    exact ⟨known_other hc hT.1 hno h.known, ⟨t1, t2, t3, h2⟩, h1⟩
  tick c Y η hc v T k m ℓ hℓ hcall ht h := by
    obtain ⟨h1, h2, -⟩ := vote_tick hc hℓ hcall ht h
    obtain ⟨t1, t2, t3⟩ := times_tick hc hℓ hcall ht
      ⟨h.seen.votes, h.seen.came, h.seen.since⟩
    exact ⟨known_tick hc hℓ h.known, ⟨t1, t2, t3, h2⟩, h1⟩

end Consensus.Layers.Slots.TodayRun
end

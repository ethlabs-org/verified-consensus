module
public import ConsensusLeanTest.Layers.Slots.TodayRunVote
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
off. Then it has voted already, so this sets off nothing (`foldl_quiet`). -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Framed

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V}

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
/-- When it looks for a vote, a node keeps its votes and the times of its blocks. -/
theorem tryVote_keeps (ho : S.optimistic = false) :
    let B := (AC.tryVote (par E S hn) y A Φ t).1
    B.blockStamp = A.blockStamp ∧ ∀ s, A.pool s ⊆ B.pool s := by
  refine AC.tryVote_ind (P := fun r => r.1.blockStamp = A.blockStamp ∧
    ∀ s, A.pool s ⊆ r.1.pool s) ⟨rfl, fun _ => List.Subset.refl _⟩ (fun L _ _ _ => ?_)
      fun L _ _ _ => ?_
  · exact ⟨AC.votePoint_blockStamp .., fun s => by rw [AC.votePoint_pool]⟩
  · dsimp only
    rw [optimistic_off ho]
    refine ⟨?_, fun s => ?_⟩
    · rw [AC.admitVote_state]
      exact AC.votePoint_blockStamp ..
    · refine List.Subset.trans ?_ (admit_pool _ s)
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
theorem stamps_after (hc : Clean S rho) {y : Fin (Fintype.card V)} {k : Nat}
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
  {m : TodayCalls.State (protocol S rho hn c Y η)}
  {ℓ : ACLabel (goldilocksNode (params (E := E) S hn))}

/-- The state of today's node once it has noted what the call at cut `k` brings. -/
noncomputable abbrev noted (S : Setup) (rho : Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ Fintype.card V) (y : Fin (Fintype.card V)) (k : Nat)
    (ℓ : ACLabel (goldilocksNode (params (E := E) S hn))) :
    NodeState (goldilocksNode (par E S hn)) :=
  { (simTraceAt S rho hn).state y k with
    ac := received S E hn ((simTraceAt S rho hn).state y k).ac ((simTraceAt S rho hn).time k)
      ℓ.call }

/-- **A call up to one delay into slot `s + 1` finds both nodes ready to look for a vote**, if they
agree so far. -/
theorem looks_at (hc : Clean S rho) (hℓ : (simTraceAt S rho hn).CallAt y k (.ac ℓ))
    (hs : (par E S hn).slot ((simTraceAt S rho hn).time k) = s + 1)
    (hcall : (∃ x, ℓ.call = .message x) ∨ (∃ B, ℓ.call = .block B) ∨ ℓ.call = .tick)
    (hT : (simTraceAt S rho hn).time k ≤ time E (4 * s + 5))
    (hh : AC.joined (par E S hn) (noted S rho hn y k ℓ).ac ((simTraceAt S rho hn).time k) →
      Holds S rho hn (noted S rho hn y k ℓ) (4 * s + 5))
    (known : SameKnown ((simTraceAt S rho hn).state y k) m.known)
    (times : SameTimes c Y η (noted S rho hn y k ℓ) m)
    (locks : SameLocks c Y η ((simTraceAt S rho hn).state y k) (4 * s + 5) m)
    (voted : SameVoted ((simTraceAt S rho hn).state y k) m) :
    Looks s ((simTraceAt S rho hn).time k) (noted S rho hn y k ℓ) m := by
  have h0 := simTraceAt_time_nonneg S rho hn hc.valid k
  have hy := simTraceAt_call_honest S rho hn hc.valid hℓ
  have hle : ∀ i < k, (simTraceAt S rho hn).time i ≤ (simTraceAt S rho hn).time k :=
    fun i hi => simTraceAt_time_mono S rho hn hc.valid hi.le
  obtain ⟨e1, e2, e3, -⟩ := received_same (A := ((simTraceAt S rho hn).state y k).ac)
    (t := (simTraceAt S rho hn).time k) ℓ.call
  have hres := congrArg Prod.fst (call_result hc hℓ)
  dsimp only at hres
  -- what the call leaves has the votes and the times of what it brings
  have hafter : ((simTraceAt S rho hn).state y (k + 1)).ac.blockStamp =
      (noted S rho hn y k ℓ).ac.blockStamp ∧ ∀ σ, (noted S rho hn y k ℓ).ac.pool σ ⊆
        ((simTraceAt S rho hn).state y (k + 1)).ac.pool σ := by
    rw [hres]
    dsimp only [noted]
    rcases hcall with ⟨x, h⟩ | ⟨B, h⟩ | h <;> rw [h]
    · exact tryVote_keeps hc.optimistic
    · exact tryVote_keeps hc.optimistic
    · dsimp only [afterCall, received]
      rcases onTick_cases (y := y) (A := ((simTraceAt S rho hn).state y k).ac)
        (Φ := ((simTraceAt S rho hn).state y k).fg.toFrame) (t := (simTraceAt S rho hn).time k) with
        ⟨e, -⟩ | ⟨-, ⟨-, e⟩ | ⟨-, -, e⟩⟩ <;> rw [e]
      · exact ⟨rfl, fun _ => List.Subset.refl _⟩
      · exact tryVote_keeps hc.optimistic
      · dsimp only
        rw [AC.updateConfirmation_state]
        exact ⟨rfl, fun _ => List.Subset.refl _⟩
  refine ⟨⟨known.chains, known.root, known.justified, known.greatest⟩, times,
    locks.congr e1 e2 rfl rfl, fun s' => ?_, sees hc h0 hle hy known,
    ((kept hc y k).locks s fun i hi _ _ _ => ?_).congr e1 e2, ?_, fun σ v hv => ?_, hs, hh⟩
  · rw [voted s']
    exact iff_of_eq (congrArg (· = _) e3.symm)
  · have := time_step (E := E) (4 * s + 5)
    exact ((hle i hi).trans hT).trans_lt
      (by linarith [E.ΔAC_pos] : time E (4 * s + 5) < time E (4 * s + 5 + 1))
  · unfold StampsGrow
    rw [← hafter.1]
    exact stamps_after hc hℓ
  · exact pool_committee c Y η hc h0 hy
      (fun i hi => simTraceAt_time_mono S rho hn hc.valid (Nat.lt_succ_iff.1 hi))
      (hafter.2 σ hv)

/-- A vote that comes in sets off no vote, if the node has voted or it is not the time. -/
theorem foldl_quiet (l : List (AC.Vote (Fintype.card V))) :
    ∀ {m : TodayCalls.State (protocol S rho hn c Y η)}, T % 4 ≠ 1 ∨ m.voted = T / 4 →
      ∃ v, (l.map (voteCall S rho hn)).foldl (TodayCalls.State.take T) m =
        { m with votes := v } := by
  classical
  induction l with
  | nil => exact fun _ => ⟨_, rfl⟩
  | cons x l ih =>
    intro m hm
    have quiet : ∀ m : TodayCalls.State (protocol S rho hn c Y η), T % 4 ≠ 1 ∨ m.voted = T / 4 →
        m.tryEarly T = m := by
      intro m hm
      rw [TodayCalls.tryEarly_off]
      refine ite_eq_right ?_
      rintro ⟨h1, h2, h3, -⟩
      have := h2.1
      omega
    obtain ⟨v, hv⟩ : ∃ v, m.take T (voteCall S rho hn x) = { m with votes := v } := by
      unfold voteCall TodayCalls.State.take
      dsimp only
      split_ifs
      · exact ⟨_, quiet _ hm⟩
      · exact ⟨_, quiet _ hm⟩
    rw [List.map_cons, List.foldl_cons, hv]
    obtain ⟨v', hv'⟩ := ih (m := { m with votes := v }) hm
    exact ⟨v', hv'⟩

omit [Ordered S rho hn] in
/-- Outside the first delay of a slot no message and no block makes today's node vote. -/
theorem waits (hc : Clean S rho) (hℓ : (simTraceAt S rho hn).CallAt y k (.ac ℓ))
    (h1 : ℓ.call ≠ .restart) (h2 : ℓ.call ≠ .tick)
    (hw : Within E T ((simTraceAt S rho hn).time k)) (hT : ¬ (T % 4 = 1 ∧ 5 ≤ T))
    {L : Set AC.Lock} : ¬ AC.VoteReady (par E S hn) L (noted S rho hn y k ℓ).ac
      ((simTraceAt S rho hn).state y k).fg.toFrame ((simTraceAt S rho hn).time k) := by
  intro h
  have h0 := simTraceAt_time_nonneg S rho hn hc.valid k
  have hsl : (par E S hn).slot ((simTraceAt S rho hn).time k) = (T - 1) / 4 := hw.slot h0
  obtain ⟨-, -, e3, e4⟩ := received_same (A := ((simTraceAt S rho hn).state y k).ac)
    (t := (simTraceAt S rho hn).time k) ℓ.call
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
theorem receipt (hc : Clean S rho) (hℓ : (simTraceAt S rho hn).CallAt y k (.ac ℓ))
    (hcall : (∃ x, ℓ.call = .message x) ∨ ∃ B, ℓ.call = .block B)
    (hw : Within E T ((simTraceAt S rho hn).time k))
    (known : SameKnown ((simTraceAt S rho hn).state y k) m.known)
    (times : SameTimes c Y η (noted S rho hn y k ℓ) m)
    (locks : SameLocks c Y η ((simTraceAt S rho hn).state y k) T m)
    (voted : SameVoted ((simTraceAt S rho hn).state y k) m) :
    let m' := ((ℓ.emits.map (·.msg)).map (voteCall S rho hn)).foldl (TodayCalls.State.take T)
      (m.tryEarly T)
    SameLocks c Y η ((simTraceAt S rho hn).state y (k + 1)) T m' ∧
      SameVoted ((simTraceAt S rho hn).state y (k + 1)) m' := by
  classical
  intro m'
  have h1 : ℓ.call ≠ .restart := by
    rcases hcall with ⟨x, h⟩ | ⟨B, h⟩ <;> rw [h] <;> exact nofun
  have h2 : ℓ.call ≠ .tick := by
    rcases hcall with ⟨x, h⟩ | ⟨B, h⟩ <;> rw [h] <;> exact nofun
  have hres : (((simTraceAt S rho hn).state y (k + 1)).ac, ℓ.emits) =
      AC.tryVote (par E S hn) y (noted S rho hn y k ℓ).ac
        ((simTraceAt S rho hn).state y k).fg.toFrame ((simTraceAt S rho hn).time k) := by
    rw [call_result hc hℓ]
    dsimp only [noted]
    rcases hcall with ⟨x, h⟩ | ⟨B, h⟩ <;> rw [h] <;> rfl
  have e1 := congrArg Prod.fst hres
  have e2 := congrArg Prod.snd hres
  dsimp only at e1 e2
  obtain ⟨q1, q2, q3, -⟩ := received_same (A := ((simTraceAt S rho hn).state y k).ac)
    (t := (simTraceAt S rho hn).time k) ℓ.call
  by_cases hT : T % 4 = 1 ∧ 5 ≤ T
  · obtain ⟨s, rfl⟩ : ∃ s, T = 4 * s + 5 := ⟨T / 4 - 1, by omega⟩
    have h0 := simTraceAt_time_nonneg S rho hn hc.valid k
    have hl := looks_at hc hℓ (s := s) ((hw.slot h0).trans (by omega))
      (hcall.imp_right .inl) hw.2.le (fun _ => holds_received hc hℓ hw.2) known times locks voted
    obtain ⟨h3, h4, h5⟩ := hl.early hc y hw
    obtain ⟨v, hv⟩ : ∃ v, m' = { m.tryEarly (4 * s + 5) with votes := v } := by
      by_cases he : ℓ.emits = []
      · refine ⟨(m.tryEarly (4 * s + 5)).votes, ?_⟩
        change ((ℓ.emits.map _).map _).foldl _ _ = _
        rw [he]
        rfl
      · exact foldl_quiet _ (.inr ((h5 (e2 ▸ he)).trans (by omega)))
    rw [hv]
    refine ⟨h3.congr (congrArg _ e1) (congrArg _ e1) rfl rfl, fun s' => ?_⟩
    rw [e1]
    exact h4 s'
  · rw [AC.tryVote_wait (waits hc hℓ h1 h2 hw hT)] at e1 e2
    have hm : m' = m := by
      change ((ℓ.emits.map _).map _).foldl _ _ = _
      rw [e2]
      change m.tryEarly T = m
      rw [TodayCalls.tryEarly_off]
      refine ite_eq_right ?_
      rintro ⟨h3, h4, -⟩
      have := h4.1
      omega
    rw [hm]
    refine ⟨locks.congr ((congrArg _ e1).trans q1) ((congrArg _ e1).trans q2) rfl rfl,
      fun s' => ?_⟩
    rw [e1]
    exact (voted s').trans (iff_of_eq (congrArg (· = _) q3.symm))

end Look

/-! ## The three kinds of calls -/

section Calls

variable [Ordered S rho hn] {c Y η : Time} {v : V} {k T : Nat}
  {m : TodayCalls.State (protocol S rho hn c Y η)}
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

private theorem tryEarly_votes (m : TodayCalls.State (protocol S rho hn c Y η)) (T : Nat) :
    (m.tryEarly T).votes = m.votes := by
  obtain ⟨l, e⟩ := TodayCalls.confirm_eq m T
  unfold TodayCalls.State.tryEarly
  rw [e]
  dsimp only
  split_ifs <;> rfl

/-- What a node here does with a vote that comes in: it notes it or not, and looks for a vote. -/
private theorem take_vote (m : TodayCalls.State (protocol S rho hn c Y η)) (T : Nat)
    (x : AC.Vote (Fintype.card V)) :
    ∃ w, m.take T (voteCall S rho hn x) = ({ m with votes := w }).tryEarly T := by
  unfold voteCall TodayCalls.State.take
  dsimp only
  split_ifs
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- A block can only raise the root and add to the blocks, and then fewer locks matter. -/
theorem SameLocks.grow {n n' : NodeState (goldilocksNode (par E S hn))}
    {m' : TodayCalls.State (protocol S rho hn c Y η)} (h : SameLocks c Y η n T m)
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
theorem vote_block (hc : Clean S rho) {B : TBlock E S hn} (hT : InStep S rho hn v T k)
    (ha : (simTraceAt S rho hn).AcceptAt (rho.ownKey v) k B)
    (h : Agree c Y η ((simTraceAt S rho hn).state (rho.ownKey v) k) T m) :
    let m' := (.block ⟨B.root⟩ :: callsOf S rho hn (k + 1)).foldl (TodayCalls.State.take T) m
    SameLocks c Y η ((simTraceAt S rho hn).state (rho.ownKey v) (k + 2)) T m' ∧
      SameVoted ((simTraceAt S rho hn).state (rho.ownKey v) (k + 2)) m' := by
  classical
  have hw := hT.within fun ⟨ℓ, hℓ, _⟩ => absurd (ha.2.symm.trans hℓ.2) (by simp)
  obtain ⟨ℓ, hℓ, hb, ht⟩ := accept_next hc ha
  have hac : ((simTraceAt S rho hn).state (rho.ownKey v) (k + 1)).ac = _ :=
    ac_same hc fun ℓ hℓ => absurd (ha.2.symm.trans hℓ.2) (by simp)
  obtain ⟨l1, l2⟩ := learn_grows (text S rho hn) m.known ⟨B.root⟩
  let m₁ : TodayCalls.State (protocol S rho hn c Y η) := { m with
    known := TodayCalls.learn (text S rho hn) m.known ⟨B.root⟩
    came := Function.update m.came ⟨B.root⟩ T }
  have e : m.take T (.block ⟨B.root⟩) = m₁.tryEarly T := ite_eq_right
    (show ¬ TodayCalls.Refuses (protocol S rho hn c Y η).text m.known _ _ from
      not_refuses hc hT ha h.known)
  have hcalls : callsOf S rho hn (k + 1) = (ℓ.emits.map (·.msg)).map (voteCall S rho hn) := by
    rw [callsOf_label hℓ.2, hb]
    rfl
  intro m'
  have hm' : m' = ((ℓ.emits.map (·.msg)).map (voteCall S rho hn)).foldl (TodayCalls.State.take T)
      (m₁.tryEarly T) := by
    change (callsOf S rho hn (k + 1)).foldl _ (m.take T _) = _
    rw [e, hcalls]
  rw [hm']
  refine receipt hc hℓ (.inr ⟨B, hb⟩) (ht ▸ hw) (known_learn hc ha h.known) ⟨?_, ?_, ?_⟩
    (h.locks.grow hac rfl l2 (l1.symm ▸ Set.subset_insert _ _)) ?_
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
theorem vote_other (hc : Clean S rho) (hT : InStep S rho hn v T k)
    (hno : ∀ B, ¬ (simTraceAt S rho hn).AcceptAt (rho.ownKey v) k B)
    (hl : ∀ ℓ, (simTraceAt S rho hn).label k = some (.ac ℓ) →
      ℓ.call ≠ .tick ∧ ∀ B, ℓ.call ≠ .block B)
    (h : Agree c Y η ((simTraceAt S rho hn).state (rho.ownKey v) k) T m) :
    let m' := (callsOf S rho hn k).foldl (TodayCalls.State.take T) m
    SameLocks c Y η ((simTraceAt S rho hn).state (rho.ownKey v) (k + 1)) T m' ∧
      SameVoted ((simTraceAt S rho hn).state (rho.ownKey v) (k + 1)) m' := by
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
    exact ⟨h.locks.grow e' rfl le_rfl subset_rfl, fun s => by rw [e']; exact h.seen.voted s⟩
  obtain ⟨ℓ, hℓ⟩ := hx
  obtain ⟨h1, h2⟩ := hl ℓ hℓ.2
  have hcalls := callsOf_label hℓ.2
  have hres := call_result hc hℓ
  -- a call that does nothing
  have idle (hcall : ℓ.call = .proposal ∨ ℓ.call = .toFG) :
      SameLocks c Y η ((simTraceAt S rho hn).state (rho.ownKey v) (k + 1)) T m' ∧
        SameVoted ((simTraceAt S rho hn).state (rho.ownKey v) (k + 1)) m' := by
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
    exact ⟨h.locks.grow e1 rfl le_rfl subset_rfl, fun s => by rw [e1]; exact h.seen.voted s⟩
  cases hcall : ℓ.call with
  | tick => exact absurd hcall h1
  | block B => exact absurd hcall (h2 B)
  | proposal => exact idle (.inl hcall)
  | toFG => exact idle (.inr hcall)
  | restart =>
    rw [hcall] at hres hcalls
    obtain ⟨e1, e2⟩ := Prod.mk.inj hres
    have hm : m' = m.take T .restart := by
      change (callsOf S rho hn k).foldl _ _ = _
      rw [hcalls, e2]
      rfl
    rw [hm]
    refine ⟨(locks_restart h.locks (rho.ownKey v) T).congr (congrArg _ e1) (congrArg _ e1) rfl rfl,
      fun s => ?_⟩
    rw [e1]
    change 0 = s + 1 ↔ (-1 : Int) = _
    omega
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
    refine receipt hc hℓ (.inl ⟨x, hcall⟩) hw h.known ⟨?_, ?_, ?_⟩
      (h.locks.congr rfl rfl rfl rfl) h.seen.voted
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
theorem vote_tick (hc : Clean S rho) (hℓ : (simTraceAt S rho hn).CallAt (rho.ownKey v) k (.ac ℓ))
    (hcall : ℓ.call = .tick) (ht : (simTraceAt S rho hn).time k = time E T)
    (h : Agree c Y η ((simTraceAt S rho hn).state (rho.ownKey v) k) T m) :
    let m' := (callsOf S rho hn k).foldl (TodayCalls.State.take (T + 1)) (m.act T)
    SameLocks c Y η ((simTraceAt S rho hn).state (rho.ownKey v) (k + 1)) (T + 1) m' ∧
      SameVoted ((simTraceAt S rho hn).state (rho.ownKey v) (k + 1)) m' := by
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
  -- what follows from the state after the tick, once the own vote has come in
  have finish {r : AC.ACState (par E S hn).n × List (goldilocksNode (par E S hn)).Em}
      (hr : (((simTraceAt S rho hn).state (rho.ownKey v) (k + 1)).ac, ℓ.emits) = r)
      (he : r.2 ≠ [] → T % 4 = 1)
      (h1 : SameLocks c Y η { (simTraceAt S rho hn).state (rho.ownKey v) k with ac := r.1 } T
        (m.act T))
      (h2 : SameVoted { (simTraceAt S rho hn).state (rho.ownKey v) k with ac := r.1 } (m.act T)) :
      SameLocks c Y η ((simTraceAt S rho hn).state (rho.ownKey v) (k + 1)) (T + 1) m' ∧
        SameVoted ((simTraceAt S rho hn).state (rho.ownKey v) (k + 1)) m' := by
    subst hr
    obtain ⟨w, hw⟩ : ∃ w, m' = { m.act T with votes := w } := by
      change ∃ w, (callsOf S rho hn k).foldl _ _ = _
      rw [hcalls]
      by_cases hem : ℓ.emits = []
      · rw [hem]
        exact ⟨_, rfl⟩
      · have := he hem
        exact foldl_quiet _ (.inl (by omega))
    rw [hw]
    have h3 : SameLocks c Y η ((simTraceAt S rho hn).state (rho.ownKey v) (k + 1)) T
        { m.act T with votes := w } := h1.congr rfl rfl rfl rfl
    exact ⟨h3.mono T.le_succ, h2⟩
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
    have hl := looks_at (m := m) hc hℓ (s := s) (hsl.trans (by omega)) (.inr (.inr hcall)) ht.le
      (by rw [hn']; exact fun hj => holds_tick hc hℓ hcall ht hj) h.known (hn' ▸ htimes) h.locks
        h.seen.voted
    rw [hn'] at hl
    obtain ⟨h3, h4, -⟩ := hl.deadline hc (rho.ownKey v) ht
    have hdl : (simTraceAt S rho hn).time k = (par E S hn).ts ((par E S hn).slot
        ((simTraceAt S rho hn).time k)) + (par E S hn).Δ := by
      have := hts 1
      rw [Nat.cast_one, one_mul] at this
      rw [hsl, this, ht]
      exact congrArg _ (by omega)
    exact finish (hres.trans (onTick_vote hdl)) (fun _ => h1.1) h3 h4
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
    · refine finish (hres.trans e) (fun h => absurd rfl h) ?_ ?_ <;>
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
      have hs := sees hc h0 hle hy h.known
      have hkept := kept (hn := hn) hc (rho.ownKey v) k
      have hin : LocksIn rho false j ((simTraceAt S rho hn).state (rho.ownKey v) k).ac :=
        hkept.locks j fun i hi ℓ' hℓ' ht' => by
          refine (hle i hi).trans_eq ht |>.lt_of_ne fun he => ?_
          obtain ⟨ℓ₂, h3, h4⟩ := restart_of_tick hc hℓ hcall hi ⟨_, hℓ'⟩ (he.trans ht.symm)
          cases Option.some.inj (hℓ'.2.symm.trans h3.2)
          cases ht'.symm.trans h4
      have hsv : SavedIn m.known ((simTraceAt S rho hn).state (rho.ownKey v) k).ac :=
        ⟨hkept.neg, fun i R hR => (h.known.chains _).2 (hkept.known i R hR)⟩
      obtain ⟨h3, -⟩ := locks_count hs h.locks hin (hsl.trans hj4) hsv
        (view_count hh h.known htimes hsince) (committee_size c Y η hc j)
      refine finish (hres.trans e) (fun h => absurd rfl h) ?_ ?_ <;> rw [hact]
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
    · refine finish (hres.trans e) (fun h => absurd rfl h) ?_ ?_ <;> rw [hact]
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
      obtain ⟨q1, ⟨-, q2⟩ | ⟨-, q2, q3⟩⟩ := tryVote_cases (y := rho.ownKey v)
        (A := ((simTraceAt S rho hn).state (rho.ownKey v) k).ac)
        (Φ := ((simTraceAt S rho hn).state (rho.ownKey v) k).fg.toFrame)
        (t := (simTraceAt S rho hn).time k) hc.optimistic
      · refine finish (hres.trans (e.trans q2)) (fun h => absurd rfl h) ?_ ?_ <;> rw [hact]
        · exact h.locks
        · exact h.seen.voted
      · rw [hs0, ite_eq_right (lt_irrefl _)] at q2
        refine finish (hres.trans e) (fun _ => rfl) ?_ ?_ <;> rw [hact]
        · exact h.locks.congr q2 q1 rfl rfl
        · intro s
          dsimp only
          rw [q3, hs0]
          have hvo := voted_le (hn := hn) hc (rho.ownKey v) k
          rw [hs0] at hvo
          have := h.seen.voted s
          omega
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
theorem startAgrees : StartAgrees S rho hn := by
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
theorem callsAgree : CallsAgree S rho hn where
  block c Y η hc v T k B m hT ha h := by
    obtain ⟨h1, h2⟩ := vote_block hc hT ha h
    obtain ⟨t1, t2, t3⟩ := times_block hc hT ha h.known
      ⟨h.seen.votes, h.seen.came, h.seen.since⟩
    exact ⟨known_block hc hT ha h.known, ⟨t1, t2, t3, h2⟩, h1⟩
  other c Y η hc v T k m hT hno hl h := by
    obtain ⟨h1, h2⟩ := vote_other hc hT hno hl h
    obtain ⟨t1, t2, t3⟩ := times_other hc hT hno hl h.known
      ⟨h.seen.votes, h.seen.came, h.seen.since⟩
    exact ⟨known_other hc hT.1 hno h.known, ⟨t1, t2, t3, h2⟩, h1⟩
  tick c Y η hc v T k m ℓ hℓ hcall ht h := by
    obtain ⟨h1, h2⟩ := vote_tick hc hℓ hcall ht h
    obtain ⟨t1, t2, t3⟩ := times_tick hc hℓ hcall ht
      ⟨h.seen.votes, h.seen.came, h.seen.since⟩
    exact ⟨known_tick hc hℓ h.known, ⟨t1, t2, t3, h2⟩, h1⟩

end Consensus.Layers.Slots.TodayRun
end

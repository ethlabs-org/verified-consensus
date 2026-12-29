module
public import ConsensusLeanLayers.Slots.TodayRunCalls
public import ConsensusLeanLayers.Slots.TodayRunSteps
public import ConsensusLeanLayers.Slots.TodayRunSwitch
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

/-! # The nodes agree whenever the rules read them

`readsAgree` proves `ReadsAgree` from `StartAgrees` and `CallsAgree`. `TodayRunSteps` has the
agreement at each cut. The states that the rules read are not always at a cut:

* `proposing`: the tick at the start of a slot changes nothing, so the state before it is the one in
  which the node proposes.
* `counting`: the tick of the count casts no vote, so the state after it is that of the node here.
* `signing`: between the tick and the vote for finality a node may take its own block, and vote.
* `voting`: here a node moves its locks and notes that it has voted, and its vote comes to it later
  as a call. In the engine one call does all this, and the rules read a state in the middle.

`TodayRunCalls` says what holds in this state (`Casts`). -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Goldilocks.AC

/-- A node proposes at the start of a slot. -/
private theorem proposal_time {P : Goldilocks.Params} {A : NodeAC P} {proposer : Nat → Fin P.n}
    {dg : Digest (List (FG.Att P.n)) A.Payload} {H : Set (Fin P.n)} {sg : A.Msg → Fin P.n}
    {tr : RunTrace A} {ini : Fin P.n → A.State} {y : Fin P.n} {k : Nat} {ℓ : ACLabel A}
    (h : Goldilocks.Node.LocalRun proposer dg H sg tr ini) (hy : y ∈ H)
    (hℓ : tr.CallAt y k (.ac ℓ)) (ht : ℓ.call = .proposal) :
    tr.time k = P.slotTime (P.slotOf (tr.time k)) := by
  obtain ⟨j, e, i, hg, rfl, hi⟩ := Compose.call_in_group h hy hℓ
  obtain ⟨x, f, rfl⟩ := Compose.exec_ac_proposal y _ _ e (List.mem_of_getElem? hi) ht
  obtain ⟨ℓt, pc, uc, h1, hcs, hpc, huc⟩ :=
    Compose.tick_order proposer dg y (tr.state y j) (tr.time (j + i)) x f
  rcases hpc with ⟨-, rfl⟩ | ⟨hp, -⟩
  swap
  · exact hp.2.1
  have hm := hcs ▸ List.mem_of_getElem? hi
  rcases List.mem_cons.1 hm with e | hm
  · cases e
    exact absurd (h1.symm.trans ht) nofun
  cases f <;> simp only [Bool.false_eq_true, ↓reduceIte] at huc
  · subst huc
    exact absurd hm List.not_mem_nil
  · obtain ⟨ℓu, hlu, rfl | ⟨C, rfl⟩ | ⟨C, a, rfl⟩⟩ := huc <;> simp_all

/-- What comes before a node asks for its source of finality votes: the tick, and maybe its own
block. -/
private theorem sign_cuts {P : Goldilocks.Params} {A : NodeAC P} {proposer : Nat → Fin P.n}
    {dg : Digest (List (FG.Att P.n)) A.Payload} {H : Set (Fin P.n)} {sg : A.Msg → Fin P.n}
    {tr : RunTrace A} {ini : Fin P.n → A.State} {y : Fin P.n} {k : Nat} {ℓ : ACLabel A}
    (h : Goldilocks.Node.LocalRun proposer dg H sg tr ini) (hy : y ∈ H)
    (hℓ : tr.CallAt y k (.ac ℓ)) (ht : ℓ.call = .toFG) :
    ∃ j ℓt, tr.time j = tr.time k ∧ tr.CallAt y j (.ac ℓt) ∧ ℓt.call = .tick ∧
      (k = j + 1 ∨ ∃ ℓp, tr.CallAt y (j + 1) (.ac ℓp) ∧ ℓp.call = .proposal ∧
        (k = j + 2 ∨ ∃ B, k = j + 3 ∧ tr.CallAt y (j + 2) (.fg (.block B false)) ∨
          k = j + 4 ∧ tr.CallAt y (j + 2) (.fg (.block B true)) ∧ tr.pos (j + 2) ≠ 0 ∧
            ∃ ℓb, tr.CallAt y (j + 3) (.ac ℓb) ∧ ℓb.call = .block B)) := by
  obtain ⟨j, e, i, hg, rfl, hi⟩ := Compose.call_in_group h hy hℓ
  have h1 := Compose.event_of_mem_exec proposer dg y _ _ e (List.mem_of_getElem? hi)
  simp only [ht] at h1
  obtain ⟨x, f, rfl⟩ := h1
  obtain ⟨ℓt, pc, uc, hlt, hcs, hpc, huc⟩ :=
    Compose.tick_order proposer dg y (tr.state y j) (tr.time (j + i)) x f
  have hcut : ∀ {i' d}, (Cut.ac ℓt :: (pc ++ uc))[i']? = some d → tr.CallAt y (j + i') d :=
    fun h => (Compose.group_cut hg (hcs ▸ h)).1
  have hpos : ∀ {i' d}, (Cut.ac ℓt :: (pc ++ uc))[i']? = some d → tr.pos (j + i') = i' :=
    fun h => (hg.2.1 _ (List.getElem?_eq_some_iff.1 (hcs ▸ h)).1).2.2.2.1
  have hi : (Cut.ac ℓt :: (pc ++ uc))[i]? = some (.ac ℓ) := hcs ▸ hi
  have ht0 : tr.time j = tr.time (j + i) :=
    (Compose.group_cut hg (k := 0) (c := .ac ℓt) (by
      change (Goldilocks.Node.onTick _ _ _ _ _ _ _).2[0]? = _
      rw [hcs]
      rfl)).2
  refine ⟨j, ℓt, ht0, hcut (i' := 0) rfl, hlt, ?_⟩
  -- the call is the first one of the last part
  have hlen : i = pc.length + 1 := by
    have hpc' : Cut.ac ℓ ∉ pc := by
      rcases hpc with ⟨-, rfl⟩ | ⟨-, ℓp, hlp, rfl | ⟨B, -, -, rfl | ⟨ℓb, hlb, rfl⟩⟩⟩ <;>
        simp only [List.not_mem_nil, not_false_eq_true, List.mem_cons, Cut.ac.injEq, or_false,
          reduceCtorEq, false_or, not_or] <;> (try constructor) <;> rintro rfl <;> simp_all
    rcases i with _ | i
    · cases Option.some.inj hi
      exact absurd (hlt.symm.trans ht) nofun
    rw [List.getElem?_cons_succ] at hi
    rcases lt_trichotomy i pc.length with h' | rfl | h'
    · rw [List.getElem?_append_left h'] at hi
      exact absurd (List.mem_of_getElem? hi) hpc'
    · rfl
    · rw [List.getElem?_append_right h'.le] at hi
      obtain ⟨q, hq⟩ : ∃ q, i - pc.length = q + 1 := ⟨i - pc.length - 1, by omega⟩
      rw [hq] at hi
      cases f <;> simp only [Bool.false_eq_true, ↓reduceIte] at huc
      · subst huc
        exact absurd hi (by simp)
      · obtain ⟨ℓu, hlu, rfl | ⟨C, rfl⟩ | ⟨C, a, rfl⟩⟩ := huc
        · simp at hi
        all_goals
          rcases q with _ | q
          · simp at hi
          · simp at hi
  subst hlen
  rcases hpc with ⟨-, rfl⟩ | ⟨-, ℓp, hlp, rfl | ⟨B, -, -, rfl | ⟨ℓb, hlb, rfl⟩⟩⟩
  · exact .inl rfl
  · exact .inr ⟨ℓp, hcut (i' := 1) rfl, hlp, .inl rfl⟩
  · exact .inr ⟨ℓp, hcut (i' := 1) rfl, hlp, .inr ⟨B, .inl ⟨rfl, hcut (i' := 2) rfl⟩⟩⟩
  · exact .inr ⟨ℓp, hcut (i' := 1) rfl, hlp, .inr ⟨B, .inr ⟨rfl, hcut (i' := 2) rfl,
      by rw [hpos (i' := 2) rfl]; exact two_ne_zero, ℓb, hcut (i' := 3) rfl, hlb⟩⟩⟩

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} {on : Bool}

/-! ## What calls leave as it is -/

section Early

variable {B : Type} [PartialOrder B] [OrderBot B] {P : TodayCalls.Parts V B}
  {m : TodayCalls.State P} {T s : Nat}

/-- The node has voted in slot `s + 1`, or it restarted too late to do so. -/
private def Past (s : Nat) (m : TodayCalls.State P) : Prop := m.voted = s + 1 ∨ 4 * s < m.since

omit [Fintype V] [DecidableEq V] [OrderBot B] in
private theorem Past.early (h : Past s m) (hT : T = 4 * s + 5 ∨ T = 4 * s + 6) :
    Past s (m.tryEarly T) := by
  obtain ⟨l, e⟩ := TodayCalls.confirm_eq m T
  unfold TodayCalls.State.tryEarly
  rw [e]
  dsimp only
  split_ifs with h'
  · refine .inl ?_
    change T / 4 - 1 + 1 = s + 1
    omega
  · exact h

omit [Fintype V] [DecidableEq V] in
private theorem Past.take (h : Past s m) (hT : T = 4 * s + 5 ∨ T = 4 * s + 6)
    (d : TodayCalls.Call V B) : Past s (m.take T d) := by
  unfold TodayCalls.State.take
  cases d with
  | restart =>
    refine .inr ?_
    change 4 * s < T
    omega
  | block b =>
    dsimp only
    split_ifs
    · exact h
    · exact Past.early h hT
  | vote s' x X =>
    dsimp only
    split_ifs
    · exact Past.early h hT
    · exact Past.early h hT

omit [Fintype V] [DecidableEq V] in
private theorem Past.foldl (hT : T = 4 * s + 5 ∨ T = 4 * s + 6)
    (l : List (TodayCalls.Call V B)) : ∀ {m : TodayCalls.State P}, Past s m →
      Past s (l.foldl (TodayCalls.State.take T) m) := by
  induction l with
  | nil => exact fun h => h
  | cons d l ih => exact fun h => ih (h.take hT d)

variable {r : TodayCalls.Run P} {v : V}

omit [Fintype V] [DecidableEq V] in
private theorem within_past {i j : Nat} (hij : i ≤ j) (h : Past s (r.within v (4 * s + 4) i)) :
    Past s (r.within v (4 * s + 4) j) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  unfold TodayCalls.Run.within at h ⊢
  rw [List.take_add, List.foldl_append]
  exact h.foldl (.inl rfl) _

omit [Fintype V] [DecidableEq V] in
/-- **The state in which a node votes early** is the one right after the call that lets it. -/
private theorem voting_early {l l' : List (TodayCalls.Call V B)} {d : TodayCalls.Call V B}
    (e : r.step v (4 * s + 4) = l ++ d :: l')
    (h0 : ¬ Past s (l.foldl (TodayCalls.State.take (4 * s + 5)) (r.state v (4 * s + 4))))
    (h1 : ((l.foldl (TodayCalls.State.take (4 * s + 5)) (r.state v (4 * s + 4))).take
      (4 * s + 5) d).voted = s + 1) :
    r.voting v s = (l.foldl (TodayCalls.State.take (4 * s + 5)) (r.state v (4 * s + 4))).take
      (4 * s + 5) d := by
  classical
  have e0 : r.within v (4 * s + 4) l.length =
      l.foldl (TodayCalls.State.take (4 * s + 5)) (r.state v (4 * s + 4)) := by
    unfold TodayCalls.Run.within
    rw [e, List.take_left]
  have e1 : r.within v (4 * s + 4) (l.length + 1) = (l.foldl (TodayCalls.State.take (4 * s + 5))
      (r.state v (4 * s + 4))).take (4 * s + 5) d := by
    unfold TodayCalls.Run.within
    rw [e, List.take_length_add_append, List.take_succ_cons, List.take_zero, List.foldl_append]
    rfl
  have hex : ∃ i, (r.within v (4 * s + 4) i).voted = s + 1 := ⟨_, e1 ▸ h1⟩
  unfold TodayCalls.Run.voting
  rw [dite_eq_left hex, (Nat.find_eq_iff hex).2 ⟨e1 ▸ h1, fun i hi h => h0 (e0 ▸
    within_past (Nat.lt_succ_iff.1 hi) (.inl h))⟩, e1]

omit [Fintype V] [DecidableEq V] in
/-- A node that has not voted early votes at the tick. -/
private theorem voting_late (h0 : ¬ Past s ((r.step v (4 * s + 4)).foldl
    (TodayCalls.State.take (4 * s + 5)) (r.state v (4 * s + 4)))) :
    r.voting v s = r.state v (4 * s + 5) := by
  classical
  unfold TodayCalls.Run.voting
  refine dite_eq_right ?_
  rintro ⟨i, hi⟩
  have := within_past (le_max_left i (r.step v (4 * s + 4)).length) (.inl hi)
  unfold TodayCalls.Run.within at this
  rw [List.take_of_length_le (le_max_right _ _)] at this
  exact h0 this

end Early

/-! ## All reads -/

section Step

variable [Ordered S rho hn] {c W η : Time} {v : V} {T k : Nat}

/-! ### The votes that a node casts -/

omit [Ordered S rho hn] in
/-- **What is known of a vote that a call makes a node cast**: it is of the slot of now, in time,
and the first of this slot. -/
theorem cast_state (hc : Faithful S rho on) {y : Fin (Fintype.card V)}
    {ℓ : ACLabel (goldilocksNode (params (E := E) S hn))}
    (hℓ : (simTraceAt S rho hn).CallAt y k (.ac ℓ)) :
    ∀ e ∈ ℓ.emits,
      let sp := params (E := E) S hn
      let t := (simTraceAt S rho hn).time k
      let A := ((simTraceAt S rho hn).state y k).ac
      (e.msg.slot = sp.slot t ∧ t ≤ sp.ts (sp.slot t) + sp.Δ ∧ A.votedSlot ≠ sp.slot t) ∧
        (e.readPoint.votedSlot = sp.slot t ∧ e.readPoint.restartTime = A.restartTime) ∧
          e.msg.val = y := by
  have key : ∀ (A B : ACState (params (E := E) S hn).n)
      (Φ : (goldilocksNode (params (E := E) S hn)).Frm) (t : Time),
      B.votedSlot = A.votedSlot → B.restartTime = A.restartTime →
        let sp := params (E := E) S hn
        ∀ e ∈ (tryVote sp y B Φ t).2, (e.msg.slot = sp.slot t ∧
          t ≤ sp.ts (sp.slot t) + sp.Δ ∧ A.votedSlot ≠ sp.slot t) ∧
            (e.readPoint.votedSlot = sp.slot t ∧ e.readPoint.restartTime = A.restartTime) ∧
              e.msg.val = y := by
    intro A B Φ t h1 h2 sp e he
    rcases tryVote_cases (y := y) (A := B) (Φ := Φ) (t := t) with
      ⟨-, h⟩ | ⟨hr, h | ⟨e', h3, h4, h⟩⟩
    · rw [h] at he
      exact absurd he List.not_mem_nil
    · rw [h] at he
      exact absurd he List.not_mem_nil
    · rw [h] at he
      obtain rfl := List.mem_singleton.1 he
      rw [h3]
      exact ⟨⟨h4.1, hr.time_le, h1 ▸ hr.not_voted⟩, ⟨votePoint_votedSlot ..,
        (votePoint_restartTime ..).trans h2⟩, h4.2⟩
  intro e he
  have h := congrArg Prod.snd (call_result hc hℓ)
  dsimp only at h
  rw [h] at he
  generalize (simTraceAt S rho hn).time k = t at *
  generalize ((simTraceAt S rho hn).state y k).ac = A at *
  cases h' : ℓ.call with
  | message x =>
    rw [h'] at he
    exact key A _ _ t (optConf_same.2.2.2.1.trans (admit_same x).2.2.2.1)
      (optConf_same.2.2.2.2.trans (admit_same x).2.2.2.2) e he
  | block B =>
    rw [h'] at he
    exact key A (optimisticConfirmation (par E S hn) (blockReceipt (par E S hn) A t B) _ t) _ t
      optConf_same.2.2.2.1 optConf_same.2.2.2.2 e he
  | tick =>
    rw [h'] at he
    rcases onTick_cases (y := y) (A := A) (Φ := ((simTraceAt S rho hn).state y k).fg.toFrame)
      (t := t) with ⟨e', -⟩ | ⟨-, ⟨-, e'⟩ | ⟨-, -, e'⟩⟩
    · exact absurd (congrArg Prod.snd e' ▸ he) List.not_mem_nil
    · exact key A A _ t rfl rfl e (congrArg Prod.snd e' ▸ he)
    · exact absurd (congrArg Prod.snd e' ▸ he) List.not_mem_nil
  | proposal => rw [h'] at he; exact absurd he List.not_mem_nil
  | toFG => rw [h'] at he; exact absurd he List.not_mem_nil
  | restart => rw [h'] at he; exact absurd he List.not_mem_nil

omit [Ordered S rho hn] in
private theorem calls_tick {ℓ : ACLabel (goldilocksNode (params (E := E) S hn))}
    (hℓ : (simTraceAt S rho hn).label k = some (.ac ℓ))
    (h : ℓ.call ≠ .restart ∧ ∀ x, ℓ.call ≠ .message x) :
    callsOf S rho hn k = ℓ.emits.map fun e => voteCall S rho hn e.msg := by
  unfold callsOf
  rw [hℓ]
  dsimp only
  cases h' : ℓ.call <;> first | rfl | exact absurd h' h.1 | exact absurd h' (h.2 _)

/-! ### When a node proposes and counts -/

private theorem proposing (hc : Faithful S rho on) (hs : StartAgrees S rho hn on)
    (ho : CallsAgree S rho hn on) {ℓ : ACLabel (goldilocksNode (params (E := E) S hn))}
    (hℓ : (simTraceAt S rho hn).CallAt (rho.ownKey v) k (.ac ℓ)) (ht : ℓ.call = .proposal)
    (hT : (simTraceAt S rho hn).time k = time E T) :
    Agree c W η ((simTraceAt S rho hn).state (rho.ownKey v) k) T
      ((run S rho hn c W η on).state v T) := by
  have h0 := simTraceAt_time_nonneg S rho hn hc.valid k
  have hy := simTraceAt_call_honest S rho hn hc.valid hℓ
  have hrun := ((simTraceAt_goldilocksRun S rho hn ⟨hc.valid, hc.signed⟩).upTo h0).toLocalRun
  have hst := proposal_time hrun hy ((Trace.upTo_callAt _).2 ⟨le_rfl, hℓ⟩) ht
  have hst : (simTraceAt S rho hn).time k = (params (E := E) S hn).ts
      ((params (E := E) S hn).slot ((simTraceAt S rho hn).time k)) := hst
  obtain ⟨j, rfl, he, ℓ', hℓ', ht'⟩ :=
    proposal_start hrun hy ((Trace.upTo_callAt _).2 ⟨le_rfl, hℓ⟩) ht
  have hℓ' := ((Trace.upTo_callAt _).1 hℓ').2
  have he : (simTraceAt S rho hn).time j = (simTraceAt S rho hn).time (j + 1) := he
  have h := agree_pre (c := c) (W := W) (η := η) (v := v) hc hs ho T j
    (fun i hi hci => (before_of_lt_tick hc hℓ' ht' (he.trans hT) hci).2 hi)
    fun i hi hci hb => absurd ((before_of_lt_tick hc hℓ' ht' (he.trans hT) hci).1 hb) hi.not_gt
  obtain ⟨-, h2, h3⟩ := ac_cut hc hℓ'
  have hup := call_up S rho hn ⟨hc.valid, hc.signed⟩ ⟨_, hℓ⟩
  rw [hT] at hup
  have hw : Within E (T + 1) ((simTraceAt S rho hn).time (j + 1)) :=
    ⟨(time_step T).le.trans hT.ge, hT.trans_lt (time_lt_succ T)⟩
  have h4 : T = 4 * (T / 4) := by
    have := hst
    rw [hw.slot (S := S) (hn := hn) h0, hT] at this
    have e := ts_eq (S := S) (hn := hn) (E := E) ((T + 1 - 1) / 4) 0
    rw [Nat.cast_zero, zero_mul, add_zero] at e
    rw [e] at this
    rcases lt_trichotomy T (4 * ((T + 1 - 1) / 4) + 0) with h | h | h
    · omega
    · omega
    · have h' := (time_lt_succ (E := E) (4 * ((T + 1 - 1) / 4) + 0)).trans_le (time_le h)
      exact absurd this h'.ne'
  rw [state_up hup]
  have hact : (beforeAct S rho hn (on := on) c W η v T).act T =
      beforeAct S rho hn (on := on) c W η v T := by
    unfold TodayCalls.State.act
    rw [ite_eq_right (show ¬ (T % 4 = 1 ∧ _) from fun h => by omega),
      ite_eq_right (show ¬ T % 4 = 2 by omega), ite_self]
  rw [hact]
  refine h.congr h3 ?_
  rw [ht'] at h2
  exact (congrArg Prod.fst h2).symm.trans (tick_idle _ _ _ (by rw [he]; exact hst))

private theorem counting (hc : Faithful S rho on) (hs : StartAgrees S rho hn on)
    (ho : CallsAgree S rho hn on) {s : Nat}
    {ℓ : ACLabel (goldilocksNode (params (E := E) S hn))}
    (hℓ : (simTraceAt S rho hn).CallAt (rho.ownKey v) k (.ac ℓ)) (ht : ℓ.call = .tick)
    (hT : (simTraceAt S rho hn).time k = time E (4 * s + 6)) :
    Agree c W η ((simTraceAt S rho hn).state (rho.ownKey v) (k + 1)) (4 * s + 6)
      ((run S rho hn c W η on).state v (4 * s + 6)) := by
  have h := ho.tick c W η hc v _ k _ ℓ hℓ ht hT (agree_pre (v := v) hc hs ho (4 * s + 6) k
    (fun i hi hci => (before_of_lt_tick hc hℓ ht hT hci).2 hi)
    fun i hi hci hb => absurd ((before_of_lt_tick hc hℓ ht hT hci).1 hb) hi.not_gt)
  have hup := call_up S rho hn ⟨hc.valid, hc.signed⟩ ⟨_, hℓ⟩
  rw [hT] at hup
  rw [← state_up hup, calls_tick hℓ.2 (by rw [ht]; exact ⟨nofun, nofun⟩),
    tick_silent hc hℓ ht ?_] at h
  · exact h.later (by omega) (by omega)
  have hw : Within E (4 * s + 7) ((simTraceAt S rho hn).time k) :=
    ⟨(time_step (4 * s + 6)).le.trans hT.ge, hT.trans_lt (time_lt_succ _)⟩
  have := ts_eq (S := S) (hn := hn) (E := E) (s + 1) 1
  rw [Nat.cast_one, one_mul] at this
  rw [hw.slot (S := S) (hn := hn) (simTraceAt_time_nonneg S rho hn hc.valid k), hT,
    show (4 * s + 7 - 1) / 4 = s + 1 by omega, this]
  exact (time_lt_succ (E := E) (4 * s + 5)).ne'

/-! ### When a node signs -/

omit [Ordered S rho hn] in
private theorem inStep_at {d : Cut (goldilocksNode (params (E := E) S hn))}
    (hj : (simTraceAt S rho hn).CallAt (rho.ownKey v) k d)
    (hd : ∀ ℓ, d = .ac ℓ → ℓ.call ≠ .restart) (ht : (simTraceAt S rho hn).time k = time E T) :
    InStep S rho hn v (T + 1) k := by
  refine ⟨hj.1, ?_⟩
  rw [ite_eq_right (fun ⟨ℓ, hℓ, hr⟩ => hd ℓ (Option.some.inj (hj.2.symm.trans hℓ.2)) hr),
    time_step, ht]
  exact ⟨le_rfl, time_lt_succ T⟩

omit [Ordered S rho hn] in
theorem own_eq (hc : Faithful S rho on) {B : Blk (params (E := E) S hn)}
    (hB : (simTraceAt S rho hn).AcceptAt (rho.ownKey v) k B)
    (hp : (simTraceAt S rho hn).pos k ≠ 0) (ht : (simTraceAt S rho hn).time k = time E T) :
    own S rho hn v T = some ⟨B.root⟩ := by
  have hex : ∃ B k, (simTraceAt S rho hn).AcceptAt (rho.ownKey v) k B ∧
      (simTraceAt S rho hn).pos k ≠ 0 ∧ (simTraceAt S rho hn).time k = time E T :=
    ⟨B, k, hB, hp, ht⟩
  obtain ⟨k', h1, h2, h3⟩ := hex.choose_spec
  have := (own_unique hc hB hp h1 h2 (ht.trans h3.symm)).2
  rw [show own S rho hn v T = some ⟨hex.choose.root⟩ from dite_eq_left hex, ← this]

/-- The state of a node once it has taken the block that it itself proposed at time `T`. -/
private noncomputable abbrev ownOnly (c W η : Time) (v : V) (T : Nat) :
    TodayCalls.State (protocol S rho hn c W η on) :=
  (run S rho hn c W η on).within v T ((run S rho hn c W η on).own v T).toList.length

omit [Ordered S rho hn] in
/-- The calls before a cut come first. -/
private theorem upToCut_prefix {a b : Nat} (hab : a ≤ b) :
    ∃ l, upToCut S rho hn v T b = upToCut S rho hn v T a ++ l := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨[], (List.append_nil _).symm⟩
  | succ b _ ih =>
    obtain ⟨l, hl⟩ := ih
    by_cases h : InStep S rho hn v T b
    · exact ⟨l ++ took S rho hn b, by rw [upToCut_in h, hl, List.append_assoc]⟩
    · exact ⟨l, by rw [upToCut_out h, hl]⟩

omit [Ordered S rho hn] in
/-- The votes that a node casts at time `T` are its own. -/
private theorem own_votes (hc : Faithful S rho on)
    {ℓ : ACLabel (goldilocksNode (params (E := E) S hn))}
    (hℓ : (simTraceAt S rho hn).CallAt (rho.ownKey v) k (.ac ℓ))
    (h : ℓ.call ≠ .restart ∧ ∀ x, ℓ.call ≠ .message x)
    (hT : (simTraceAt S rho hn).time k = time E T) :
    ∀ a ∈ callsOf S rho hn k, ∃ X, a = .vote (T / 4) v X := by
  intro a ha
  rw [calls_tick hℓ.2 h] at ha
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
  obtain ⟨⟨h1, -⟩, -, h2⟩ := cast_state hc hℓ e he
  have hw : Within E (T + 1) ((simTraceAt S rho hn).time k) :=
    ⟨(time_step T).le.trans hT.ge, hT.trans_lt (time_lt_succ T)⟩
  have h3 := hw.slot (S := S) (hn := hn) (simTraceAt_time_nonneg S rho hn hc.valid k)
  refine ⟨⟨e.msg.head⟩, ?_⟩
  change TodayCalls.Call.vote e.msg.slot (rho.key e.msg.val) _ = _
  rw [h1.trans h3, h2, show rho.key (rho.ownKey v) = v from rho.key.apply_symm_apply v,
    show (T + 1 - 1) / 4 = T / 4 by omega]

private theorem signing (hc : Faithful S rho on) (hs : StartAgrees S rho hn on)
    (ho : CallsAgree S rho hn on) {ℓ : ACLabel (goldilocksNode (params (E := E) S hn))}
    (hℓ : (simTraceAt S rho hn).CallAt (rho.ownKey v) k (.ac ℓ)) (hf : ℓ.call = .toFG)
    (hT : (simTraceAt S rho hn).time k = time E T) :
    let r := run S rho hn c W η on
    let n := (simTraceAt S rho hn).state (rho.ownKey v) k
    ∃ i, r.OwnFirst v T i ∧ SameKnown (rho := rho) n (r.within v T i).known ∧
      SameLocks c W η n (T + 1) (r.within v T i) := by
  intro r n
  have h0 := simTraceAt_time_nonneg S rho hn hc.valid k
  have hy := simTraceAt_call_honest S rho hn hc.valid hℓ
  have hrun := ((simTraceAt_goldilocksRun S rho hn ⟨hc.valid, hc.signed⟩).upTo h0).toLocalRun
  obtain ⟨j, ℓt, he₀, hℓt₀, ht, hcase⟩ :=
    sign_cuts hrun hy ((Trace.upTo_callAt _).2 ⟨le_rfl, hℓ⟩) hf
  have hℓt := ((Trace.upTo_callAt _).1 hℓt₀).2
  clear hℓt₀
  have he : (simTraceAt S rho hn).time j = time E T := Eq.trans he₀ hT
  clear he₀
  have hjk : j < k := by
    rcases hcase with rfl | ⟨-, -, -, rfl | ⟨-, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩⟩ <;> omega
  have htime : ∀ i, j ≤ i → i ≤ k → (simTraceAt S rho hn).time i = time E T := fun i h1 h2 =>
    le_antisymm (hT ▸ simTraceAt_time_mono S rho hn hc.valid h2)
      (he ▸ simTraceAt_time_mono S rho hn hc.valid h1)
  have hbef := fun {i} => before_of_lt_tick (j := i) hc hℓt ht he
  have h : ∀ b, j < b → b ≤ k → ¬ Between S rho hn (rho.ownKey v) b →
      Agree c W η ((simTraceAt S rho hn).state (rho.ownKey v) b) (T + 1)
        ((upToCut S rho hn v (T + 1) b).foldl (TodayCalls.State.take (T + 1))
          ((run S rho hn c W η on).state v T)) := by
    intro b h1 h2 hb
    refine agree_within hc ho (agree_pre hc hs ho T) (fun i hi _ => .inl ?_)
      (fun i hi hci hx => ?_) (fun i ℓ' hℓ' ht' he' => ?_) hb
    · exact (simTraceAt_time_mono S rho hn hc.valid (hi.le.trans h2)).trans_lt
        (hT.trans_lt (time_lt_succ T))
    · have := (hbef hci).1 hx
      omega
    · rwa [tick_unique hc hℓ' ht' hℓt ht (he'.trans he.symm)]
  have hj : upToCut S rho hn v (T + 1) j = [] := by
    rw [upToCut_eq (Nat.zero_le j) fun i _ h hci hi =>
      ((inStep_iff hi.1).1 hi).1 ((hbef hci).2 h)]
    rfl
  have hj1 : upToCut S rho hn v (T + 1) (j + 1) = callsOf S rho hn j := by
    rw [upToCut_in (inStep_at hℓt (by rintro _ ⟨⟩; rw [ht]; exact nofun) he), hj, took_other
      fun B hB => absurd (hℓt.2.symm.trans hB) (by simp)]
    rfl
  -- all calls up to now are its own block and its own votes
  suffices key : ∀ a ∈ upToCut S rho hn v (T + 1) k,
      (∃ b, r.own v T = some b ∧ a = .block b) ∨ ∃ X, a = .vote (T / 4) v X by
    have h := h k hjk le_rfl (by
      rintro ⟨i, B, rfl, hi⟩
      obtain ⟨ℓ', hℓ', hb, -⟩ := accept_next hc hi
      cases Option.some.inj (hℓ.2.symm.trans hℓ'.2)
      exact absurd (hf.symm.trans hb) nofun)
    obtain ⟨l, hl⟩ := upToCut_prefix (S := S) (rho := rho) (hn := hn) (v := v) (T := T + 1)
      (le_max_left k (cutMap S rho hn rho.events.length))
    have hstep := step_eq (c := c) (W := W) (η := η) (T := T) (v := v) hc
      (b := max k (cutMap S rho hn rho.events.length)) fun j h1 ⟨l, hl⟩ => by
        exact absurd (lt_cuts S rho hn (by rw [hl.2]; exact nofun))
          (not_lt.2 ((le_max_right _ _).trans h1))
    rw [hl] at hstep
    have htake : (r.step v T).take (upToCut S rho hn v (T + 1) k).length =
        upToCut S rho hn v (T + 1) k := by
      rw [show r.step v T = _ from hstep, List.take_left' rfl]
    refine ⟨(upToCut S rho hn v (T + 1) k).length, fun a ha => key a (htake ▸ ha), ?_⟩
    have hwithin : r.within v T (upToCut S rho hn v (T + 1) k).length =
        (upToCut S rho hn v (T + 1) k).foldl (TodayCalls.State.take (T + 1)) (r.state v T) := by
      unfold TodayCalls.Run.within
      rw [htake]
    rw [hwithin]
    exact ⟨h.known, h.locks⟩
  have hown : ∀ a ∈ callsOf S rho hn j, ∃ X, a = .vote (T / 4) v X :=
    own_votes hc hℓt (by rw [ht]; exact ⟨nofun, nofun⟩) he
  have hprop : ∀ {ℓp : ACLabel (goldilocksNode (params (E := E) S hn))}, j + 1 < k →
      ((simTraceAt S rho hn).upTo ((simTraceAt S rho hn).time k)).CallAt (rho.ownKey v) (j + 1)
        (.ac ℓp) → ℓp.call = .proposal →
          upToCut S rho hn v (T + 1) (j + 2) = callsOf S rho hn j := by
    intro ℓp hk hℓp hp
    have hℓp := ((Trace.upTo_callAt _).1 hℓp).2
    have hem : ℓp.emits = [] := by
      have := congrArg Prod.snd (ac_cut hc hℓp).2.1
      rw [hp] at this
      exact this.symm
    rw [upToCut_in (inStep_at hℓp (by rintro _ ⟨⟩; rw [hp]; exact nofun)
      (htime _ (by omega) (by omega))), hj1, took_other fun B hB =>
        absurd (hℓp.2.symm.trans hB) (by simp), calls_tick hℓp.2 (by rw [hp]; exact ⟨nofun, nofun⟩),
      hem]
    exact List.append_nil _
  rcases hcase with rfl | ⟨ℓp, hℓp, hp, rfl | ⟨B, ⟨rfl, hB⟩ | ⟨rfl, hB, hpos, ℓb, hℓb, hb⟩⟩⟩
  · rw [hj1]
    exact fun a ha => .inr (hown a ha)
  · rw [hprop (by omega) hℓp hp]
    exact fun a ha => .inr (hown a ha)
  · have hB := ((Trace.upTo_callAt _).1 hB).2
    rw [upToCut_in (inStep_at hB nofun (htime _ (by omega) (by omega))),
      hprop (by omega) hℓp hp, took_other fun B' hB' => by
        have := hB.2.symm.trans hB'
        simp at this]
    have : callsOf S rho hn (j + 2) = [] := by
      unfold callsOf
      rw [hB.2]
    rw [this, List.append_nil]
    exact fun a ha => .inr (hown a ha)
  · have hB : (simTraceAt S rho hn).AcceptAt (rho.ownKey v) (j + 2) B :=
      ((Trace.upTo_callAt _).1 hB).2
    have hℓb := ((Trace.upTo_callAt _).1 hℓb).2
    have hpos : (simTraceAt S rho hn).pos (j + 2) ≠ 0 := hpos
    have t2 := htime (j + 2) (by omega) (by omega)
    have t3 := htime (j + 3) (by omega) (by omega)
    have i2 : InStep S rho hn v (T + 1) (j + 2) := inStep_at hB nofun t2
    rw [upToCut_in (inStep_at hℓb (by rintro _ ⟨⟩; rw [hb]; exact nofun) t3), upToCut_in i2,
      hprop (by omega) hℓp hp, took_accept hB.2, took_other fun B' hB' =>
        absurd (hℓb.2.symm.trans hB') (by simp)]
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · rcases List.mem_append.1 ha with ha | ha
      · exact .inr (hown a ha)
      · obtain rfl := List.mem_singleton.1 ha
        exact .inl ⟨_, own_eq hc hB hpos t2, rfl⟩
    · exact .inr (own_votes hc hℓb (by rw [hb]; exact ⟨nofun, nofun⟩) t3 a ha)

/-! ### When a node votes -/

/-- A node that takes part in slot `s + 1` and has not voted has not missed its vote. -/
private theorem not_past {n : NodeState (goldilocksNode (params (E := E) S hn))}
    {m : TodayCalls.State (protocol S rho hn c W η on)} (h : Agree c W η n T m) {t : Time} {s : Nat}
    (hs : (params (E := E) S hn).slot t = s + 1) (hT : T / 4 = s + 1)
    (hj : joined (params (E := E) S hn) n.ac t)
    (hv : n.ac.votedSlot ≠ (params (E := E) S hn).slot t) : ¬ Past s m := by
  rintro (h' | h')
  · exact hv (by rw [hs]; exact (h.seen.voted s).1 h')
  · have := ((joined_iff (T := T) ⟨h.seen.votes, h.seen.came, h.seen.since⟩ hs hT).2 hj).2
    omega

omit [Ordered S rho hn] in
/-- A vote in slot `s + 1` is cast in the first delay of the slot, or right at its end. -/
theorem vote_time (hc : Faithful S rho on) {y : Fin (Fintype.card V)}
    {ℓ : ACLabel (goldilocksNode (params (E := E) S hn))}
    (hℓ : (simTraceAt S rho hn).CallAt y k (.ac ℓ)) {e : _} (he : e ∈ ℓ.emits) {s : Nat}
    (hes : e.msg.slot = s + 1) :
    (params (E := E) S hn).slot ((simTraceAt S rho hn).time k) = s + 1 ∧
      ∃ T, (T = 4 * s + 4 ∨ T = 4 * s + 5 ∧ (simTraceAt S rho hn).time k = time E T) ∧
        Within E (T + 1) ((simTraceAt S rho hn).time k) := by
  have h0 := simTraceAt_time_nonneg S rho hn hc.valid k
  obtain ⟨f1, f2, -⟩ := (cast_state hc hℓ e he).1
  have hs := f1.symm.trans hes
  refine ⟨hs, ?_⟩
  obtain ⟨T, hT⟩ := exists_within (E := E) h0
  have h1 := hT.slot (S := S) (hn := hn) h0
  rw [hs] at h1
  obtain ⟨T, rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
  have h2 := ts_eq (S := S) (hn := hn) (E := E) (s + 1) 1
  rw [Nat.cast_one, one_mul] at h2
  rw [hs] at f2
  have f2 : (simTraceAt S rho hn).time k ≤ time E (4 * (s + 1) + 1) := h2 ▸ f2
  have h3 : time E T ≤ (simTraceAt S rho hn).time k := time_step (E := E) T ▸ hT.1
  refine ⟨T, ?_, hT⟩
  have h4 : T ≤ 4 * s + 5 := by
    by_contra h
    have := time_lt_succ (E := E) (4 * (s + 1) + 1)
    have := time_le (E := E) (by omega : 4 * (s + 1) + 1 + 1 ≤ T)
    linarith
  rcases (by omega : T = 4 * s + 4 ∨ T = 4 * s + 5) with h | h
  · exact .inl h
  · subst h
    exact .inr ⟨rfl, le_antisymm f2 h3⟩

/-- At the tick one delay after a slot began a node that takes part votes, if it has not yet. -/
private theorem past_act {m : TodayCalls.State (protocol S rho hn c W η on)} {s : Nat} :
    Past s (m.act (4 * s + 5)) := by
  unfold TodayCalls.State.act
  split_ifs with h1 h2 h3
  · refine .inl ?_
    change (4 * s + 5) / 4 - 1 + 1 = s + 1
    omega
  · omega
  · refine .inl ?_
    by_contra h
    exact h2 ⟨by omega, fun h' => h (by omega)⟩
  · refine .inr ?_
    by_contra h
    exact h1 ⟨by omega, by omega⟩

omit [Ordered S rho hn] in
/-- A vote among the calls of a step belongs to a cut. -/
private theorem mem_upToCut {b s : Nat} {x : V} {X : Name S rho hn}
    (h : .vote s x X ∈ upToCut S rho hn v T b) :
    ∃ q < b, InStep S rho hn v T q ∧ .vote s x X ∈ callsOf S rho hn q := by
  classical
  obtain ⟨q, hq, h⟩ := List.mem_flatMap.1 h
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hq
  refine ⟨q, List.mem_range.1 h1, of_decide_eq_true h2, ?_⟩
  by_cases hB : ∃ B, (simTraceAt S rho hn).label q = some (.fg (.block B true))
  · obtain ⟨B, hB⟩ := hB
    rw [took_accept hB] at h
    cases List.mem_singleton.1 h
  · rwa [took_other fun B h => hB ⟨B, h⟩] at h

/-- **What a node has when it votes at cut `k`**: a vote among its calls until then came at an
earlier cut, or it is the one that makes the node vote. -/
@[expose] def Until (S : Setup) (rho : Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (v : V) (s k : Nat) (l : List (TodayCalls.Call V (Name S rho hn))) : Prop :=
  ∀ x X, .vote s x X ∈ l → (simTraceAt S rho hn).MsgCallAt (rho.ownKey v) k
      ⟨rho.ownKey x, s, X.root⟩ ∨
    ∃ q < k, (simTraceAt S rho hn).node q = rho.ownKey v ∧ .vote s x X ∈ callsOf S rho hn q

/-- **A vote that a call `d` sets off**, a vote or a block. `b` is the cut at which it comes in. -/
private theorem voting_at (hc : Faithful S rho on) (hs : StartAgrees S rho hn on)
    (ho : CallsAgree S rho hn on) {s b : Nat}
    {ℓ : ACLabel (goldilocksNode (params (E := E) S hn))}
    (hℓ : (simTraceAt S rho hn).CallAt (rho.ownKey v) k (.ac ℓ)) {e : _} (he : e ∈ ℓ.emits)
    (hes : e.msg.slot = s + 1) (hbk : b ≤ k)
    (hbt : (simTraceAt S rho hn).time b = (simTraceAt S rho hn).time k)
    {a : Cut (goldilocksNode (params (E := E) S hn))}
    (hb : (simTraceAt S rho hn).CallAt (rho.ownKey v) b a)
    (hbr : ∀ ℓ', a = .ac ℓ' → ℓ'.call ≠ .restart ∧ ℓ'.call ≠ .tick)
    (hbB : ¬ Between S rho hn (rho.ownKey v) b)
    (hac : ((simTraceAt S rho hn).state (rho.ownKey v) b).ac =
      ((simTraceAt S rho hn).state (rho.ownKey v) k).ac) {d : TodayCalls.Call V (Name S rho hn)}
    (hup : ∀ T, InStep S rho hn v T b → InStep S rho hn v T k →
      upToCut S rho hn v T (k + 1) = upToCut S rho hn v T b ++
        d :: ℓ.emits.map fun e => voteCall S rho hn e.msg)
    (hd : ∀ T (m : TodayCalls.State (protocol S rho hn c W η on)), InStep S rho hn v T b →
      Agree c W η ((simTraceAt S rho hn).state (rho.ownKey v) b) T m →
        Casts s ((simTraceAt S rho hn).state (rho.ownKey v) k) e.readPoint (m.take T d))
    (hdm : ∀ x X, d = .vote (s + 1) x X → (simTraceAt S rho hn).MsgCallAt (rho.ownKey v) k
      ⟨rho.ownKey x, s + 1, X.root⟩) :
    Casts s ((simTraceAt S rho hn).state (rho.ownKey v) k) e.readPoint
      ((run S rho hn c W η on).voting v s) ∧
        Until S rho hn v (s + 1) k (((run S rho hn c W η on).step v (4 * s + 4)).take
          (Optimistic.untilVote (run S rho hn c W η on) v (s + 1))) := by
  obtain ⟨⟨f1, -, f3⟩, -⟩ := cast_state hc hℓ e he
  obtain ⟨-, -, hj⟩ := emits_read hc hℓ e he
  obtain ⟨hslot, T, hT, hw⟩ := vote_time hc hℓ he hes
  have hkr : ¬ (simTraceAt S rho hn).RestartAt (rho.ownKey v) k := by
    rintro ⟨ℓ', hℓ', hr⟩
    cases Option.some.inj (hℓ.2.symm.trans hℓ'.2)
    have := congrArg Prod.snd (ac_cut hc hℓ).2.1
    rw [hr] at this
    change [] = ℓ.emits at this
    exact absurd (this ▸ he) List.not_mem_nil
  have hbr' : ¬ (simTraceAt S rho hn).RestartAt (rho.ownKey v) b := by
    rintro ⟨ℓ', hℓ', hr⟩
    exact (hbr ℓ' (Option.some.inj (hb.2.symm.trans hℓ'.2))).1 hr
  have ik : InStep S rho hn v (T + 1) k := ⟨hℓ.1, by rw [ite_eq_right hkr]; exact hw⟩
  have ib : InStep S rho hn v (T + 1) b := ⟨hb.1, by rw [ite_eq_right hbr', hbt]; exact hw⟩
  have hge : time E T ≤ (simTraceAt S rho hn).time k := time_step (E := E) T ▸ hw.1
  have agree := fun {b'} (h1 : b ≤ b') (h2 : b' ≤ k + 1) =>
    agree_within (c := c) (W := W) (η := η) (v := v) (b := b') hc ho (agree_pre hc hs ho T)
      (fun i hi _ => .inl ((simTraceAt_time_mono S rho hn hc.valid (by omega : i ≤ k)).trans_lt
        hw.2)) (fun i hi hci hx => ((inStep_iff hb.1).1 ib).1 (by
          rcases (h1.trans hi).lt_or_eq with h | rfl
          · exact hx.of_lt hc ⟨_, hb⟩ h
          · exact hx)) (fun i ℓ' hℓ' ht' he' => by
        by_contra hi
        have hbi : b ≤ i := h1.trans (not_lt.1 hi)
        have hti : (simTraceAt S rho hn).time b = (simTraceAt S rho hn).time i :=
          le_antisymm (simTraceAt_time_mono S rho hn hc.valid hbi) (he' ▸ hbt ▸ hge)
        rcases hbi.lt_or_eq with h | rfl
        · exact hbr' (restart_of_tick hc hℓ' ht' h ⟨_, hb⟩ hti)
        · exact (hbr ℓ' (Option.some.inj (hb.2.symm.trans hℓ'.2))).2 ht')
  have h1 := agree le_rfl (by omega) hbB
  have hnp : ¬ Past s ((upToCut S rho hn v (T + 1) b).foldl (TodayCalls.State.take (T + 1))
      ((run S rho hn c W η on).state v T)) :=
    not_past h1 hslot (by omega) (by unfold joined at hj ⊢; rw [hac]; exact hj)
      (by rw [hac]; exact f3)
  rcases hT with rfl | ⟨rfl, hTk⟩
  swap
  · -- after the tick it is too late
    have hu := call_up S rho hn ⟨hc.valid, hc.signed⟩ ⟨_, hℓ⟩
    rw [hTk] at hu
    rw [state_up hu] at hnp
    exact absurd (past_act.foldl (.inr rfl) _) hnp
  have hC := hd _ _ ib h1
  have hvd : (((upToCut S rho hn v (4 * s + 4 + 1) b).foldl (TodayCalls.State.take (4 * s + 4 + 1))
      ((run S rho hn c W η on).state v (4 * s + 4))).take (4 * s + 5) d).voted = s + 1 := by
    obtain ⟨m₀, hm⟩ := hC.settles
    exact (congrArg _ hm).trans rfl
  -- the state right after the call
  obtain ⟨l, hl⟩ := upToCut_prefix (S := S) (rho := rho) (hn := hn) (v := v) (T := 4 * s + 4 + 1)
    (le_max_left (k + 1) (cutMap S rho hn rho.events.length))
  have hstep := step_eq (c := c) (W := W) (η := η) (T := 4 * s + 4) (v := v) hc
    (b := max (k + 1) (cutMap S rho hn rho.events.length)) fun j h1 ⟨l, hl⟩ => by
      exact absurd (lt_cuts S rho hn (by rw [hl.2]; exact nofun))
        (not_lt.2 ((le_max_right _ _).trans h1))
  rw [hl, hup _ ib ik, List.append_assoc, List.cons_append] at hstep
  refine ⟨voting_early hstep hnp hvd ▸ hC, fun x X hx => ?_⟩
  -- the calls until the one that makes it vote
  have e1 : ((run S rho hn c W η on).within v (4 * (s + 1))
      ((upToCut S rho hn v (4 * s + 4 + 1) b).length + 1)).voted = s + 1 := by
    change TodayCalls.State.voted ((((run S rho hn c W η on).step v (4 * s + 4)).take _).foldl
      (TodayCalls.State.take (4 * s + 4 + 1)) _) = _
    rw [hstep, List.take_length_add_append, List.take_succ_cons, List.take_zero, List.foldl_append]
    exact hvd
  have hle : Optimistic.untilVote (run S rho hn c W η on) v (s + 1) ≤
      (upToCut S rho hn v (4 * s + 4 + 1) b).length + 1 := by
    classical
    unfold Optimistic.untilVote
    rw [dite_eq_left ⟨_, e1⟩]
    exact Nat.find_min' _ e1
  have hx := (List.take_prefix_take_left hle).subset hx
  rw [hstep, List.take_length_add_append, List.take_succ_cons, List.take_zero] at hx
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨q, hq, hin, hx⟩ := mem_upToCut hx
    exact .inr ⟨q, hq.trans_le hbk, hin.1, hx⟩
  · exact .inl (hdm x X (List.mem_singleton.1 hx).symm)

/-- **When a node votes**, the node here has just settled its vote, and the nodes agree. -/
theorem voting (hc : Faithful S rho on) (hs : StartAgrees S rho hn on)
    (ho : CallsAgree S rho hn on) {s : Nat}
    {ℓ : ACLabel (goldilocksNode (params (E := E) S hn))}
    (hℓ : (simTraceAt S rho hn).CallAt (rho.ownKey v) k (.ac ℓ)) {e : _} (he : e ∈ ℓ.emits)
    (hes : e.msg.slot = s + 1) :
    Casts s ((simTraceAt S rho hn).state (rho.ownKey v) k) e.readPoint
      ((run S rho hn c W η on).voting v s) ∧
        Until S rho hn v (s + 1) k (((run S rho hn c W η on).step v (4 * s + 4)).take
          (Optimistic.untilVote (run S rho hn c W η on) v (s + 1))) := by
  have h0 := simTraceAt_time_nonneg S rho hn hc.valid k
  obtain ⟨-, -, hjn⟩ := emits_read hc hℓ e he
  have hacc : ∀ {j B}, (simTraceAt S rho hn).AcceptAt (rho.ownKey v) j B →
      ∀ ℓ', ¬ (simTraceAt S rho hn).CallAt (rho.ownKey v) j (.ac ℓ') :=
    fun hB ℓ' hℓ' => absurd (hB.2.symm.trans hℓ'.2) (by simp)
  have hno : (ℓ.call = .tick ∨ (∃ x, ℓ.call = .message x) ∨ ∃ B, ℓ.call = .block B) := by
    have hem := congrArg Prod.snd (ac_cut hc hℓ).2.1
    cases h : ℓ.call with
    | tick => exact .inl rfl
    | message x => exact .inr (.inl ⟨x, rfl⟩)
    | block B => exact .inr (.inr ⟨B, rfl⟩)
    | _ =>
      rw [h] at hem
      change [] = ℓ.emits at hem
      exact absurd (hem ▸ he) List.not_mem_nil
  have htook : ∀ T, InStep S rho hn v T k →
      upToCut S rho hn v T (k + 1) = upToCut S rho hn v T k ++ callsOf S rho hn k := fun T h => by
    rw [upToCut_in h, took_other fun B hB => absurd (hℓ.2.symm.trans hB) (by simp)]
  rcases hno with ht | ⟨x, hx⟩ | ⟨B, hB⟩
  · -- at the tick
    obtain ⟨⟨f1, -, f3⟩, -⟩ := cast_state hc hℓ e he
    obtain ⟨hslot, T, hT, hw⟩ := vote_time hc hℓ he hes
    obtain ⟨q, hq⟩ := tick_time hc hℓ ht
    obtain rfl : q = T := by
      have h1 := time_lt (hq ▸ hw.2)
      by_contra h
      have := time_lt_succ (E := E) q
      have := time_le (E := E) (by omega : q + 1 ≤ T)
      have := hq ▸ time_step (E := E) T ▸ hw.1
      linarith
    obtain rfl : q = 4 * s + 5 := by
      rcases hT with rfl | ⟨h, -⟩
      swap
      · exact h
      refine absurd (tick_silent hc hℓ ht ?_) (List.ne_nil_of_mem he)
      have := ts_eq (S := S) (hn := hn) (E := E) (s + 1) 1
      rw [Nat.cast_one, one_mul] at this
      rw [hslot, this, hq]
      exact (time_lt_succ (E := E) (4 * s + 4)).ne
    have base := agree_pre (c := c) (W := W) (η := η) (v := v) hc hs ho (4 * s + 5) k
      (fun i hi hci => (before_of_lt_tick hc hℓ ht hq hci).2 hi)
      fun i hi hci hb => absurd ((before_of_lt_tick hc hℓ ht hq hci).1 hb) hi.not_gt
    have hnp := not_past base hslot (by omega) hjn f3
    have hup := call_up S rho hn ⟨hc.valid, hc.signed⟩ ⟨_, hℓ⟩
    rw [hq] at hup
    refine ⟨?_, fun x X hx => ?_⟩
    · rw [voting_late hnp, state_up hup]
      exact (vote_tick hc hℓ ht hq base).2.2.1 e he s hes
    · -- all calls of the step come before the tick
      have hx := List.mem_of_mem_take hx
      have hx := (List.mem_append.1 hx).resolve_left fun h => by
        obtain ⟨b, -, hb⟩ := List.mem_map.1 h
        cases hb
      obtain ⟨q, -, hin, hx⟩ := (mem_calls S rho hn).1 hx
      refine .inr ⟨q, ?_, hin.1, hx⟩
      by_contra hqk
      have h1 := simTraceAt_time_mono S rho hn hc.valid (not_lt.1 hqk)
      rcases (inStep_le S rho hn hin).lt_or_eq with h2 | h2
      · rw [hq] at h1
        exact absurd h1 (not_le.2 h2)
      · -- only a restart comes at this time, and before the tick
        have h3 := hin.2
        split_ifs at h3 with hr
        · obtain ⟨l, hl⟩ := callsOf_restart S rho hn hr
          obtain ⟨ℓ', hℓ', hr'⟩ := id hr
          rcases (not_lt.1 hqk).lt_or_eq with hlt | rfl
          · have := (simTraceAt_goldilocksRun S rho hn ⟨hc.valid, hc.signed⟩)
            obtain ⟨u, -, hu, -, hu'⟩ := this.sleep_of_restart _ q
              (simTraceAt_call_honest S rho hn hc.valid hℓ') ⟨ℓ', hℓ', hr'⟩
            have h4 := (hu' k hlt ⟨_, hℓ⟩).trans hu
            rw [hq, h2] at h4
            exact absurd h4 (lt_irrefl _)
          · cases Option.some.inj (hℓ.2.symm.trans hℓ'.2)
            exact absurd (ht.symm.trans hr') nofun
        · exact absurd h2 h3.2.ne
  · -- a vote comes in
    refine voting_at hc hs ho hℓ he hes le_rfl rfl hℓ ?_ ?_ rfl
      (d := voteCall S rho hn x) (fun T hT _ => ?_) (fun T m hT h => ?_) fun x' X hd => ?_
    · rintro _ ⟨⟩
      rw [hx]
      exact ⟨nofun, nofun⟩
    · rintro ⟨j, B, rfl, hj⟩
      obtain ⟨ℓ', hℓ', hb, -⟩ := accept_next hc hj
      cases Option.some.inj (hℓ.2.symm.trans hℓ'.2)
      exact absurd (hx.symm.trans hb) nofun
    · rw [htook T hT]
      unfold callsOf
      rw [hℓ.2]
      dsimp only
      rw [hx]
      rfl
    · exact (vote_other hc hT (fun B hB => absurd (hℓ.2.symm.trans hB.2) (by simp))
        (fun ℓ' hℓ' => by
          cases Option.some.inj (hℓ.2.symm.trans hℓ')
          rw [hx]
          exact ⟨nofun, nofun⟩) h).2.2.1 ℓ x hℓ.2 hx e he s hes
    · refine ⟨ℓ, hℓ, ?_⟩
      obtain ⟨x1, x2, x3⟩ := x
      injection hd with h1 h2 h3
      subst h1 h2 h3
      rw [hx, show rho.ownKey (rho.key x1) = x1 from rho.key.symm_apply_apply x1]
  · -- a block comes in
    obtain ⟨j, B', rfl, hj⟩ := between_of_block hc hℓ hB
    obtain ⟨ℓ', hℓ', hb, ht⟩ := accept_next hc hj
    cases Option.some.inj (hℓ.2.symm.trans hℓ'.2)
    cases hB.symm.trans hb
    have hac := ac_same hc (hacc hj)
    refine voting_at hc hs ho hℓ he hes j.le_succ ht.symm hj nofun ?_ hac.symm
      (d := .block ⟨B.root⟩) (fun T hT hT' => ?_) (fun T m hT h => ?_) nofun
    · rintro ⟨i, B', rfl, hi⟩
      obtain ⟨ℓ', hℓ', -⟩ := accept_next hc hi
      exact hacc hj _ hℓ'
    · rw [htook T hT', upToCut_in hT, took_accept hj.2, List.append_assoc,
        calls_tick hℓ.2 (by rw [hB]; exact ⟨nofun, nofun⟩)]
      rfl
    · exact (vote_block hc hT hj h).2.2.1 ℓ hℓ e he s hes

end Step

/-- **The nodes agree whenever the rules read them**, if they start alike and each call keeps them
in agreement. -/
theorem readsAgree (hs : StartAgrees S rho hn on) (ho : CallsAgree S rho hn on) :
    ReadsAgree S rho hn on where
  proposing _ _ _ hc _ _ _ _ hℓ ht hT := proposing hc hs ho hℓ ht hT
  counting _ _ _ hc _ _ _ _ hℓ ht hT := counting hc hs ho hℓ ht hT
  voting _ _ _ hc _ _ _ _ hℓ _ he hes := (voting hc hs ho hℓ he hes).1.agree
  signing _ _ _ hc _ _ _ _ hℓ ht hT := signing hc hs ho hℓ ht hT

end Consensus.Layers.Slots.TodayRun

set_option linter.style.whitespace false
set_option linter.style.longLine false

/-- info: 'Consensus.Layers.Slots.TodayRun.readsAgree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.readsAgree
end

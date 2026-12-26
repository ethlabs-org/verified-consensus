module
public import ConsensusLeanTest.Layers.Slots.TodayRunSteps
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

The last two need that a node's own vote sets off no other vote (`fold_own`). It is a vote of the
slot of now, and a node that looks for a vote reads only the votes of the slot before
(`early_votes`). -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Goldilocks.AC

/-- A tick that makes a node vote does only this. -/
private theorem tick_cast {sp : ACParams} {FGP : Type} {y : Fin sp.n} {A : ACState sp.n}
    {Φ : Frm sp.n FGP} {t : Time} (h : (acOnTick sp y A Φ t).2 ≠ []) :
    acOnTick sp y A Φ t = tryVote sp y A Φ t := by
  have hd := sp.toParams.hΔ
  have hv := acOnTick_vote_phase h
  refine Prod.ext ?_ ?_
  · rw [acOnTick_state_eq_phases, ite_eq_right (not_not.2 hv.1)]
    dsimp only
    rw [ite_eq_left hv.2]
    exact ite_eq_right fun h => by linarith [h.1, hv.2]
  · rw [acOnTick_emissions_eq, ite_eq_left hv]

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
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V}

/-! ## What calls leave as it is -/

section Early

variable {B : Type} [PartialOrder B] [OrderBot B] {P : TodayCalls.Parts V B}
  {m : TodayCalls.State P} {T s : Nat}

omit [Fintype V] [DecidableEq V] [OrderBot B] in
private theorem view_congr {a b : TodayCalls.State P} (h1 : a.votes s = b.votes s)
    (h2 : a.known = b.known) (h3 : a.came = b.came) : a.view s = b.view s := by
  cases a
  cases b
  subst h2 h3
  unfold TodayCalls.State.view TodayCalls.State.had
  dsimp only at h1 ⊢
  rw [h1]
  rfl

variable [Fact (P.early = none)]

omit [Fintype V] [DecidableEq V] [OrderBot B] in
private theorem early_idle (h : ¬ (T % 4 = 1 ∧ 5 ≤ T)) : m.tryEarly T = m := by
  rw [TodayCalls.tryEarly_off]
  refine ite_eq_right fun h' => h ⟨h'.1, ?_⟩
  have := h'.2.1.1
  omega

omit [Fintype V] [DecidableEq V] [OrderBot B] in
/-- A node that looks for an early vote does not read the votes of other slots. -/
private theorem early_votes (hs : T % 4 = 1 → 5 ≤ T → s ≠ T / 4 - 1) (X : Set ((V × B) × Nat)) :
    ({ m with votes := Function.update m.votes s X } : TodayCalls.State P).tryEarly T =
      { m.tryEarly T with votes := Function.update m.votes s X } := by
  by_cases h : T % 4 = 1 ∧ 5 ≤ T
  swap
  · rw [early_idle h, early_idle h]
  have hs := (hs h.1 h.2).symm
  generalize hw : Function.update m.votes s X = w
  have e : w (T / 4 - 1) = m.votes (T / 4 - 1) := by rw [← hw, Function.update_of_ne hs]
  have e1 : ({ m with votes := w } : TodayCalls.State P).settle (T / 4 - 1) =
      { m.settle (T / 4 - 1) with votes := w } := by
    unfold TodayCalls.State.settle
    rw [view_congr (a := { m with votes := w }) (b := m) e rfl rfl]
    rfl
  have e2 : ∀ H, ({ m.settle (T / 4 - 1) with votes := w } : TodayCalls.State P).IsVoteHead
      (T / 4 - 1) H ↔ (m.settle (T / 4 - 1)).IsVoteHead (T / 4 - 1) H := by
    intro H
    unfold TodayCalls.State.IsVoteHead
    rw [view_congr (a := { m.settle (T / 4 - 1) with votes := w })
      (b := m.settle (T / 4 - 1)) e rfl rfl]
    exact Iff.rfl
  have e3 : ∀ H, (({ m with votes := w } : TodayCalls.State P).settle (T / 4 - 1)).IsVoteHead
      (T / 4 - 1) H ↔ (m.settle (T / 4 - 1)).IsVoteHead (T / 4 - 1) H := by rw [e1]; exact e2
  rw [TodayCalls.tryEarly_off, TodayCalls.tryEarly_off]
  dsimp only
  by_cases hg : T % 4 = 1 ∧ m.Joined T ∧ m.voted ≠ T / 4 - 1 + 1 ∧ ∃ Q ∈ m.open' (T / 4 - 1),
      ∃ H, (m.settle (T / 4 - 1)).IsVoteHead (T / 4 - 1) H ∧ (Q.parent = H ∨ Q.block = H)
  · rw [ite_eq_left hg]
    refine (ite_eq_left ?_).trans e1
    exact ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.imp fun Q h => ⟨h.1, h.2.imp fun H h =>
      ⟨(e3 H).2 h.1, h.2⟩⟩⟩
  · rw [ite_eq_right hg]
    refine ite_eq_right fun h => hg ?_
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.imp fun Q h => ⟨h.1, h.2.imp fun H h =>
      ⟨(e3 H).1 h.1, h.2⟩⟩⟩

omit [Fintype V] [DecidableEq V] [OrderBot B] in
private theorem early_twice : (m.tryEarly T).tryEarly T = m.tryEarly T := by
  by_cases h : m.tryEarly T = m
  · rw [h, h]
  have e : m.tryEarly T = m.settle (T / 4 - 1) := by
    rw [TodayCalls.tryEarly_off] at h ⊢
    split_ifs at h ⊢
    · rfl
    · exact absurd rfl h
  rw [e]
  rw [TodayCalls.tryEarly_off]
  exact ite_eq_right fun h => h.2.2.1 rfl

omit [Fintype V] [DecidableEq V] in
private theorem vote_early (x : V) (X : B) :
    (m.take T (.vote s x X)).tryEarly T = m.take T (.vote s x X) := by
  unfold TodayCalls.State.take
  dsimp only
  split_ifs
  · exact early_twice
  · exact early_twice

omit [Fintype V] [DecidableEq V] in
/-- A call that makes a node vote settles its vote, and does nothing after that. -/
private theorem take_settles (d : TodayCalls.Call V B) (h0 : m.voted ≠ s + 1)
    (h1 : (m.take (4 * s + 5) d).voted = s + 1) :
    ∃ m' : TodayCalls.State P, m.take (4 * s + 5) d = m'.settle s := by
  have key : ∀ m : TodayCalls.State P, m.voted ≠ s + 1 →
      (m.tryEarly (4 * s + 5)).voted = s + 1 →
        ∃ m' : TodayCalls.State P, m.tryEarly (4 * s + 5) = m'.settle s := by
    intro m h0 h1
    rw [TodayCalls.tryEarly_off] at h1 ⊢
    rw [show (4 * s + 5) / 4 - 1 = s by omega] at h1 ⊢
    split_ifs at h1 ⊢
    · exact ⟨m, rfl⟩
    · exact absurd h1 h0
  unfold TodayCalls.State.take at h1 ⊢
  cases d with
  | restart => exact absurd h1 (Nat.succ_ne_zero s).symm
  | block b =>
    dsimp only at h1 ⊢
    split_ifs at h1 ⊢
    · exact absurd h1 h0
    · exact key _ h0 h1
  | vote s' x X =>
    dsimp only at h1 ⊢
    split_ifs at h1 ⊢
    · exact key _ h0 h1
    · exact key _ h0 h1

omit [Fintype V] [DecidableEq V] in
/-- **A node's own votes** change only the votes that it has. -/
private theorem fold_own (l : List (TodayCalls.Call V B))
    (hl : ∀ c ∈ l, ∃ s x X, c = .vote s x X ∧ (T % 4 = 1 → 5 ≤ T → s ≠ T / 4 - 1)) :
    ∀ {m : TodayCalls.State P}, m.tryEarly T = m →
      ∃ u, l.foldl (TodayCalls.State.take T) m = { m with votes := u } := by
  induction l with
  | nil => exact fun _ => ⟨_, rfl⟩
  | cons d l ih =>
    intro m hm
    obtain ⟨s, x, X, rfl, hs⟩ := hl d (.head _)
    obtain ⟨u, hu⟩ : ∃ u, m.take T (.vote s x X) = { m with votes := u } := by
      unfold TodayCalls.State.take
      dsimp only
      split_ifs
      · exact ⟨_, (early_votes hs _).trans (by rw [hm])⟩
      · exact ⟨_, hm⟩
    obtain ⟨w, hw⟩ := ih (fun c hc => hl c (.tail _ hc)) (vote_early (m := m) (s := s) x X)
    exact ⟨w, hw.trans (by rw [hu])⟩

/-- The node has voted in slot `s + 1`, or it restarted too late to do so. -/
private def Past (s : Nat) (m : TodayCalls.State P) : Prop := m.voted = s + 1 ∨ 4 * s < m.since

omit [Fintype V] [DecidableEq V] [OrderBot B] in
private theorem Past.early (h : Past s m) (hT : T = 4 * s + 5 ∨ T = 4 * s + 6) :
    Past s (m.tryEarly T) := by
  rw [TodayCalls.tryEarly_off]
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
private theorem optimistic_off (hc : Clean S rho) (A : ACState (params (E := E) S hn).n)
    (Φ : (goldilocksNode (params (E := E) S hn)).Frm) (t : Time) :
    optimisticConfirmation (params (E := E) S hn) A Φ t = A := by
  have h : optimisticSelect (params (E := E) S hn) A Φ t = none :=
    ite_eq_left (.inr (.inr (.inr hc.optimistic)))
  unfold optimisticConfirmation
  rw [h]

omit [Ordered S rho hn] in
/-- **The state in which a node votes** is that before the call, with its locks moved. After the
call, only its own vote is new. -/
theorem cast_state (hc : Clean S rho) {y : Fin (Fintype.card V)}
    {ℓ : ACLabel (goldilocksNode (params (E := E) S hn))}
    (hℓ : (simTraceAt S rho hn).CallAt y k (.ac ℓ)) :
    ∀ e ∈ ℓ.emits,
      let sp := params (E := E) S hn
      let t := (simTraceAt S rho hn).time k
      let A := ((simTraceAt S rho hn).state y k).ac
      let A' := ((simTraceAt S rho hn).state y (k + 1)).ac
      (e.msg.slot = sp.slot t ∧ t ≤ sp.ts (sp.slot t) + sp.Δ ∧ A.votedSlot ≠ sp.slot t) ∧
        (e.readPoint.votedSlot = sp.slot t ∧ e.readPoint.saved = A.saved ∧ ∃ W, 0 < sp.slot t →
          e.readPoint.locks = unlock sp A.locks ℓ.frame t ((sp.slot t : Int) - 1) W) ∧
        A'.votedSlot = sp.slot t ∧ A'.locks = e.readPoint.locks ∧
        A'.saved = e.readPoint.saved ∧ A'.blockStamp = e.readPoint.blockStamp ∧
        A'.restartTime = e.readPoint.restartTime := by
  have key : ∀ (A : ACState (params (E := E) S hn).n)
      (Φ : (goldilocksNode (params (E := E) S hn)).Frm) (t : Time),
      let sp := params (E := E) S hn
      let r := tryVote sp y A Φ t
      ∀ e ∈ r.2, (e.msg.slot = sp.slot t ∧ t ≤ sp.ts (sp.slot t) + sp.Δ ∧
          A.votedSlot ≠ sp.slot t) ∧
        (e.readPoint.votedSlot = sp.slot t ∧ e.readPoint.saved = A.saved ∧ ∃ W, 0 < sp.slot t →
          e.readPoint.locks = unlock sp A.locks Φ t ((sp.slot t : Int) - 1) W) ∧
        r.1.votedSlot = sp.slot t ∧ r.1.locks = e.readPoint.locks ∧
        r.1.saved = e.readPoint.saved ∧ r.1.blockStamp = e.readPoint.blockStamp ∧
        r.1.restartTime = e.readPoint.restartTime := by
    intro A Φ t
    dsimp only
    refine tryVote_ind (P := fun r => ∀ e ∈ r.2, (e.msg.slot = (params (E := E) S hn).slot t ∧
        t ≤ (params (E := E) S hn).ts ((params (E := E) S hn).slot t) + (params (E := E) S hn).Δ ∧
          A.votedSlot ≠ (params (E := E) S hn).slot t) ∧
        (e.readPoint.votedSlot = (params (E := E) S hn).slot t ∧ e.readPoint.saved = A.saved ∧
          ∃ W, 0 < (params (E := E) S hn).slot t → e.readPoint.locks =
            unlock (params (E := E) S hn) A.locks Φ t (((params (E := E) S hn).slot t : Int) - 1)
              W) ∧
        r.1.votedSlot = (params (E := E) S hn).slot t ∧ r.1.locks = e.readPoint.locks ∧
        r.1.saved = e.readPoint.saved ∧ r.1.blockStamp = e.readPoint.blockStamp ∧
        r.1.restartTime = e.readPoint.restartTime)
      (fun _ h => absurd h List.not_mem_nil) (fun _ _ _ _ _ h => absurd h List.not_mem_nil)
      fun L hL hv _ e he => ?_
    obtain rfl := List.mem_singleton.1 he
    have hs : (votePoint (params (E := E) S hn) L A ((params (E := E) S hn).slot t)).saved =
        A.saved := by rw [votePoint_eq]; split <;> rfl
    rw [ownVote_readPoint, ownVote_msg, optimistic_off hc, admitVote_state]
    exact ⟨⟨rfl, hv.time_le, hv.not_voted⟩, ⟨votePoint_votedSlot .., hs, _,
      fun h => (votePoint_locks ..).trans ((ite_eq_left h).trans hL)⟩, votePoint_votedSlot ..,
      rfl, rfl, rfl, rfl⟩
  obtain ⟨-, h, -⟩ := ac_cut hc hℓ
  have h1 : ((goldilocksNode (params (E := E) S hn)).step y ((simTraceAt S rho hn).state y k).ac
      ℓ.frame ((simTraceAt S rho hn).time k) ℓ.call).1 = _ := congrArg Prod.fst h
  have h2 : ((goldilocksNode (params (E := E) S hn)).step y ((simTraceAt S rho hn).state y k).ac
      ℓ.frame ((simTraceAt S rho hn).time k) ℓ.call).2 = _ := congrArg Prod.snd h
  clear h
  dsimp only at h1 h2
  intro e he
  dsimp only
  rw [← h1]
  rw [← h2] at he
  generalize (simTraceAt S rho hn).time k = t at *
  generalize ((simTraceAt S rho hn).state y k).ac = A at *
  cases h : ℓ.call with
  | message x =>
    have q : (goldilocksNode (params (E := E) S hn)).step y A ℓ.frame t (.message x) =
        tryVote (params (E := E) S hn) y (admitVote (params (E := E) S hn) A t x) ℓ.frame t := by
      change tryVote _ y (optimisticConfirmation _ (admitVote _ A t x) _ t) _ t = _
      rw [optimistic_off hc]
    rw [h, q] at he
    rw [q]
    have := key _ _ _ e he
    rwa [show (admitVote (params (E := E) S hn) A t x).votedSlot = A.votedSlot by
      rw [admitVote_state], show (admitVote (params (E := E) S hn) A t x).saved = A.saved by
      rw [admitVote_state], show (admitVote (params (E := E) S hn) A t x).locks = A.locks by
      rw [admitVote_state]] at this
  | block B =>
    have q : (goldilocksNode (params (E := E) S hn)).step y A ℓ.frame t (.block B) =
        tryVote (params (E := E) S hn) y (blockReceipt (params (E := E) S hn) A t B) ℓ.frame t := by
      change tryVote _ y (optimisticConfirmation _ (blockReceipt _ A t B) _ t) _ t = _
      rw [optimistic_off hc]
    rw [h, q] at he
    rw [q]
    exact key _ _ _ e he
  | tick =>
    rw [h] at he
    have hv : acOnTick (params (E := E) S hn) y A ℓ.frame t =
        tryVote (params (E := E) S hn) y A ℓ.frame t := tick_cast (List.ne_nil_of_mem he)
    have q : (goldilocksNode (params (E := E) S hn)).step y A ℓ.frame t .tick =
        tryVote (params (E := E) S hn) y A ℓ.frame t := hv
    rw [q] at he ⊢
    exact key _ _ _ e he
  | proposal => rw [h] at he; exact absurd he List.not_mem_nil
  | toFG => rw [h] at he; exact absurd he List.not_mem_nil
  | restart => rw [h] at he; exact absurd he List.not_mem_nil

omit [Ordered S rho hn] in
/-- **The votes that a call makes a node cast** are calls that set off no other vote. -/
private theorem own_calls (hc : Clean S rho) {y : Fin (Fintype.card V)}
    {ℓ : ACLabel (goldilocksNode (params (E := E) S hn))}
    (hℓ : (simTraceAt S rho hn).CallAt y k (.ac ℓ))
    (hT : Within E T ((simTraceAt S rho hn).time k)) :
    ∀ d ∈ ℓ.emits.map fun e => voteCall S rho hn e.msg, ∃ s x X, d = .vote s x X ∧
      (T % 4 = 1 → 5 ≤ T → s ≠ T / 4 - 1) := by
  intro d hd
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd
  refine ⟨_, _, _, rfl, fun h1 h2 => ?_⟩
  rw [(cast_state hc hℓ e he).1.1, hT.slot (S := S) (hn := hn)
    (simTraceAt_time_nonneg S rho hn hc.valid k)]
  omega

omit [Ordered S rho hn] in
private theorem calls_tick {ℓ : ACLabel (goldilocksNode (params (E := E) S hn))}
    (hℓ : (simTraceAt S rho hn).label k = some (.ac ℓ))
    (h : ℓ.call ≠ .restart ∧ ∀ x, ℓ.call ≠ .message x) :
    callsOf S rho hn k = ℓ.emits.map fun e => voteCall S rho hn e.msg := by
  unfold callsOf
  rw [hℓ]
  dsimp only
  cases h' : ℓ.call <;> first | rfl | exact absurd h' h.1 | exact absurd h' (h.2 _)

/-- The votes of a tick change only the votes. -/
private theorem fold_tick (hc : Clean S rho) {y : Fin (Fintype.card V)}
    {ℓ : ACLabel (goldilocksNode (params (E := E) S hn))}
    (hℓ : (simTraceAt S rho hn).CallAt y k (.ac ℓ)) (ht : ℓ.call = .tick)
    (hT : (simTraceAt S rho hn).time k = time E T)
    (m : TodayCalls.State (protocol S rho hn c W η)) :
    ∃ u, (callsOf S rho hn k).foldl (TodayCalls.State.take (T + 1)) m = { m with votes := u } := by
  have h0 := simTraceAt_time_nonneg S rho hn hc.valid k
  have hw : Within E (T + 1) ((simTraceAt S rho hn).time k) :=
    ⟨(time_step T).le.trans hT.ge, hT.trans_lt (time_lt_succ T)⟩
  rw [calls_tick hℓ.2 (by rw [ht]; exact ⟨nofun, nofun⟩)]
  by_cases h4 : T % 4 = 0
  · rw [tick_silent hc hℓ ht ?_]
    · exact ⟨_, rfl⟩
    rw [hw.slot (S := S) (hn := hn) h0, hT, show (T + 1 - 1) / 4 = T / 4 by omega]
    have := ts_eq (S := S) (hn := hn) (E := E) (T / 4) 1
    rw [Nat.cast_one, one_mul] at this
    rw [this]
    intro h
    have := time_lt_succ (E := E) T
    rw [show T + 1 = 4 * (T / 4) + 1 by omega, ← h] at this
    exact lt_irrefl _ this
  · exact fold_own _ (own_calls hc hℓ hw) (early_idle fun h => by omega)

/-! ### When a node proposes and counts -/

private theorem proposing (hc : Clean S rho) (hs : StartAgrees S rho hn)
    (ho : CallsAgree S rho hn) {ℓ : ACLabel (goldilocksNode (params (E := E) S hn))}
    (hℓ : (simTraceAt S rho hn).CallAt (rho.ownKey v) k (.ac ℓ)) (ht : ℓ.call = .proposal)
    (hT : (simTraceAt S rho hn).time k = time E T) :
    Agree c W η ((simTraceAt S rho hn).state (rho.ownKey v) k) T
      ((run S rho hn c W η).state v T) := by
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
  have hact : (beforeAct S rho hn c W η v T).act T = beforeAct S rho hn c W η v T := by
    unfold TodayCalls.State.act
    rw [ite_eq_right (show ¬ (T % 4 = 1 ∧ _) from fun h => by omega),
      ite_eq_right (show ¬ T % 4 = 2 by omega), ite_self]
  rw [hact]
  refine h.congr h3 ?_
  rw [ht'] at h2
  exact (congrArg Prod.fst h2).symm.trans (tick_idle _ _ _ (by rw [he]; exact hst))

private theorem counting (hc : Clean S rho) (hs : StartAgrees S rho hn)
    (ho : CallsAgree S rho hn) {s : Nat}
    {ℓ : ACLabel (goldilocksNode (params (E := E) S hn))}
    (hℓ : (simTraceAt S rho hn).CallAt (rho.ownKey v) k (.ac ℓ)) (ht : ℓ.call = .tick)
    (hT : (simTraceAt S rho hn).time k = time E (4 * s + 6)) :
    Agree c W η ((simTraceAt S rho hn).state (rho.ownKey v) (k + 1)) (4 * s + 6)
      ((run S rho hn c W η).state v (4 * s + 6)) := by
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

private theorem block_early {m : TodayCalls.State (protocol S rho hn c W η)}
    {b : Name S rho hn} (h : ¬ TodayCalls.Refuses (text S rho hn) m.known ((T - 1) / 4) b) :
    (m.take T (.block b)).tryEarly T = m.take T (.block b) := by
  unfold TodayCalls.State.take
  dsimp only
  rw [ite_eq_right (show ¬ TodayCalls.Refuses (protocol S rho hn c W η).text m.known _ _ from h)]
  exact early_twice

omit [Ordered S rho hn] in
theorem own_eq (hc : Clean S rho) {B : Blk (params (E := E) S hn)}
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
    TodayCalls.State (protocol S rho hn c W η) :=
  (run S rho hn c W η).within v T ((run S rho hn c W η).own v T).toList.length

omit [DecidableEq V] [Ordered S rho hn] in
/-- What a node takes of its own at time `T` comes first in the next step. -/
private theorem ownFirst {P : TodayCalls.Parts V (Name S rho hn)} (r : TodayCalls.Run P) (v : V)
    (T : Nat) : r.OwnFirst v T (r.own v T).toList.length := by
  intro d hd
  unfold TodayCalls.Run.step at hd
  rw [List.take_left' (List.length_map _)] at hd
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hd
  exact .inl ⟨b, Option.mem_toList.1 hb, rfl⟩

private theorem signing (hc : Clean S rho) (hs : StartAgrees S rho hn)
    (ho : CallsAgree S rho hn) {ℓ : ACLabel (goldilocksNode (params (E := E) S hn))}
    (hℓ : (simTraceAt S rho hn).CallAt (rho.ownKey v) k (.ac ℓ)) (hf : ℓ.call = .toFG)
    (hT : (simTraceAt S rho hn).time k = time E T) :
    let n := (simTraceAt S rho hn).state (rho.ownKey v) k
    let m := ownOnly (S := S) (rho := rho) (hn := hn) c W η v T
    SameKnown (rho := rho) n m.known ∧ SameLocks c W η n (T + 1) m := by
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
          ((run S rho hn c W η).state v T)) := by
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
  -- only votes come on top of its own block
  suffices key : ∃ u, (upToCut S rho hn v (T + 1) k).foldl (TodayCalls.State.take (T + 1))
      ((run S rho hn c W η).state v T) = { ownOnly c W η v T with votes := u } by
    obtain ⟨u, e⟩ := key
    have h := h k hjk le_rfl (by
      rintro ⟨i, B, rfl, hi⟩
      obtain ⟨ℓ', hℓ', hb, -⟩ := accept_next hc hi
      cases Option.some.inj (hℓ.2.symm.trans hℓ'.2)
      exact absurd (hf.symm.trans hb) nofun)
    rw [e] at h
    exact ⟨h.known, h.locks.fast, h.locks.slow, h.locks.passed, h.locks.results⟩
  have hnone : (∀ B, ¬ (k = j + 4 ∧ (simTraceAt S rho hn).AcceptAt (rho.ownKey v) (j + 2) B)) →
      ownOnly c W η v T = (run S rho hn c W η).state v T := by
    intro hno
    have : own S rho hn v T = none := by
      refine dite_eq_right ?_
      rintro ⟨B, i, hB, hp, hi⟩
      obtain ⟨j', ℓ', ℓp, rfl, he', hℓ', ht', -, hℓp, hp', -⟩ := own_cuts hc hB hp
      obtain rfl := tick_unique hc hℓ' ht' hℓt ht (he'.trans (hi.trans he.symm))
      rcases hcase with rfl | ⟨ℓp, -, -, rfl | ⟨B', ⟨rfl, hB'⟩ | ⟨rfl, hB', -⟩⟩⟩
      · cases Option.some.inj (hℓ.2.symm.trans hℓp.2)
        exact absurd (hf.symm.trans hp') nofun
      · exact absurd (hℓ.2.symm.trans hB.2) (by simp)
      · exact absurd (((Trace.upTo_callAt _).1 hB').2.2.symm.trans hB.2) (by simp)
      · exact hno _ ⟨rfl, hB⟩
    unfold ownOnly TodayCalls.Run.within
    rw [show (run S rho hn c W η).own v T = none from this]
    rfl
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
  · rw [hnone fun B h => by omega, hj1]
    exact fold_tick hc hℓt ht he _
  · rw [hnone fun B h => by omega, hprop (by omega) hℓp hp]
    exact fold_tick hc hℓt ht he _
  · have hB := ((Trace.upTo_callAt _).1 hB).2
    rw [hnone fun B h => by omega, upToCut_in (inStep_at hB nofun (htime _ (by omega) (by omega))),
      hprop (by omega) hℓp hp, took_other fun B' hB' => by
        have := hB.2.symm.trans hB'
        simp at this]
    have : callsOf S rho hn (j + 2) = [] := by
      unfold callsOf
      rw [hB.2]
    rw [this, List.append_nil]
    exact fold_tick hc hℓt ht he _
  · have hB : (simTraceAt S rho hn).AcceptAt (rho.ownKey v) (j + 2) B :=
      ((Trace.upTo_callAt _).1 hB).2
    have hℓb := ((Trace.upTo_callAt _).1 hℓb).2
    have hpos : (simTraceAt S rho hn).pos (j + 2) ≠ 0 := hpos
    have t2 := htime (j + 2) (by omega) (by omega)
    have t3 := htime (j + 3) (by omega) (by omega)
    obtain ⟨j', ℓ', -, e', he', hℓ', ht', hem, -⟩ := own_cuts hc hB hpos
    obtain rfl : j' = j := by omega
    have hcj : callsOf S rho hn j' = [] := by
      rw [calls_tick hℓ'.2 (by rw [ht']; exact ⟨nofun, nofun⟩), hem]
      rfl
    have u2 := (hprop (by omega) hℓp hp).trans hcj
    have i2 : InStep S rho hn v (T + 1) (j' + 2) := inStep_at hB nofun t2
    have hk := (h (j' + 2) (by omega) (by omega) (by
      rintro ⟨i, B', e, hi⟩
      obtain rfl : i = j' + 1 := by omega
      exact absurd (((Trace.upTo_callAt _).1 hℓp).2.2.symm.trans hi.2) (by simp))).known
    rw [u2] at hk
    have hm : ownOnly c W η v T =
        ((run S rho hn c W η).state v T).take (T + 1) (.block ⟨B.root⟩) := by
      unfold ownOnly TodayCalls.Run.within TodayCalls.Run.step
      rw [show (run S rho hn c W η).own v T = _ from own_eq hc hB hpos t2]
      rfl
    rw [upToCut_in (inStep_at hℓb (by rintro _ ⟨⟩; rw [hb]; exact nofun) t3), upToCut_in i2, u2,
      took_accept hB.2, took_other fun B' hB' => absurd (hℓb.2.symm.trans hB') (by simp),
      calls_tick hℓb.2 (by rw [hb]; exact ⟨nofun, nofun⟩), hm, List.foldl_append]
    exact fold_own _ (own_calls hc hℓb ⟨(time_step T).le.trans t3.ge,
      t3.trans_lt (time_lt_succ T)⟩) (block_early (not_refuses hc i2 hB hk))

/-! ### When a node votes -/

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

/-- **The state in which a node votes** has the votes and locks of today's read point, if the two
agree after the call. -/
private theorem agree_reading {n n' : NodeState (goldilocksNode (params (E := E) S hn))}
    {m m' : TodayCalls.State (protocol S rho hn c W η)} {T' : Nat}
    {R : ACState (params (E := E) S hn).n} (h : Agree c W η n' T' m')
    {u : Nat → Set ((V × Name S rho hn) × Nat)} (e : m' = { m with votes := u })
    (e1 : n'.fg = n.fg) (e2 : n'.ac.blockStamp = R.blockStamp)
    (e3 : n'.ac.restartTime = R.restartTime) (e4 : n'.ac.locks = R.locks)
    (hv : SameVotes rho hn R.entries m.votes)
    (hvd : ∀ s, m.voted = s + 1 ↔ R.votedSlot = ((s + 1 : Nat) : Int))
    (hT : (T' - 1) / 4 ≤ (T - 1) / 4)
    (hr : ∀ i, (T - 2) / 4 ≤ i + S.k →
      Node.LockState.results m.locks i = (R.saved i).map Name.mk) :
    Agree c W η { n with ac := R } T m := by
  subst e
  obtain ⟨hk, hs, hl⟩ := h
  refine ⟨?_, ⟨hv, ?_, ?_, hvd⟩, ⟨?_, ?_, hl.passed, hr⟩⟩
  · obtain ⟨a1, a2, a3, a4⟩ := hk
    rw [e1] at a1 a2 a3 a4
    exact ⟨a1, a2, a3, a4⟩
  · have := hs.came
    rw [e2] at this
    exact this
  · have := hs.since
    rw [e3] at this
    exact this
  · have := hl.fast
    rw [e4] at this
    exact fun i L a b => this i L a (hT.trans b)
  · have := hl.slow
    rw [e4] at this
    exact fun i l C a b d => this i l C a b (hT.trans d)

/-- A node that takes part in slot `s + 1` and has not voted has not missed its vote. -/
private theorem not_past {n : NodeState (goldilocksNode (params (E := E) S hn))}
    {m : TodayCalls.State (protocol S rho hn c W η)} (h : Agree c W η n T m) {t : Time} {s : Nat}
    (hs : (params (E := E) S hn).slot t = s + 1) (hT : T / 4 = s + 1)
    (hj : joined (params (E := E) S hn) n.ac t)
    (hv : n.ac.votedSlot ≠ (params (E := E) S hn).slot t) : ¬ Past s m := by
  rintro (h' | h')
  · exact hv (by rw [hs]; exact (h.seen.voted s).1 h')
  · have := ((joined_iff (T := T) ⟨h.seen.votes, h.seen.came, h.seen.since⟩ hs hT).2 hj).2
    omega

omit [Ordered S rho hn] in
/-- A vote in slot `s + 1` is cast in the first delay of the slot, or right at its end. -/
theorem vote_time (hc : Clean S rho) {y : Fin (Fintype.card V)}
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
private theorem past_act {m : TodayCalls.State (protocol S rho hn c W η)} {s : Nat} :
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

/-- **A vote that a call `d` sets off**, a vote or a block. `b` is the cut at which it comes in. -/
private theorem voting_at (hc : Clean S rho) (hs : StartAgrees S rho hn)
    (ho : CallsAgree S rho hn) {s b : Nat}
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
    (hd : ∀ T (m : TodayCalls.State (protocol S rho hn c W η)), InStep S rho hn v T b →
      Agree c W η ((simTraceAt S rho hn).state (rho.ownKey v) b) T m →
        (m.take T d).tryEarly T = m.take T d ∧
          SameVotes rho hn e.readPoint.entries (m.take T d).votes) :
    (∃ m : TodayCalls.State (protocol S rho hn c W η),
        (run S rho hn c W η).voting v s = m.settle s) ∧
      Agree c W η { (simTraceAt S rho hn).state (rho.ownKey v) k with ac := e.readPoint }
        (4 * s + 5) ((run S rho hn c W η).voting v s) := by
  obtain ⟨⟨f1, -, f3⟩, ⟨f4, -⟩, f5, f6, f7, f8, f9⟩ := cast_state hc hℓ e he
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
      ((run S rho hn c W η).state v T)) :=
    not_past h1 hslot (by omega) (by unfold joined at hj ⊢; rw [hac]; exact hj)
      (by rw [hac]; exact f3)
  rcases hT with rfl | ⟨rfl, hTk⟩
  swap
  · -- after the tick it is too late
    have hu := call_up S rho hn ⟨hc.valid, hc.signed⟩ ⟨_, hℓ⟩
    rw [hTk] at hu
    rw [state_up hu] at hnp
    exact absurd (past_act.foldl (.inr rfl) _) hnp
  have h2 := agree (b' := k + 1) (by omega) le_rfl (by
    rintro ⟨i, B, e, hi⟩
    obtain rfl : k = i := by omega
    exact absurd (hℓ.2.symm.trans hi.2) (by simp))
  rw [hup _ ib ik, List.foldl_append, List.foldl_cons] at h2
  obtain ⟨d1, d2⟩ := hd _ _ ib h1
  obtain ⟨u, hu⟩ := fold_own _ (own_calls hc hℓ hw) d1
  rw [hu] at h2
  have hvd := (h2.seen.voted s).2 (by rw [f5, hslot])
  -- the state right after the call
  obtain ⟨l, hl⟩ := upToCut_prefix (S := S) (rho := rho) (hn := hn) (v := v) (T := 4 * s + 4 + 1)
    (le_max_left (k + 1) (cutMap S rho hn rho.events.length))
  have hstep := step_eq (c := c) (W := W) (η := η) (T := 4 * s + 4) (v := v) hc
    (b := max (k + 1) (cutMap S rho hn rho.events.length)) fun j h1 ⟨l, hl⟩ => by
      exact absurd (lt_cuts S rho hn (by rw [hl.2]; exact nofun))
        (not_lt.2 ((le_max_right _ _).trans h1))
  rw [hl, hup _ ib ik, List.append_assoc, List.cons_append] at hstep
  rw [voting_early hstep hnp hvd]
  refine ⟨take_settles _ (fun h => hnp (.inl h)) hvd, ?_⟩
  refine agree_reading h2 rfl (ac_cut hc hℓ).2.2 f8 f9 f6 d2 (fun s' => ?_) le_rfl fun i hi => ?_
  · rw [f4, hslot]
    exact ⟨fun h => by have := hvd.symm.trans h; omega, fun h => hvd.trans (by omega)⟩
  · exact f7 ▸ h2.locks.results i hi

/-- **When a node votes**, the node here has just settled its vote, and the nodes agree. -/
theorem voting (hc : Clean S rho) (hs : StartAgrees S rho hn)
    (ho : CallsAgree S rho hn) {s : Nat}
    {ℓ : ACLabel (goldilocksNode (params (E := E) S hn))}
    (hℓ : (simTraceAt S rho hn).CallAt (rho.ownKey v) k (.ac ℓ)) {e : _} (he : e ∈ ℓ.emits)
    (hes : e.msg.slot = s + 1) :
    (∃ m : TodayCalls.State (protocol S rho hn c W η),
        (run S rho hn c W η).voting v s = m.settle s) ∧
      Agree c W η { (simTraceAt S rho hn).state (rho.ownKey v) k with ac := e.readPoint }
        (4 * s + 5) ((run S rho hn c W η).voting v s) := by
  have h0 := simTraceAt_time_nonneg S rho hn hc.valid k
  obtain ⟨r1, -, hjn⟩ := emits_read hc hℓ e he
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
    obtain ⟨⟨f1, -, f3⟩, ⟨f4, f4', -⟩, f5, f6, f7, f8, f9⟩ := cast_state hc hℓ e he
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
    have h := ho.tick c W η hc v _ k _ ℓ hℓ ht hq base
    rw [← state_up hup] at h
    obtain ⟨u, hu⟩ := fold_tick hc hℓ ht hq ((run S rho hn c W η).state v (4 * s + 5))
    rw [hu] at h
    rw [voting_late hnp]
    have hact : (run S rho hn c W η).state v (4 * s + 5) =
        (beforeAct S rho hn c W η v (4 * s + 5)).settle s := by
      rw [state_up hup]
      unfold TodayCalls.State.act
      rw [ite_eq_left, ite_eq_left, show (4 * s + 5) / 4 - 1 = s by omega]
      · exact ⟨by omega, fun h => hnp (.inl (by omega))⟩
      · by_contra h
        exact hnp (.inr (by
          by_contra h'
          exact h ⟨by omega, by omega⟩))
    refine ⟨⟨_, hact⟩, ?_⟩
    refine agree_reading h rfl (ac_cut hc hℓ).2.2 f8 f9 f6 ?_ (fun s' => ?_) (by omega)
      fun i hi => ?_
    · rw [hact, r1, ht]
      exact base.seen.votes
    · rw [f4, hslot, hact]
      change s + 1 = s' + 1 ↔ _
      omega
    · rw [hact, f4']
      exact base.locks.results i hi
  · -- a vote comes in
    refine voting_at hc hs ho hℓ he hes le_rfl rfl hℓ ?_ ?_ rfl
      (d := voteCall S rho hn x) (fun T hT _ => ?_) fun T m hT h => ?_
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
    · refine ⟨vote_early _ _, ?_⟩
      have hw := hT.within fun ⟨ℓ', hℓ', hr⟩ => by
        cases Option.some.inj (hℓ.2.symm.trans hℓ'.2)
        exact absurd (hx.symm.trans hr) nofun
      rw [r1, hx]
      exact SameVotes.admit h0 hw (pools hc k fun j hj _ =>
        simTraceAt_time_mono S rho hn hc.valid hj.le) h.seen.votes x
  · -- a block comes in
    obtain ⟨j, B', rfl, hj⟩ := between_of_block hc hℓ hB
    obtain ⟨ℓ', hℓ', hb, ht⟩ := accept_next hc hj
    cases Option.some.inj (hℓ.2.symm.trans hℓ'.2)
    cases hB.symm.trans hb
    have hac := ac_same hc (hacc hj)
    refine voting_at hc hs ho hℓ he hes j.le_succ ht.symm hj nofun ?_ hac.symm
      (d := .block ⟨B.root⟩) (fun T hT hT' => ?_) fun T m hT h => ?_
    · rintro ⟨i, B', rfl, hi⟩
      obtain ⟨ℓ', hℓ', -⟩ := accept_next hc hi
      exact hacc hj _ hℓ'
    · rw [htook T hT', upToCut_in hT, took_accept hj.2, List.append_assoc,
        calls_tick hℓ.2 (by rw [hB]; exact ⟨nofun, nofun⟩)]
      rfl
    · have hr := not_refuses hc hT hj h.known
      refine ⟨block_early hr, ?_⟩
      have e1 : (m.take T (.block ⟨B.root⟩)).votes = m.votes := by
        classical
        unfold TodayCalls.State.take
        dsimp only
        rw [ite_eq_right (show ¬ TodayCalls.Refuses (protocol S rho hn c W η).text m.known _ _
          from hr)]
        obtain ⟨_, _, e⟩ := tryEarly_eq ({ m with
          known := TodayCalls.learn (protocol S rho hn c W η).text m.known ⟨B.root⟩
          came := Function.update m.came ⟨B.root⟩ T } : TodayCalls.State _) T
        rw [e]
      rw [e1, r1, hB]
      exact hac ▸ h.seen.votes

end Step

/-- **The nodes agree whenever the rules read them**, if they start alike and each call keeps them
in agreement. -/
theorem readsAgree (hs : StartAgrees S rho hn) (ho : CallsAgree S rho hn) :
    ReadsAgree S rho hn where
  proposing _ _ _ hc _ _ _ _ hℓ ht hT := proposing hc hs ho hℓ ht hT
  counting _ _ _ hc _ _ _ _ hℓ ht hT := counting hc hs ho hℓ ht hT
  voting _ _ _ hc _ _ _ _ hℓ _ he hes := (voting hc hs ho hℓ he hes).2
  signing _ _ _ hc _ _ _ _ hℓ ht hT := ⟨_, ownFirst _ _ _, signing hc hs ho hℓ ht hT⟩

end Consensus.Layers.Slots.TodayRun

set_option linter.style.whitespace false
set_option linter.style.longLine false

/-- info: 'Consensus.Layers.Slots.TodayRun.readsAgree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.readsAgree
end

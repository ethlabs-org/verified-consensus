module
public import ConsensusLeanLayers.Slots.TodayRunCheck
public import ConsensusLeanLayers.Slots.TodayRunOrder
public import ConsensusLeanLayers.Slots.TodayRunReads
public import ConsensusLeanLayers.Slots.TodayVoting
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Locks
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.TryVote
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Tick
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Engine.Binding
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Engine.Members
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Local
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.NoColl
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Schedule
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Trace
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.RunSchedule
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

public section

/-! # When a node votes, in the engine and here

`Looks` is what both nodes have when they look for a vote in slot `s + 1`: the same votes, blocks
and locks, and what is known of today's state. Then both vote or both wait: `Looks.early` before the
tick one delay into the slot, and `Looks.deadline` at this tick. After it they have the same locks
again, moved for the vote.

What is known of today's state holds along the run:

* `kept`: the locks are of slots that the node has counted, at or below the saved result of their
  slot, and on one chain (`LocksIn`), and saved results are blocks that the node has.
* `committee_size` and `pool_committee`: the committee has the size that the thresholds use, and all
  votes in a pool are of its members.
* `voted_le` and `voted_after_tick`: the last vote is of no later slot than the current one, and a
  message at the time of a tick finds that the node has voted. -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Framed

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} {on : Bool}

/-! ## Today's handlers, for locks and results -/

section Handlers

variable {y : Fin (par E S hn).n} {A : AC.ACState (par E S hn).n} {Φ : TFrame E S hn} {t : Time}

/-- Today's state once it has moved its locks and voted. In slot 0 no lock moves. -/
noncomputable abbrev voted (S : Setup) (hn : 1 ≤ Fintype.card V) (A : AC.ACState (par E S hn).n)
    (Φ : TFrame E S hn) (t : Time) : AC.ACState (par E S hn).n :=
  AC.votePoint (par E S hn) (AC.voteUnlock (par E S hn) A Φ t) A ((par E S hn).slot t)

omit [DecidableEq V] in
theorem voted_saved : (voted S hn A Φ t).saved = A.saved := by
  unfold voted
  rw [AC.votePoint_eq]
  split <;> rfl

/-- Today's state once it has taken its own vote `x`: it then checks whether it can confirm a block
early. -/
noncomputable abbrev ownTaken (S : Setup) (hn : 1 ≤ Fintype.card V) (A : AC.ACState (par E S hn).n)
    (Φ : TFrame E S hn) (t : Time) (x : AC.Vote (par E S hn).n) : AC.ACState (par E S hn).n :=
  AC.optimisticConfirmation (par E S hn) (AC.admitVote (par E S hn) (voted S hn A Φ t) t x) Φ t

omit [DecidableEq V] in
/-- **What `try_vote` does**: it waits, or it moves the locks and votes. If it is of the committee
it also takes its own vote. -/
theorem tryVote_cases :
    let r := AC.tryVote (par E S hn) y A Φ t
    let ready := AC.VoteReady (par E S hn) (AC.voteUnlock (par E S hn) A Φ t) A Φ t
    ¬ ready ∧ r = (A, []) ∨ ready ∧ (r = (voted S hn A Φ t, []) ∨
      ∃ e, e.readPoint = voted S hn A Φ t ∧ (e.msg.slot = (par E S hn).slot t ∧ e.msg.val = y) ∧
        r = (ownTaken S hn A Φ t e.msg, [e])) := by
  intro r ready
  by_cases h : ready
  swap
  · exact .inl ⟨h, AC.tryVote_wait h⟩
  refine .inr ⟨h, ?_⟩
  cases hm : A.mayVote ((par E S hn).slot t) with
  | false => exact .inl (AC.tryVote_silent h hm)
  | true =>
    have h1 := AC.ownVote_msg (sp := par E S hn) y (voted S hn A Φ t) Φ t
    exact .inr ⟨_, AC.ownVote_readPoint .., ⟨congrArg AC.Vote.slot h1, congrArg AC.Vote.val h1⟩,
      AC.tryVote_cast h hm⟩

omit [DecidableEq V] in
/-- What stays as it is when a node checks whether it can confirm a block early. -/
theorem optConf_same : let B := AC.optimisticConfirmation (par E S hn) A Φ t
    B.entries = A.entries ∧ B.blockStamp = A.blockStamp ∧ B.saved = A.saved ∧
      B.votedSlot = A.votedSlot ∧ B.restartTime = A.restartTime := by
  intro B
  have : B = _ := AC.optimisticConfirmation_state A Φ t
  rw [this]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

omit [DecidableEq V] in
/-- Taking a vote changes only the pools. -/
theorem admit_same (x : AC.Vote (par E S hn).n) : let B := AC.admitVote (par E S hn) A t x
    B.locks = A.locks ∧ B.blockStamp = A.blockStamp ∧ B.saved = A.saved ∧
      B.votedSlot = A.votedSlot ∧ B.restartTime = A.restartTime := by
  dsimp only
  rw [AC.admitVote_state]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

omit [DecidableEq V] in
/-- What a look for a vote leaves as it is. -/
theorem tryVote_same : let B := (AC.tryVote (par E S hn) y A Φ t).1
    B.saved = A.saved ∧ B.blockStamp = A.blockStamp ∧ B.restartTime = A.restartTime := by
  dsimp only
  rcases tryVote_cases (y := y) (A := A) (Φ := Φ) (t := t) with
    ⟨-, e⟩ | ⟨-, e | ⟨e, -, -, e'⟩⟩
  · rw [e]
    exact ⟨rfl, rfl, rfl⟩
  · rw [e]
    exact ⟨voted_saved, AC.votePoint_blockStamp .., AC.votePoint_restartTime ..⟩
  · rw [e']
    obtain ⟨-, h1, h2, -, h3⟩ := optConf_same (Φ := Φ) (t := t)
      (A := AC.admitVote (par E S hn) (voted S hn A Φ t) t e.msg)
    obtain ⟨-, g1, g2, -, g3⟩ := admit_same (A := voted S hn A Φ t) (t := t) e.msg
    exact ⟨h2.trans (g2.trans voted_saved), h1.trans (g1.trans (AC.votePoint_blockStamp ..)),
      h3.trans (g3.trans (AC.votePoint_restartTime ..))⟩

omit [DecidableEq V] in
theorem tryVote_voted (h : AC.VoteReady (par E S hn) (AC.voteUnlock (par E S hn) A Φ t) A Φ t) :
    (AC.tryVote (par E S hn) y A Φ t).1.votedSlot = (par E S hn).slot t := by
  rcases tryVote_cases (y := y) (A := A) (Φ := Φ) (t := t) with
    ⟨h', -⟩ | ⟨-, e | ⟨e, -, -, e'⟩⟩
  · exact absurd h h'
  · rw [e]
    exact AC.votePoint_votedSlot ..
  · rw [e']
    exact optConf_same.2.2.2.1.trans ((admit_same _).2.2.2.1.trans (AC.votePoint_votedSlot ..))

omit [DecidableEq V] in
/-- **What a tick does**: it votes one delay after the slot began, it counts the slot before after
another delay, and at all other times it does nothing. -/
theorem onTick_cases : let r := AC.acOnTick (par E S hn) y A Φ t
    let s := (par E S hn).slot t
    r = (A, []) ∧ (¬ AC.joined (par E S hn) A t ∨ t ≠ (par E S hn).ts s + (par E S hn).Δ ∧
        ¬ (t = (par E S hn).ts s + 2 * (par E S hn).Δ ∧ 0 < s)) ∨
      AC.joined (par E S hn) A t ∧ (t = (par E S hn).ts s + (par E S hn).Δ ∧
        r = AC.tryVote (par E S hn) y A Φ t ∨ t = (par E S hn).ts s + 2 * (par E S hn).Δ ∧
          0 < s ∧ r = (AC.updateConfirmation (par E S hn) A Φ t (s - 1), [])) := by
  intro r s
  have hd : (0 : Time) < (par E S hn).Δ := E.ΔAC_pos
  have hr : r = AC.acOnTick (par E S hn) y A Φ t := rfl
  unfold AC.acOnTick at hr
  dsimp only at hr
  by_cases hj : AC.joined (par E S hn) A t
  swap
  · rw [ite_eq_left hj] at hr
    exact .inl ⟨hr, .inl hj⟩
  rw [ite_eq_right (not_not.2 hj)] at hr
  by_cases h1 : t = (par E S hn).ts s + (par E S hn).Δ
  · rw [ite_eq_left (show t = (par E S hn).ts ((par E S hn).slot t) + (par E S hn).Δ from h1),
      ite_eq_right (show ¬ (t = (par E S hn).ts ((par E S hn).slot t) + 2 * (par E S hn).Δ ∧ _) from
        fun h => by have := h1.symm.trans h.1; linarith)] at hr
    exact .inr ⟨hj, .inl ⟨h1, hr⟩⟩
  rw [ite_eq_right (show ¬ t = (par E S hn).ts ((par E S hn).slot t) + (par E S hn).Δ from h1)]
    at hr
  by_cases h2 : t = (par E S hn).ts s + 2 * (par E S hn).Δ ∧ 0 < s
  · rw [ite_eq_left (show t = (par E S hn).ts ((par E S hn).slot t) + 2 * (par E S hn).Δ ∧
      0 < (par E S hn).slot t from h2)] at hr
    exact .inr ⟨hj, .inr ⟨h2.1, h2.2, hr⟩⟩
  · rw [ite_eq_right (show ¬ (t = (par E S hn).ts ((par E S hn).slot t) + 2 * (par E S hn).Δ ∧
      0 < (par E S hn).slot t) from h2)] at hr
    exact .inl ⟨hr, .inr ⟨h1, h2⟩⟩

omit [Fintype V] [DecidableEq V] in
theorem ts_time (S : Setup) [Fintype V] (hn : 1 ≤ Fintype.card V) (s d : Nat) :
    (par E S hn).ts s + d * (par E S hn).Δ = time E (4 * s + d) := by
  change 4 * E.ΔAC * ((s : Nat) : Int) + d * E.ΔAC = _
  unfold time
  push_cast
  ring

omit [Fintype V] [DecidableEq V] in
theorem slot_time (S : Setup) [Fintype V] (hn : 1 ≤ Fintype.card V) (T : Nat) :
    (par E S hn).slot (time E T) = T / 4 := by
  have h1 := time_step (E := E) T
  have h2 := time_step (E := E) (T + 1)
  have hw : Within E (T + 1) (time E T) := ⟨h1.le, by linarith [E.ΔAC_pos]⟩
  exact hw.slot (mul_nonneg (Int.natCast_nonneg _) E.ΔAC_pos.le)

variable [Ordered S rho hn]

/-- What is known of today's locks stays true when a node votes. -/
theorem LocksIn.voted {K : Known (Name S rho hn)} (hs : Sees S rho hn Φ K)
    (h : ∀ s, (par E S hn).slot t = s + 1 → t ≤ time E (4 * s + 5) → LocksIn rho on s A)
    {j : Nat} (hj : LocksIn rho on j A)
    (hr : t ≤ (par E S hn).ts ((par E S hn).slot t) + (par E S hn).Δ) :
    LocksIn rho on j (voted S hn A Φ t) := by
  have h2 : (TodayRun.voted S hn A Φ t).locks = _ := AC.votePoint_locks ..
  have h1 : (TodayRun.voted S hn A Φ t).saved = A.saved := voted_saved
  cases hsl : (par E S hn).slot t with
  | zero =>
    rw [hsl, ite_eq_right (lt_irrefl _)] at h2
    exact ⟨h2.symm ▸ hj.slot, h2.symm ▸ hj.expiry, h1.symm ▸ h2.symm ▸ hj.below,
      h2.symm ▸ hj.chain⟩
  | succ s =>
    rw [ite_eq_left (by omega)] at h2
    have ht := hr
    rw [hsl] at ht
    have e5 := ts_time (E := E) S hn (s + 1) 1
    rw [Nat.cast_one, one_mul] at e5
    have hin := h s hsl (ht.trans (e5.trans (congrArg _ (by ring))).le)
    refine hj.moved hs (fun i B hB => ((movesTo_vote (on := on) hs
      (AC.mergedVoteView (par E S hn) A Φ (s + 1)) s i).back B hB).1)
        (voteMove_compatible hs _ s) h1 fun l' hl' => ?_
    rw [h2, AC.voteUnlock, hsl, show (((s + 1 : Nat) : Int) - 1) = (s : Nat) by push_cast; ring,
      mem_unlock hs.ok hin.slot] at hl'
    obtain ⟨l, hl, B, hB, e, -, e'⟩ := hl'
    exact ⟨l, hl, B, hB, e, e'⟩

theorem LocksIn.congr {j : Nat} {A A' : AC.ACState (par E S hn).n} (h : LocksIn rho on j A)
    (h1 : A'.locks = A.locks) (h2 : A'.saved = A.saved) : LocksIn rho on j A' :=
  ⟨h1 ▸ h.slot, h1 ▸ h.expiry, h2.symm ▸ h1.symm ▸ h.below, h1.symm ▸ h.chain⟩

/-- The same when a node looks for a vote. -/
theorem LocksIn.tryVote {K : Known (Name S rho hn)} (hs : Sees S rho hn Φ K)
    (ho : S.optimistic = on)
    (h : ∀ s, (par E S hn).slot t = s + 1 → t ≤ time E (4 * s + 5) → LocksIn rho on s A)
    {j : Nat} (hj : LocksIn rho on j A) :
    LocksIn rho on j (AC.tryVote (par E S hn) y A Φ t).1 := by
  rcases tryVote_cases (y := y) (A := A) (Φ := Φ) (t := t) with
    ⟨-, e⟩ | ⟨hr, e | ⟨e, -, -, e'⟩⟩
  · rwa [e]
  · rw [e]
    exact hj.voted hs h hr.time_le
  · rw [e']
    exact LocksIn.check ho hs ((hj.voted hs h hr.time_le).congr (admit_same _).1
      (admit_same _).2.2.1) t

end Handlers

/-- What a call of the chain part leaves and what it casts. -/
@[expose] noncomputable def afterCall (y : Fin (par E S hn).n) (A : AC.ACState (par E S hn).n)
    (Φ : TFrame E S hn) (t : Time) : (goldilocksNode (par E S hn)).Call →
      AC.ACState (par E S hn).n × List (goldilocksNode (par E S hn)).Em
  | .restart => ((AC.acRestart (par E S hn) y A Φ t).1, [])
  | .proposal => (A, [])
  | .toFG => (A, [])
  | .message x => AC.acOnMessage (par E S hn) y A Φ t x
  | .block B => AC.acOnBlock (par E S hn) y A Φ t B
  | .tick => AC.acOnTick (par E S hn) y A Φ t

theorem call_result (hc : Faithful S rho on) {y : Fin (Fintype.card V)} {k : Nat}
    {ℓ : ACLabel (goldilocksNode (params (E := E) S hn))}
    (hℓ : (simTraceAt S rho hn).CallAt y k (.ac ℓ)) :
    (((simTraceAt S rho hn).state y (k + 1)).ac, ℓ.emits) =
      afterCall y ((simTraceAt S rho hn).state y k).ac ((simTraceAt S rho hn).state y k).fg.toFrame
        ((simTraceAt S rho hn).time k) ℓ.call := by
  obtain ⟨hf, h2, -⟩ := ac_cut hc hℓ
  rw [← h2, hf]
  generalize ((simTraceAt S rho hn).state y k).ac = A
  generalize ((simTraceAt S rho hn).state y k).fg.toFrame = Φ
  generalize (simTraceAt S rho hn).time k = t
  cases ℓ.call with
  | restart => rfl
  | proposal => exact Prod.ext (AC.acProposal_state ..) rfl
  | toFG => exact Prod.ext (AC.acToFG_state ..) rfl
  | message x => rfl
  | block B => rfl
  | tick => rfl

/-! ## What is known of today's locks and results, along the run -/

section Kept

variable [Ordered S rho hn] {y : Fin (Fintype.card V)} {k : Nat}

omit [Ordered S rho hn] in
/-- Some node here knows the same as an honest node. -/
theorem exists_known (hc : Faithful S rho on) {i : Nat} {t : Time} (h0 : 0 ≤ t)
    (h1 : ∀ k < i, (simTraceAt S rho hn).time k ≤ t) (h2 : y ∈ honestKeysAt S rho t) :
    ∃ K, SameKnown (rho := rho) ((simTraceAt S rho hn).state y i) K := by
  obtain ⟨-, -, -, -, h3, ⟨B, hB, h4⟩, -⟩ :=
    Store.cache_invariants _ _ _ _ (reachable hc h0 h1 h2)
  refine ⟨⟨{a | ∃ A ∈ ((simTraceAt S rho hn).state y i).fg.tree, A.root = a.root},
    ⟨((simTraceAt S rho hn).state y i).fg.F.root⟩, _⟩, fun _ => Iff.rfl, rfl, rfl, ?_,
      ⟨B.root⟩, ⟨B, hB, rfl⟩, ?_⟩
  · rintro a ⟨A, hA, e⟩
    obtain rfl : (⟨A.root⟩ : Name S rho hn) = a := Name.ext e
    rw [chain_eq hc h0 h1 h2 hA]
    exact h3 A hA
  · rw [chain_eq hc h0 h1 h2 hB]
    exact h4

/-- The time of the count of slot `j`. -/
abbrev countTime (E : Env V) (j : Nat) : Time := time E (4 * j + 6)

/-- What is known of the locks and results of a node before cut `k`. -/
structure Kept (S : Setup) (rho : Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (on : Bool) [Ordered S rho hn] (y : Fin (Fintype.card V)) (k : Nat) : Prop where
  locks : ∀ j, (∀ i < k, ∀ ℓ, (simTraceAt S rho hn).CallAt y i (.ac ℓ) → ℓ.call = .tick →
    (simTraceAt S rho hn).time i < countTime E j) →
      LocksIn rho on j ((simTraceAt S rho hn).state y k).ac
  neg : ∀ i < 0, ((simTraceAt S rho hn).state y k).ac.saved i = none
  known : ∀ i R, ((simTraceAt S rho hn).state y k).ac.saved i = some R →
    ∃ B ∈ ((simTraceAt S rho hn).state y k).fg.tree, B.root = R

theorem LocksIn.mono {j j' : Nat} {A : AC.ACState (par E S hn).n} (h : LocksIn rho on j A)
    (hj : j ≤ j') : LocksIn rho on j' A :=
  ⟨fun ho l hl => (h.slot ho l hl).trans_le hj, h.expiry, h.below, h.chain⟩

/-- **It holds along the run.** -/
theorem kept (hc : Faithful S rho on) (y : Fin (Fintype.card V))
    (k : Nat) : Kept S rho hn on y k := by
  induction k with
  | zero =>
    obtain ⟨f, e⟩ := ac_start (S := S) (rho := rho) (hn := hn) (y := y)
    refine ⟨fun j _ => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> rw [e]
    · exact fun _ _ h => h.elim
    · exact fun _ h => h.elim
    · exact fun _ _ h => h.elim
    · exact fun _ h => h.elim
    · exact fun _ _ => rfl
    · exact fun _ _ h => nomatch h
  | succ k ih =>
    have hsub : ((simTraceAt S rho hn).state y k).fg.tree ⊆
        ((simTraceAt S rho hn).state y (k + 1)).fg.tree := by
      by_cases hx : ∃ c, (simTraceAt S rho hn).CallAt y k c
      · obtain ⟨c, hx⟩ := hx
        exact Compose.Growing.tree_mono_at (simTraceAt_goldilocksRun S rho hn ⟨hc.valid, hc.signed⟩)
          (simTraceAt_time_nonneg S rho hn hc.valid k)
          (simTraceAt_call_honest S rho hn hc.valid hx)
          (fun i hi => simTraceAt_time_mono S rho hn hc.valid (Nat.lt_succ_iff.1 hi))
          (Nat.le_succ k)
      · rw [Trace.state_succ_of_not _ fun c hc => hx ⟨c, hc⟩]
    have hold : ∀ j, (∀ i < k + 1, ∀ ℓ, (simTraceAt S rho hn).CallAt y i (.ac ℓ) → ℓ.call = .tick →
        (simTraceAt S rho hn).time i < countTime E j) →
          LocksIn rho on j ((simTraceAt S rho hn).state y k).ac :=
      fun j hj => ih.locks j fun i hi => hj i (hi.trans k.lt_succ_self)
    -- a call that changes no locks and no results
    have same (h1 : ((simTraceAt S rho hn).state y (k + 1)).ac.locks =
        ((simTraceAt S rho hn).state y k).ac.locks)
        (h2 : ((simTraceAt S rho hn).state y (k + 1)).ac.saved =
          ((simTraceAt S rho hn).state y k).ac.saved) : Kept S rho hn on y (k + 1) := by
      refine ⟨fun j hj => (hold j hj).congr h1 h2, h2 ▸ ih.neg, fun i R hR => ?_⟩
      obtain ⟨B, hB, e⟩ := ih.known i R (h2 ▸ hR)
      exact ⟨B, hsub hB, e⟩
    by_cases hx : ∃ ℓ, (simTraceAt S rho hn).CallAt y k (.ac ℓ)
    swap
    · have e := ac_same hc fun ℓ hℓ => hx ⟨ℓ, hℓ⟩
      exact same (congrArg _ e) (congrArg _ e)
    obtain ⟨ℓ, hℓ⟩ := hx
    have h2 := congrArg Prod.fst (call_result hc hℓ)
    dsimp only at h2
    have h0 := simTraceAt_time_nonneg S rho hn hc.valid k
    have hle : ∀ i < k, (simTraceAt S rho hn).time i ≤ (simTraceAt S rho hn).time k :=
      fun i hi => simTraceAt_time_mono S rho hn hc.valid hi.le
    have hy := simTraceAt_call_honest S rho hn hc.valid hℓ
    obtain ⟨K, hK⟩ := exists_known (hn := hn) hc h0 hle hy
    have hs := sees hc h0 hle hy hK
    -- a node that looks for a vote
    have vote (A : AC.ACState (par E S hn).n)
        (e1 : ∀ j, LocksIn rho on j ((simTraceAt S rho hn).state y k).ac → LocksIn rho on j A)
        (e2 : A.saved = ((simTraceAt S rho hn).state y k).ac.saved)
        (e : ((simTraceAt S rho hn).state y (k + 1)).ac = (AC.tryVote (par E S hn) y A
          ((simTraceAt S rho hn).state y k).fg.toFrame ((simTraceAt S rho hn).time k)).1) :
        Kept S rho hn on y (k + 1) := by
      have e3 := (tryVote_same (y := y) (A := A) (t := (simTraceAt S rho hn).time k)
        (Φ := ((simTraceAt S rho hn).state y k).fg.toFrame)).1
      rw [← e, e2] at e3
      refine ⟨fun j hj => ?_, e3 ▸ ih.neg, fun i R hR => ?_⟩
      · rw [e]
        refine LocksIn.tryVote hs hc.optimistic (fun s _ ht => ?_) (e1 j (hold j hj))
        refine e1 s (ih.locks s fun i hi ℓ _ _ => ((hle i hi).trans ht).trans_lt ?_)
        have := time_step (E := E) (4 * s + 5)
        exact (by linarith [E.ΔAC_pos] : time E (4 * s + 5) < time E (4 * s + 5 + 1))
      · obtain ⟨B, hB, e⟩ := ih.known i R (e3 ▸ hR)
        exact ⟨B, hsub hB, e⟩
    cases hcall : ℓ.call <;> rw [hcall] at h2
    case message x =>
      exact vote _ (fun j hj => LocksIn.check hc.optimistic hs
        (hj.congr (admit_same x).1 (admit_same x).2.2.1) _)
          (optConf_same.2.2.1.trans (admit_same x).2.2.1) h2
    case block B =>
      exact vote _ (fun j hj => LocksIn.check hc.optimistic hs
        (LocksIn.congr (A' := AC.blockReceipt (par E S hn) _ _ B) hj rfl rfl) _)
          optConf_same.2.2.1 h2
    case proposal => exact same (congrArg _ h2) (congrArg _ h2)
    case toFG => exact same (congrArg _ h2) (congrArg _ h2)
    case restart =>
      refine ⟨fun j hj => ?_, ?_, ?_⟩ <;> rw [h2]
      · exact (hold j hj).restart _ y
      · exact fun _ _ => rfl
      · exact fun _ _ h => nomatch h
    case tick =>
      have h2 : ((simTraceAt S rho hn).state y (k + 1)).ac = (AC.acOnTick _ _ _ _ _).1 := h2
      rcases onTick_cases (y := y) (A := ((simTraceAt S rho hn).state y k).ac)
        (Φ := ((simTraceAt S rho hn).state y k).fg.toFrame) (t := (simTraceAt S rho hn).time k) with
        ⟨e, -⟩ | ⟨-, ⟨-, e⟩ | ⟨h3, h4, e⟩⟩
      · have e := h2.trans (congrArg Prod.fst e)
        exact same (congrArg _ e) (congrArg _ e)
      · exact vote _ (fun _ h => h) rfl (h2.trans (congrArg Prod.fst e))
      · -- a count
        obtain ⟨j, hj⟩ : ∃ j, (par E S hn).slot ((simTraceAt S rho hn).time k) = j + 1 :=
          Nat.exists_eq_succ_of_ne_zero (by omega)
        have h2 := h2.trans (congrArg Prod.fst e)
        rw [hj, Nat.add_sub_cancel] at h2
        have ht : (simTraceAt S rho hn).time k = countTime E j := by
          have := ts_time (E := E) S hn (j + 1) 2
          rw [h3, hj]
          exact this.trans (congrArg _ (by ring))
        have hbefore : ∀ i < k, ∀ ℓ, (simTraceAt S rho hn).CallAt y i (.ac ℓ) → ℓ.call = .tick →
            (simTraceAt S rho hn).time i < countTime E j := by
          intro i hi ℓ' hℓ' ht'
          refine (ht ▸ hle i hi).lt_of_ne fun he => ?_
          obtain ⟨ℓ₂, h3, h4⟩ := restart_of_tick hc hℓ hcall hi ⟨_, hℓ'⟩ (he.trans ht.symm)
          cases Option.some.inj (hℓ'.2.symm.trans h3.2)
          rw [ht'] at h4
          cases h4
        obtain ⟨h5, h6⟩ := (ih.locks j hbefore).count hs (K := K) ⟨ih.neg, fun i R hR => by
          rw [hK.chains]
          exact ih.known i R hR⟩ ((simTraceAt S rho hn).time k)
        refine ⟨fun j' hj' => ?_, ?_, fun i R hR => ?_⟩ <;> rw [h2] at *
        · refine h5.mono ?_
          have := hj' k k.lt_succ_self ℓ hℓ hcall
          rw [ht] at this
          have := time_lt this
          omega
        · exact h6.neg
        · obtain ⟨B, hB, e⟩ := (hK.chains _).1 (h6.known i R hR)
          exact ⟨B, hsub hB, e⟩

end Kept

/-! ## The committee -/

section Committee

variable (c Y η : Time) {y : Fin (Fintype.card V)} {k : Nat}

/-- Today's committee has the size that its thresholds use. -/
theorem committee_size (hc : Faithful S rho on) (s : Nat) :
    (par E S hn).committeeSize = ((today S rho c Y η).committee s).card := by
  have h := Obligations.Growing.voteK_ncard S rho hn ⟨hc.valid, hc.signed⟩
    ((today S rho c Y η).time s 2 / (4 * E.ΔAC)).toNat
  change S.vote.committeeSize (pubOf E) = (Today.watched S rho ((today S rho c Y η).time s 2)).card
  have hK := ((Obligations.Growing.voteK S rho).bindsSel_iff rho _).1
    (Obligations.Growing.voteK_bindsSel S rho) ((today S rho c Y η).time s 2 / (4 * E.ΔAC)).toNat
  rw [show (Obligations.Growing.voteK S rho).committee _ =
    ((rho.sel (S.vote.voteRole _) : Finset _) : Set (Fin (Fintype.card V))) from
      Set.ext fun x => hK x, Set.ncard_coe_finset] at h
  change _ = S.vote.committeeSize (pubOf E) at h
  unfold Today.watched
  cases hp : S.vote.participationKind with
  | none =>
    unfold VoteBinding.committeeSize
    rw [hp]
    exact Finset.card_univ.symm
  | some k =>
    rw [← h]
    unfold VoteBinding.voteRole
    rw [hp]
    exact (Finset.card_map _).symm

/-- Every vote in a pool of today's node is of a member of the committee. -/
theorem pool_committee (hc : Faithful S rho on) {t : Time} (h0 : 0 ≤ t)
    (hy : y ∈ honestKeysAt S rho t) (hle : ∀ i < k, (simTraceAt S rho hn).time i ≤ t) {s : Nat}
    {v : AC.Vote (Fintype.card V)} (hv : v ∈ ((simTraceAt S rho hn).state y k).ac.pool s) :
    rho.key v.val ∈ (today S rho c Y η).committee s := by
  have hrun := simTraceAt_goldilocksRun S rho hn ⟨hc.valid, hc.signed⟩
  have e := Compose.projAC_state (hrun.upTo h0).toLocalRun hy k
  rw [RunTrace.upTo_projAC, Trace.upTo_state (simTraceAt S rho hn).projAC y hle,
    Trace.upTo_state (simTraceAt S rho hn) y hle] at e
  have h := (Obligations.Growing.voteK_committeeP S rho hn ⟨hc.valid, hc.signed⟩
    (noCollRun_simTraceAt S rho hn hc.valid hc.digests) hrun).1 _ y hy k hle s v
      (by rw [e]; exact hv)
  refine selected_watched S rho c Y η hn ?_
  rw [show rho.ownKey (rho.key v.val) = v.val from rho.key.symm_apply_apply _]
  exact (((Obligations.Growing.voteK S rho).bindsSel_iff rho _).1
    (Obligations.Growing.voteK_bindsSel S rho) s _).1 h

end Committee

/-! ## When a node has voted -/

section Trace

variable {sp : AC.ACParams} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ini : Fin sp.n → (goldilocksNode sp).State}

/-- **A call at the time of a tick comes after it**, but for a restart. -/
theorem tick_first (hrun : Goldilocks.Growing.GoldilocksRun proposer dg H tr ini) {y : Fin sp.n}
    {k : Nat} (hy : y ∈ H (tr.time k)) {ℓ : ACLabel (goldilocksNode sp)}
    (hℓ : tr.CallAt y k (.ac ℓ)) (hp : sp.toParams.IsPublic (tr.time k))
    (h1 : ℓ.call ≠ .restart) (h2 : ℓ.call ≠ .tick) :
    ∃ j < k, ∃ ℓ' : ACLabel (goldilocksNode sp), ℓ'.call = .tick ∧ tr.CallAt y j (.ac ℓ') ∧
      tr.time j = tr.time k := by
  obtain ⟨j, x, due, hg⟩ := hrun.tick_of_awake y _ hy (hrun.time_nonneg k) hp
    (hrun.awake_of_call y k hy ⟨_, hℓ⟩)
  obtain ⟨ℓ', hcall', hℓ', htj⟩ := Compose.tick_first_cut _ _ y hg
  refine ⟨j, ?_, ℓ', hcall', hℓ', htj⟩
  obtain ⟨j', e, hj'k, hge, -, hcut⟩ := call_event hrun hy hℓ
  rcases Nat.lt_trichotomy k j with hlt | rfl | hlt
  · exfalso
    have hph := hrun.phase_order y y j' j _ e _ hy hy hge hg (by omega) (.inl rfl)
    rw [tick_phase] at hph
    by_cases h0 : e.phase ≤ 0
    · obtain rfl := phase_zero h0
      obtain ⟨-, ℓ₂, e₂, h₂⟩ := restart_cuts hcut
      cases e₂
      exact h1 h₂
    · obtain ⟨x', due', rfl⟩ : ∃ x' due', e = .tick x' due' := by
        cases e with
        | tick x' due' => exact ⟨x', due', rfl⟩
        | restart => exact absurd le_rfl h0
        | _ => exact absurd hph (by simp [Goldilocks.Node.Event.phase])
      have := hrun.tick_unique y j' j _ hy ⟨x', due', hge⟩ ⟨x, due, hg⟩
      omega
  · cases Option.some.inj (hℓ.2.symm.trans hℓ'.2)
    exact absurd hcall' h2
  · exact hlt

end Trace

section Voted

variable {y : Fin (Fintype.card V)} {k : Nat}

omit [DecidableEq V] in
/-- A call sets the last slot of a vote to the current one, or not at all, and a restart clears
it. -/
theorem afterCall_voted {y : Fin (par E S hn).n} {A : AC.ACState (par E S hn).n}
    {Φ : TFrame E S hn} {t : Time} (c : (goldilocksNode (par E S hn)).Call) :
    let r := (afterCall y A Φ t c).1
    (c = .restart ∧ r.votedSlot = -1) ∨ r.restartTime = A.restartTime ∧
      (r.votedSlot = A.votedSlot ∨ r.votedSlot = (par E S hn).slot t) := by
  have key (B : AC.ACState (par E S hn).n) (h1 : B.restartTime = A.restartTime)
      (h2 : B.votedSlot = A.votedSlot) : let r := (AC.tryVote (par E S hn) y B Φ t).1
      r.restartTime = A.restartTime ∧
        (r.votedSlot = A.votedSlot ∨ r.votedSlot = (par E S hn).slot t) := by
    dsimp only
    refine ⟨tryVote_same.2.2.trans h1, ?_⟩
    rcases tryVote_cases (y := y) (A := B) (Φ := Φ) (t := t) with ⟨-, e⟩ | ⟨hr, -⟩
    · exact .inl (by rw [e]; exact h2)
    · exact .inr (tryVote_voted hr)
  cases c with
  | restart => exact .inl ⟨rfl, rfl⟩
  | proposal => exact .inr ⟨rfl, .inl rfl⟩
  | toFG => exact .inr ⟨rfl, .inl rfl⟩
  | message x =>
    exact .inr (key _ (optConf_same.2.2.2.2.trans (admit_same x).2.2.2.2)
      (optConf_same.2.2.2.1.trans (admit_same x).2.2.2.1))
  | block B => exact .inr (key _ optConf_same.2.2.2.2 optConf_same.2.2.2.1)
  | tick =>
    right
    change (AC.acOnTick (par E S hn) y A Φ t).1.restartTime = _ ∧ _
    dsimp only [afterCall]
    rcases onTick_cases (y := y) (A := A) (Φ := Φ) (t := t) with
      ⟨e, -⟩ | ⟨-, ⟨-, e⟩ | ⟨-, -, e⟩⟩ <;> rw [e]
    · exact ⟨rfl, .inl rfl⟩
    · exact key A rfl rfl
    · dsimp only
      rw [AC.updateConfirmation_state]
      exact ⟨rfl, .inl rfl⟩

omit [DecidableEq V] in
/-- After the tick one delay into a slot, a node that takes part has voted. -/
theorem onTick_voted {y : Fin (par E S hn).n} {A : AC.ACState (par E S hn).n}
    {Φ : TFrame E S hn} {t : Time}
    (ht : t = (par E S hn).ts ((par E S hn).slot t) + (par E S hn).Δ)
    (hj : AC.joined (par E S hn) (afterCall y A Φ t .tick).1 t) :
    (afterCall y A Φ t .tick).1.votedSlot = (par E S hn).slot t := by
  have hd : (0 : Time) < (par E S hn).Δ := E.ΔAC_pos
  dsimp only [afterCall] at hj ⊢
  rcases onTick_cases (y := y) (A := A) (Φ := Φ) (t := t) with
    ⟨e, h | h⟩ | ⟨h, ⟨-, e⟩ | ⟨h, -⟩⟩
  · rw [e] at hj
    exact absurd hj h
  · exact absurd ht h.1
  · rw [e]
    rcases tryVote_cases (y := y) (t := t) (A := A) (Φ := Φ) with ⟨hr, e⟩ | ⟨hr, -⟩
    · rw [e]
      by_contra hne
      exact hr (AC.voteReady_at_deadline h hne ht)
    · exact tryVote_voted hr
  · have := ht.symm.trans h
    linarith

/-- A node has voted in no later slot than the current one. -/
theorem voted_le (hc : Faithful S rho on) (y : Fin (Fintype.card V)) (k : Nat) :
    ((simTraceAt S rho hn).state y k).ac.votedSlot ≤
      (par E S hn).slot ((simTraceAt S rho hn).time k) := by
  induction k with
  | zero =>
    obtain ⟨f, e⟩ := ac_start (S := S) (rho := rho) (hn := hn) (y := y)
    rw [e]
    change (-1 : Int) ≤ _
    omega
  | succ k ih =>
    have h1 : ((par E S hn).slot ((simTraceAt S rho hn).time k) : Int) ≤
        (par E S hn).slot ((simTraceAt S rho hn).time (k + 1)) :=
      Int.ofNat_le.2 (ProtocolBlocks.slot_mono _ (simTraceAt_time_nonneg S rho hn hc.valid k)
        (simTraceAt_time_mono S rho hn hc.valid k.le_succ))
    refine le_trans ?_ h1
    by_cases hx : ∃ ℓ, (simTraceAt S rho hn).CallAt y k (.ac ℓ)
    swap
    · rw [ac_same hc fun ℓ hℓ => hx ⟨ℓ, hℓ⟩]
      exact ih
    obtain ⟨ℓ, hℓ⟩ := hx
    have h2 : ((simTraceAt S rho hn).state y (k + 1)).ac = _ :=
      congrArg Prod.fst (call_result hc hℓ)
    rw [h2]
    rcases afterCall_voted (y := y) (A := ((simTraceAt S rho hn).state y k).ac)
      (Φ := ((simTraceAt S rho hn).state y k).fg.toFrame) (t := (simTraceAt S rho hn).time k)
      ℓ.call with ⟨-, e⟩ | ⟨-, e | e⟩ <;> rw [e]
    · omega
    · exact ih

/-- **A message at the time of a tick comes after it.** So if the node takes part it has voted, one
delay after the slot began, and no message makes it vote then. -/
theorem voted_after_tick (hc : Faithful S rho on)
    {ℓ : ACLabel (goldilocksNode (params (E := E) S hn))}
    (hℓ : (simTraceAt S rho hn).CallAt y k (.ac ℓ)) (h1 : ℓ.call ≠ .restart) (h2 : ℓ.call ≠ .tick)
    {q : Nat} (ht : (simTraceAt S rho hn).time k = time E (4 * q + 1))
    (hj : AC.joined (par E S hn) ((simTraceAt S rho hn).state y k).ac
      ((simTraceAt S rho hn).time k)) :
    ((simTraceAt S rho hn).state y k).ac.votedSlot = q := by
  have hrun := simTraceAt_goldilocksRun S rho hn ⟨hc.valid, hc.signed⟩
  have h0 := simTraceAt_time_nonneg S rho hn hc.valid k
  have hy := simTraceAt_call_honest S rho hn hc.valid hℓ
  have hsl : (par E S hn).slot ((simTraceAt S rho hn).time k) = q := by
    rw [ht, slot_time S hn]
    omega
  obtain ⟨j, hjk, ℓ', hcall', hℓ', htj⟩ := tick_first hrun hy hℓ (by
    rw [ht]
    exact ⟨(4 * q + 1 : Nat), mul_comm _ _⟩) h1 h2
  have htime : ∀ i, j ≤ i → i ≤ k → (simTraceAt S rho hn).time i = (simTraceAt S rho hn).time k :=
    fun i hi hik => le_antisymm (simTraceAt_time_mono S rho hn hc.valid hik)
      (htj ▸ simTraceAt_time_mono S rho hn hc.valid hi)
  -- it stays so from the tick on
  have key : ∀ i, j + 1 ≤ i → i ≤ k →
      AC.joined (par E S hn) ((simTraceAt S rho hn).state y i).ac ((simTraceAt S rho hn).time k) →
        ((simTraceAt S rho hn).state y i).ac.votedSlot = q := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base =>
      intro _ hj
      have h3 := congrArg Prod.fst (call_result hc hℓ')
      rw [hcall', htime j le_rfl hjk.le] at h3
      dsimp only at h3
      rw [h3] at hj ⊢
      exact (onTick_voted (by
        have := ts_time (E := E) S hn q 1
        rw [Nat.cast_one, one_mul] at this
        rw [hsl, this, ht]) hj).trans (congrArg _ hsl)
    | succ i hi ih =>
      intro hik hj
      have ih := ih (by omega)
      by_cases hx : ∃ ℓ, (simTraceAt S rho hn).CallAt y i (.ac ℓ)
      swap
      · rw [ac_same hc fun ℓ hℓ => hx ⟨ℓ, hℓ⟩] at hj ⊢
        exact ih hj
      obtain ⟨ℓ₂, hℓ₂⟩ := hx
      have h3 := call_result hc hℓ₂
      rw [htime i (by omega) (by omega)] at h3
      have h3 : ((simTraceAt S rho hn).state y (i + 1)).ac = _ := congrArg Prod.fst h3
      rcases afterCall_voted (y := y) (A := ((simTraceAt S rho hn).state y i).ac)
        (Φ := ((simTraceAt S rho hn).state y i).fg.toFrame) (t := (simTraceAt S rho hn).time k)
        ℓ₂.call with ⟨hr, -⟩ | ⟨e, e'⟩
      · -- a restart comes before all else at its time
        have hti := htime i (by omega) (by omega)
        obtain ⟨u, -, hu, -, hu'⟩ := hrun.sleep_of_restart y i (hti ▸ hy) ⟨ℓ₂, hℓ₂, hr⟩
        have h4 := (hu' j (by omega) ⟨_, hℓ'⟩).trans hu
        rw [hti, htj] at h4
        exact absurd h4 (lt_irrefl _)
      · have ih := ih (by
          unfold AC.joined at hj ⊢
          rw [h3, e] at hj
          exact hj)
        rw [h3]
        rcases e' with e' | e' <;> rw [e']
        · exact ih
        · rw [hsl]
  exact key k hjk le_rfl hj

end Voted

/-! ## Looking for a vote -/

section Look

variable [Ordered S rho hn] {c Y η : Time} {n n' : NodeState (goldilocksNode (par E S hn))}
  {m m' : TodayCalls.State (protocol S rho hn c Y η on)} {s T : Nat} {t : Time}

/-- The last slot in which both have voted is the same, but for slot 0, in which a node here casts
no vote. -/
@[expose] def SameVoted (n : NodeState (goldilocksNode (par E S hn)))
    (m : TodayCalls.State (protocol S rho hn c Y η on)) : Prop :=
  ∀ s, m.voted = s + 1 ↔ n.ac.votedSlot = ((s + 1 : Nat) : Int)

theorem SameLocks.congr (h : SameLocks c Y η n T m) (h1 : n'.ac.locks = n.ac.locks)
    (h2 : n'.ac.saved = n.ac.saved) (h3 : m'.known = m.known) (h4 : m'.locks = m.locks) :
    SameLocks c Y η n' T m' := by
  obtain ⟨q1, q2, q3, q4⟩ := h
  constructor <;> simp only [h1, h2, h3, h4] <;> assumption

/-- **What both nodes have when they look for a vote** in slot `s + 1`. -/
structure Looks (s : Nat) (t : Time) (n : NodeState (goldilocksNode (par E S hn)))
    (m : TodayCalls.State (protocol S rho hn c Y η on)) : Prop where
  known : SameKnown n m.known
  times : SameTimes c Y η n m
  locks : SameLocks c Y η n (4 * s + 5) m
  voted : SameVoted n m
  sees : Sees S rho hn n.fg.toFrame m.known
  locksIn : LocksIn rho on s n.ac
  stamps : StampsGrow n.ac n.fg.toFrame
  pool : ∀ σ, ∀ v ∈ n.ac.pool σ, rho.key v.val ∈ (today S rho c Y η).committee σ
  slot : (par E S hn).slot t = s + 1
  holds : AC.joined (par E S hn) n.ac t → Holds S rho hn n (4 * s + 5)

omit [Ordered S rho hn] in
/-- The votes that a voter reads are of the committee. -/
private theorem merged_committee {A : AC.ACState (par E S hn).n} {Φ : TFrame E S hn}
    (hp : ∀ σ, ∀ v ∈ A.pool σ, rho.key v.val ∈ (today S rho c Y η).committee σ)
    (v : AC.Vote (Fintype.card V)) (hs : v.slot = s)
    (hv : v ∈ (AC.mergedVoteView (par E S hn) A Φ (s + 1)).votes ∨
      v ∈ (AC.mergedVoteView (par E S hn) A Φ (s + 1)).support) :
    rho.key v.val ∈ (today S rho c Y η).committee s := by
  have hat : ∀ {σ : Int} {w}, w ∈ A.poolAt σ → σ = s →
      rho.key w.val ∈ (today S rho c Y η).committee s := by
    rintro σ w hw rfl
    unfold AC.ACState.poolAt at hw
    rw [ite_eq_right (by omega), Int.toNat_natCast] at hw
    exact hp s w hw
  have hcnt : AC.ShouldCountDeclaredVote (par E S hn) A v →
      rho.key v.val ∈ (today S rho c Y η).committee s := by
    rintro (h | ⟨w, hw, -, -, -, e, -⟩)
    · exact hat h (by rw [hs])
    · exact e ▸ hat hw (by rw [hs])
  have hb : (((s + 1 : Nat) : Int) - 1) = s := by push_cast; ring
  rcases hv with (hv | ⟨B, -, -, hv⟩) | (hv | ⟨B, -, -, ⟨-, hv⟩, -⟩)
  · exact hat (List.mem_filter.1 hv).1 hb
  · exact hcnt hv
  · exact hat (List.mem_filter.1 (List.mem_filter.1 hv).1).1 hb
  · exact hcnt hv

/-- **Both move the locks to the same blocks, and one may go early exactly if the other may.** -/
theorem Looks.settle (hc : Faithful S rho on) (h : Looks s t n m)
    (hj : AC.joined (par E S hn) n.ac t) :
    let L := AC.voteUnlock (par E S hn) n.ac n.fg.toFrame t
    SameLocks c Y η { n with ac := { n.ac with locks := L } } (4 * s + 5) (m.settle s) ∧
      Settled s { n with ac := { n.ac with locks := L } } (m.settle s) ∧
      ((∃ Q ∈ m.open' s, ∃ H, (m.settle s).IsVoteHead s H ∧ (Q.parent = H ∨ Q.block = H)) ↔
        (AC.voterHead (par E S hn) (AC.votePoint (par E S hn) L n.ac ((par E S hn).slot t))
          n.fg.toFrame t).slot = s + 1) := by
  intro L
  have hb : (((s + 1 : Nat) : Int) - 1) = s := by push_cast; ring
  have hL : L = AC.unlock (par E S hn) n.ac.locks n.fg.toFrame t (s : Nat)
      (AC.mergedVoteView (par E S hn) n.ac n.fg.toFrame (s + 1)) := by
    change AC.unlock _ _ _ _ (((par E S hn).slot t : Int) - 1) _ = _
    rw [h.slot, hb]
  have hh := h.holds hj
  have hsince : m.since ≤ 4 * s := by
    have := ((joined_iff h.times h.slot (T := 4 * s + 5) (by omega)).2 hj).2
    omega
  have hv := view_voting hc hh h.known h.times hsince
  have hr := resolved_merged n.ac n.fg.toFrame (s + 1)
  have hm : ∀ x X, (x, X) ∈ (m.view s).all ∨ (x, X) ∈ (m.view s).resolved →
      x ∈ (today S rho c Y η).committee s := by
    intro x X hx
    have := merged_committee (Φ := n.fg.toFrame) h.pool ⟨rho.ownKey x, s, X.root⟩ rfl
      (hx.imp (hv.all x X).1 (hv.resolved x X).1)
    rwa [show rho.key (rho.ownKey x) = x from rho.key.apply_symm_apply x] at this
  obtain ⟨h1, h2, -⟩ := locks_move h.sees h.locks h.locksIn h.slot hv hr
    (committee_size c Y η hc s) hm (m' := m.settle s) rfl rfl
  rw [← hL] at h1 h2
  refine ⟨h1, h2, ?_⟩
  have h3 := (voter_head hc (m := m.settle s)
    (n := { n with ac := { n.ac with locks := L } }) h.sees h2 h1 (by omega) h.slot hv hr
      (fun B hB => ?_) (fun B hB => ?_) h.stamps).2.2
  · refine h3.trans ?_
    rw [AC.voterHead_eq, AC.votePoint_eq, h.slot, ite_eq_left (Nat.succ_pos s), hb]
    exact Iff.rfl
  · rcases (hh.stamps B hB).2 with h | h
    · omega
    · have := time_lt (etime_lt.1 (h.trans_lt (hh.stamps B hB).1))
      omega
  · have := domain_iff hc hh h.known h.times hsince (a := ⟨B.root⟩)
      ((h.sees.chains _).2 ⟨B, hB, rfl⟩).2
    refine this.trans ⟨fun ⟨X, hX, e⟩ => ?_, fun h => ⟨B, h, rfl⟩⟩
    exact h.sees.ok.coherent.1 hX.1 hB e ▸ hX

open Classical in
/-- **A node here votes early**, if it can now: `State.tryEarly` without the check that comes
first. -/
@[expose] noncomputable def voteEarly {P : TodayCalls.Parts V (Name S rho hn)}
    (m : TodayCalls.State P) (T : Nat) : TodayCalls.State P :=
  if T % 4 = 1 ∧ m.Joined T ∧ m.voted ≠ T / 4 - 1 + 1 ∧
    ∃ Q ∈ m.open' (T / 4 - 1), ∃ H, (m.settle (T / 4 - 1)).IsVoteHead (T / 4 - 1) H ∧
      (Q.parent = H ∨ Q.block = H) then m.settle (T / 4 - 1) else m

theorem tryEarly_check {P : TodayCalls.Parts V (Name S rho hn)} (m : TodayCalls.State P)
    (T : Nat) : m.tryEarly T = voteEarly (m.confirm T) T := rfl

/-- **When a node votes in slot `s + 1`**, the node here has just settled its vote, and the nodes
agree. `A` is what today's node reads for the vote. -/
structure Casts (s : Nat) (n : NodeState (goldilocksNode (par E S hn)))
    (A : AC.ACState (par E S hn).n) (m : TodayCalls.State (protocol S rho hn c Y η on)) :
    Prop where
  settles : ∃ m₀ : TodayCalls.State (protocol S rho hn c Y η on), m = m₀.settle s
  agree : Agree c Y η { n with ac := A } (4 * s + 5) m
  settled : Settled s { n with ac := A } m

/-- **What both have after they looked for a vote** in slot `s + 1`: the same locks and the same
last vote. `A` is what today's node has when it has voted, before it takes its own vote. `r` is what
its call leaves and what it casts. -/
@[expose] def Looked (s : Nat) (t : Time) (y : Fin (par E S hn).n)
    (n : NodeState (goldilocksNode (par E S hn)))
    (r : AC.ACState (par E S hn).n × List (goldilocksNode (par E S hn)).Em)
    (m m' : TodayCalls.State (protocol S rho hn c Y η on)) : Prop :=
  ∃ A, (A.entries = n.ac.entries ∧ A.blockStamp = n.ac.blockStamp ∧
      A.restartTime = n.ac.restartTime ∧ A.latestConfirmed = n.ac.latestConfirmed) ∧
    LocksIn rho on s A ∧
    SameLocks c Y η { n with ac := A } (4 * s + 5) m' ∧ SameVoted { n with ac := A } m' ∧
      (∃ v l, m' = { m with voted := v, locks := l }) ∧ (r = (A, []) ∨
        m'.voted = s + 1 ∧ Casts s n A m' ∧ ∃ e, e.readPoint = A ∧ (e.msg.slot = s + 1 ∧
          e.msg.val = y) ∧ r = (AC.optimisticConfirmation (par E S hn) (AC.admitVote
            (par E S hn) A t e.msg) n.fg.toFrame t, [e]))

/-- Both vote, or both wait. -/
private theorem Looks.done (hc : Faithful S rho on) (h : Looks s t n m) {y : Fin (par E S hn).n}
    {C : Prop} (hC : AC.VoteReady (par E S hn)
      (AC.voteUnlock (par E S hn) n.ac n.fg.toFrame t) n.ac n.fg.toFrame t ↔ C)
    (h1 : C → m' = m.settle s) (h2 : ¬ C → m' = m) :
    Looked s t y n (AC.tryVote (par E S hn) y n.ac n.fg.toFrame t) m m' := by
  rcases tryVote_cases (y := y) (A := n.ac) (Φ := n.fg.toFrame) (t := t) with
    ⟨hr, e⟩ | ⟨hr, e⟩
  · rw [h2 (mt hC.2 hr), e]
    exact ⟨n.ac, ⟨rfl, rfl, rfl, rfl⟩, h.locksIn, h.locks, h.voted, ⟨_, _, rfl⟩, .inl rfl⟩
  have e1 : (TodayRun.voted S hn n.ac n.fg.toFrame t).locks = _ := AC.votePoint_locks ..
  rw [h.slot, ite_eq_left (Nat.succ_pos s)] at e1
  refine ⟨TodayRun.voted S hn n.ac n.fg.toFrame t, ⟨AC.votePoint_entries ..,
    AC.votePoint_blockStamp .., AC.votePoint_restartTime .., AC.votePoint_latestConfirmed ..⟩,
      h.locksIn.voted h.sees (fun s' hs' _ => ?_) hr.time_le, ?_, ?_, ?_, ?_⟩
  · obtain rfl : s' = s := by
      have := h.slot.symm.trans hs'
      omega
    exact h.locksIn
  · rw [h1 (hC.1 hr)]
    exact (h.settle hc hr.joined).1.congr e1 voted_saved rfl rfl
  · rw [h1 (hC.1 hr)]
    intro s'
    change s + 1 = s' + 1 ↔ (TodayRun.voted S hn n.ac n.fg.toFrame t).votedSlot = _
    have e2 : (TodayRun.voted S hn n.ac n.fg.toFrame t).votedSlot = _ :=
      AC.votePoint_votedSlot ..
    rw [e2, h.slot]
    omega
  · rw [h1 (hC.1 hr)]
    exact ⟨_, _, rfl⟩
  · refine e.imp_right fun ⟨e, hA, he, hr'⟩ => ⟨?_, ?_, e, hA, ⟨he.1.trans h.slot, he.2⟩, hr'⟩
    · rw [h1 (hC.1 hr)]
      rfl
    · obtain ⟨q1, q2, -⟩ := h.settle hc hr.joined
      rw [h1 (hC.1 hr)]
      refine ⟨⟨m, rfl⟩, ⟨⟨h.known.chains, h.known.root, h.known.justified, h.known.greatest⟩,
        ⟨?_, ?_, ?_, ?_⟩, q1.congr e1 voted_saved rfl rfl⟩, ?_⟩
      · dsimp only
        rw [show (TodayRun.voted S hn n.ac n.fg.toFrame t).entries = _ from
          AC.votePoint_entries _ _ _]
        exact h.times.votes
      · dsimp only
        rw [show (TodayRun.voted S hn n.ac n.fg.toFrame t).blockStamp = _ from
          AC.votePoint_blockStamp _ _ _]
        exact h.times.came
      · dsimp only
        rw [show (TodayRun.voted S hn n.ac n.fg.toFrame t).restartTime = _ from
          AC.votePoint_restartTime _ _ _]
        exact h.times.since
      · intro s'
        change s + 1 = s' + 1 ↔ (TodayRun.voted S hn n.ac n.fg.toFrame t).votedSlot = _
        rw [show (TodayRun.voted S hn n.ac n.fg.toFrame t).votedSlot = _ from
          AC.votePoint_votedSlot _ _ _, h.slot]
        omega
      · obtain ⟨g1, g2, g3⟩ := q2
        refine ⟨fun l hl => g1 l ?_, g2, fun t' => ?_⟩
        · rw [show ({ n with ac := TodayRun.voted S hn n.ac n.fg.toFrame t } :
            NodeState _).ac.locks = _ from e1] at hl
          exact hl
        · rw [show ({ n with ac := TodayRun.voted S hn n.ac n.fg.toFrame t } :
            NodeState _).ac.locks = _ from e1]
          exact g3 t'

/-- **Before the tick** one delay into the slot, a call makes both vote, or neither. -/
theorem Looks.early (hc : Faithful S rho on) (h : Looks s t n m) (y : Fin (par E S hn).n)
    (hw : Within E (4 * s + 5) t) :
    Looked s t y n (AC.tryVote (par E S hn) y n.ac n.fg.toFrame t) m (voteEarly m (4 * s + 5)) := by
  classical
  have h4 : (4 * s + 5) / 4 - 1 = s := by omega
  have ht : t < (par E S hn).ts ((par E S hn).slot t) + (par E S hn).Δ := by
    have := ts_time (E := E) S hn (s + 1) 1
    rw [Nat.cast_one, one_mul] at this
    rw [h.slot, this]
    exact hw.2
  refine h.done hc (C := (4 * s + 5) % 4 = 1 ∧ m.Joined (4 * s + 5) ∧ m.voted ≠ s + 1 ∧
    ∃ Q ∈ m.open' s, ∃ H, (m.settle s).IsVoteHead s H ∧ (Q.parent = H ∨ Q.block = H)) ?_
      (fun hC => ?_) (fun hC => ?_)
  · have hj := joined_iff h.times h.slot (T := 4 * s + 5) (by omega)
    have hvo : m.voted ≠ s + 1 ↔ n.ac.votedSlot ≠ (par E S hn).slot t := by
      rw [h.slot]
      exact not_congr (h.voted s)
    rw [AC.voteReady_iff, AC.headReady_iff, hvo, hj]
    constructor
    · rintro ⟨q1, q2, -, q4⟩
      refine ⟨by omega, q1, q2, (h.settle hc q1).2.2.2 ?_⟩
      by_contra hne
      exact q4 ⟨ht, .inr (by rw [h.slot] at hne ⊢; exact hne)⟩
    · rintro ⟨-, q1, q2, q3⟩
      refine ⟨q1, q2, ht.le, ?_⟩
      rintro ⟨-, q | q⟩
      · rw [h.slot] at q
        omega
      · refine q ?_
        have := (h.settle hc q1).2.2.1 q3
        exact this.trans h.slot.symm
  · unfold voteEarly
    rw [h4]
    exact ite_eq_left hC
  · unfold voteEarly
    rw [h4]
    exact ite_eq_right hC

/-- **At the tick** one delay into the slot, both vote if they have not yet. -/
theorem Looks.deadline (hc : Faithful S rho on) (h : Looks s t n m) (y : Fin (par E S hn).n)
    (ht : t = time E (4 * s + 5)) :
    Looked s t y n (AC.tryVote (par E S hn) y n.ac n.fg.toFrame t) m (m.act (4 * s + 5)) := by
  classical
  have h4 : (4 * s + 5) / 4 - 1 = s := by omega
  have h5 : (4 * s + 5) / 4 = s + 1 := by omega
  have ht : t = (par E S hn).ts ((par E S hn).slot t) + (par E S hn).Δ := by
    have := ts_time (E := E) S hn (s + 1) 1
    rw [Nat.cast_one, one_mul] at this
    rw [h.slot, this]
    exact ht
  refine h.done hc (C := m.Joined (4 * s + 5) ∧ m.voted ≠ s + 1) ?_
      (fun hC => ?_) (fun hC => ?_)
  · have hvo : m.voted ≠ s + 1 ↔ n.ac.votedSlot ≠ (par E S hn).slot t := by
      rw [h.slot]
      exact not_congr (h.voted s)
    rw [joined_iff h.times h.slot (T := 4 * s + 5) (by omega), hvo]
    exact ⟨fun h => ⟨h.joined, h.not_voted⟩, fun h => AC.voteReady_at_deadline h.1 h.2 ht⟩
  · unfold TodayCalls.State.act
    rw [ite_eq_left hC.1, ite_eq_left ⟨by omega, by rw [h5]; exact hC.2⟩, h4]
  · unfold TodayCalls.State.act
    by_cases hj : m.Joined (4 * s + 5)
    · rw [ite_eq_left hj, ite_eq_right fun h => hC ⟨hj, by rw [← h5]; exact h.2⟩,
        ite_eq_right (by omega)]
    · exact ite_eq_right hj

end Look

end Consensus.Layers.Slots.TodayRun
end

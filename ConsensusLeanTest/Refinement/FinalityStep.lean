module
public import ConsensusLean.Instances.Goldilocks.Spec.FG.State
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Client
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.State
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Transition
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Accountable
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.SplitIfs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! # The finality step of a block, as the concrete spec computes it

An experiment, not used by any other module. `step` is a runnable version, written by hand, of what
EIP-8453 (`beacon-chain.md`) does to the finality fields of `BeaconState` for one block: fill in the
target's root (`process_slot`), count the attestations (`process_attestation`), then finalize,
justify or time out (`process_height_events`), advance the height, and switch the dynasty
(`advance_dynasty`). `step_link` proves that it does what the model's `stateTransition` does.

What the finality fields take from the rest of the state is part of the block here: which
validators are active or slashed, the inactivity multiplier, the weights captured for a later
dynasty (`get_dynasty_weights`), whether the next seed is final, and whether all other checks of the
block pass. Rewards, weights as bounded integers, and the prefork state are left out; slots count
from the fork.

`finalized_conflict_convicts` is a guarantee about the runnable code alone, carried over from the
model: with one unit of weight for everybody, conflicting finality convicts a third.
`rule_too_narrow` shows where the model stops: its quorum rule can't depend on the block that is
being processed, and the spec's quorum does. -/

namespace Consensus.Goldilocks.Test.FinalityStep
open FG

/-! ## The runnable step -/

/-- One flag per validator. -/
abbrev Flags (n : Nat) := Fin n → Bool

/-- `Attestation`, with the aggregation bits as a list of validators. -/
structure Vote (n : Nat) where
  height : Nat
  root : Nat
  timeout : Bool
  /-- The finality pair, or none. -/
  finality : Option (Nat × Nat)
  signers : List (Fin n)
  /-- It earns a reward or records activity. Such an attestation may be stale. -/
  recorded : Bool

/-- `PendingFinality`. -/
structure Pending (n : Nat) where
  height : Nat
  root : Nat
  slot : Nat
  votes : Flags n

/-- The finality fields of `BeaconState`. `targetRoot` is `none` in the state right after the
height advanced, as in the spec. -/
structure State (n : Nat) where
  slot : Nat
  latest : Nat
  targetHeight : Nat
  targetRoot : Option Nat
  targetSlot : Nat
  previousTarget : Nat × Nat
  target : Flags n
  progress : Flags n
  justified : Nat × Nat
  finalized : Nat × Nat
  finalizedSlot : Nat
  pending : Option (Pending n)
  dynasty : Nat
  dynastyStart : Nat
  previousWeights : Fin n → Nat
  weights : Fin n → Nat
  nextWeights : Fin n → Nat

/-- A block, with what its finality step reads of the rest of the state. -/
structure Block (n : Nat) where
  slot : Nat
  root : Nat
  proposer : Fin n
  /-- An encoding of the block's whole content. -/
  body : Nat
  votes : List (Vote n)
  active : Flags n
  slashed : Flags n
  /-- `EJECTION_INACTIVITY_SCORE² - inactivity_score²`. -/
  multiplier : Fin n → Nat
  captured : Fin n → Nat
  sealFinal : Bool
  otherChecks : Bool

/-- `TIMEOUT_DELAY_SLOTS`, `DYNASTY_START_DELAY` and `AC_SNAPSHOT_CYCLE_LENGTH`. -/
structure Preset where
  timeoutDelay : Nat
  startDelay : Nat
  cycle : Nat

variable {n : Nat}

def sum (f : Fin n → Nat) : Nat := ∑ i, f i

/-- `has_dynasty_quorum`. -/
def dynastyQuorum (b : Block n) (w : Fin n → Nat) (f : Flags n) : Bool :=
  let part := sum fun i => if f i && !b.slashed i then w i * b.multiplier i else 0
  decide (0 < part) && decide (2 * sum (fun i => w i * b.multiplier i) ≤ 3 * part)

/-- `has_quorum`. -/
def hasQuorum (s : State n) (b : Block n) (f : Flags n) : Bool :=
  dynastyQuorum b s.previousWeights f && dynastyQuorum b s.weights f

/-- `is_well_formed_attestation_data`. -/
def wellFormed (v : Vote n) : Bool :=
  decide (1 ≤ v.height) && v.finality.all fun p => decide (p.1 < v.height)

def pendingPair (s : State n) : Option (Nat × Nat) := s.pending.map fun p => (p.height, p.root)

/-- The vote's finality pair names the pending justification. -/
def credits (s : State n) (v : Vote n) : Bool :=
  v.finality.isSome && decide (v.finality = pendingPair s)

def onTarget (s : State n) (v : Vote n) : Bool :=
  decide (v.height = s.targetHeight ∧ some v.root = s.targetRoot)

/-- `is_valid_attestation_data`. -/
def live (s : State n) (v : Vote n) : Bool :=
  onTarget s v ||
    (decide (0 < s.previousTarget.1 ∧ (v.height, v.root) = s.previousTarget) && credits s v)

/-- The loop over the attesters in `process_attestation`, for one attester. -/
def countOne (v : Vote n) (s : State n) (i : Fin n) : State n :=
  let s := if credits s v then
    { s with pending := s.pending.map fun p => { p with votes := Function.update p.votes i true } }
    else s
  if onTarget s v then
    { s with progress := Function.update s.progress i true
             target := if v.timeout then s.target else Function.update s.target i true }
  else s

/-- `process_attestation`. -/
def processVote (b : Block n) (s : State n) (v : Vote n) : Option (State n) :=
  if wellFormed v && (live s v || v.recorded) then
    some (if live s v then (v.signers.filter b.active).foldl (countOne v) s else s)
  else none

def processVotes (b : Block n) (s : State n) : List (Vote n) → Option (State n)
  | [] => some s
  | v :: vs => (processVote b s v).bind fun s => processVotes b s vs

/-- `is_dynasty_ready_to_advance`. -/
def ready (P : Preset) (b : Block n) (s : State n) : Bool :=
  decide (s.dynastyStart < s.slot) && decide (s.finalized.1 ≠ 0) &&
    decide (s.dynastyStart ≤ s.finalizedSlot + if 0 < s.dynasty then P.startDelay else 0) &&
    (decide (s.dynasty % P.cycle ≠ P.cycle - 1) || b.sealFinal)

/-- `advance_height`, with `advance_dynasty`. -/
def advanceHeight (P : Preset) (b : Block n) (s : State n) : State n :=
  let s := { s with
    previousTarget := (s.targetHeight, s.targetRoot.getD 0)
    targetHeight := s.targetHeight + 1
    targetRoot := none
    targetSlot := s.slot
    target := fun _ => false
    progress := fun _ => false }
  if ready P b s then
    { s with dynasty := s.dynasty + 1, dynastyStart := s.slot + P.startDelay
             previousWeights := s.weights, weights := s.nextWeights, nextWeights := b.captured }
  else s

/-- The first part of `process_height_events`. -/
def finalizePending (b : Block n) (s : State n) : State n :=
  match s.pending with
  | some p => if hasQuorum s b p.votes then
      { s with finalized := (p.height, p.root), finalizedSlot := p.slot, pending := none } else s
  | none => s

/-- `process_height_events`. -/
def processHeightEvents (P : Preset) (b : Block n) (s : State n) : State n :=
  let s := finalizePending b s
  if hasQuorum s b s.target && (!(decide (0 < s.justified.1) &&
      decide (s.justified.1 + 1 = s.targetHeight)) ||
      decide (s.finalized.1 = s.justified.1)) then
    advanceHeight P b { s with
      justified := (s.targetHeight, s.targetRoot.getD 0)
      pending := some ⟨s.targetHeight, s.targetRoot.getD 0, s.targetSlot, fun _ => false⟩ }
  else if hasQuorum s b s.progress && decide (s.targetSlot + P.timeoutDelay ≤ s.slot) then
    advanceHeight P b s
  else s

/-- `process_slot` and `process_block_header`. -/
def openBlock (b : Block n) (s : State n) : State n :=
  { s with targetRoot := some (s.targetRoot.getD s.latest), slot := b.slot, latest := b.root }

/-- **The finality step of a block**, or `none` if the block is invalid. -/
def step (P : Preset) (s : State n) (b : Block n) : Option (State n) :=
  if decide (s.slot < b.slot) && b.otherChecks then
    (processVotes b (openBlock b s) b.votes).map (processHeightEvents P b)
  else none

/-! ## The map to the model -/

/-- The validators whose flag is set. -/
def voters (f : Flags n) : Finset (Fin n) := Finset.univ.filter fun i => f i = true

/-- The model's attestations for one attestation: one for each active signer, none if it is
stale. -/
def attsOf (b : Block n) (s : State n) (v : Vote n) : List (Att n) :=
  if live s v then (v.signers.filter b.active).map fun i =>
    ⟨i, v.height, v.root, v.timeout, v.finality⟩ else []

/-- The model's block: the counted attestations, and the whole content as its input. -/
def blockOf (s : State n) (b : Block n) : FGBlock n :=
  ⟨b.root, b.slot, b.proposer, b.votes.flatMap (attsOf b (openBlock b s)), b.body⟩

/-- **The spec's state `s` stands for the model's state `σ`.** The roots of the justified and the
finalized checkpoint match once their height is positive; before, the spec keeps the prefork
checkpoint. -/
structure Rep (s : State n) (σ : ChainState n) : Prop where
  slot : σ.s = s.slot
  latest : σ.L = s.latest
  height : σ.h = s.targetHeight
  root : σ.Th = s.targetRoot.getD s.latest
  entry : σ.ThSlot = s.targetSlot
  target : σ.target = voters s.target
  progress : σ.prog = voters s.progress
  hj : σ.hj = s.justified.1
  J : 0 < s.justified.1 → σ.J = s.justified.2
  hF : σ.hF = s.finalized.1
  F : 0 < s.finalized.1 → σ.F = s.finalized.2
  pending : σ.pending = s.pending.toList.map fun p => (p.height, p.root)
  votes : ∀ p ∈ s.pending, σ.fin p.height = voters p.votes
  above : ∀ p ∈ s.pending, s.finalized.1 < p.height ∧ p.height < s.targetHeight
  below : s.finalized.1 < s.targetHeight
  previous : s.previousTarget.1 < s.targetHeight

theorem voters_none : voters (fun _ : Fin n => false) = ∅ := by simp [voters]

theorem voters_update (f : Flags n) (i : Fin n) :
    voters (Function.update f i true) = insert i (voters f) := by
  ext j
  by_cases h : j = i <;> simp [voters, Function.update_apply, h]

/-! ### Counting the attestations -/

/-- What counting leaves unchanged: all that `live`, `credits`, `onTarget` and `hasQuorum` read. -/
def Same (s t : State n) : Prop :=
  pendingPair t = pendingPair s ∧ t.targetHeight = s.targetHeight ∧ t.targetRoot = s.targetRoot ∧
    t.previousTarget = s.previousTarget ∧ t.previousWeights = s.previousWeights ∧
    t.weights = s.weights

theorem Same.rfl' (s : State n) : Same s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Same.trans {s t u : State n} (h : Same s t) (h' : Same t u) : Same s u :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.1.trans h.2.2.2.1,
    h'.2.2.2.2.1.trans h.2.2.2.2.1, h'.2.2.2.2.2.trans h.2.2.2.2.2⟩

theorem Same.reads {s t : State n} (h : Same s t) (v : Vote n) :
    credits t v = credits s v ∧ onTarget t v = onTarget s v ∧ live t v = live s v := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := h
  simp [credits, onTarget, live, h1, h2, h3, h4]

theorem countOne_same (v : Vote n) (s : State n) (i : Fin n) : Same s (countOne v s i) := by
  unfold countOne Same pendingPair
  dsimp only
  split_ifs <;> simp [Function.comp_def]

theorem rep_credit {s : State n} {σ : ChainState n} (r : Rep s σ) {p : Pending n}
    (hp : s.pending = some p) (i : Fin n) :
    Rep { s with pending := s.pending.map fun p =>
        { p with votes := Function.update p.votes i true } }
      { σ with fin := Function.update σ.fin p.height (insert i (σ.fin p.height)) } := by
  have hv := r.votes p (by simp [hp])
  have ha := r.above p (by simp [hp])
  exact { r with
    pending := by simpa [hp] using r.pending
    votes := by simp [hp, voters_update, hv]
    above := by simpa [hp] using ha }

theorem rep_height {s : State n} {σ : ChainState n} (r : Rep s σ) (i : Fin n) (timeout : Bool) :
    Rep { s with progress := Function.update s.progress i true
                 target := if timeout then s.target else Function.update s.target i true }
      { σ with prog := insert i σ.prog
               target := if timeout then σ.target else insert i σ.target } :=
  { r with
    progress := by simp [voters_update, r.progress]
    target := by cases timeout <;> simp [voters_update, r.target] }

theorem countOne_rep {v : Vote n} {s : State n} {σ : ChainState n} (r : Rep s σ)
    (hs : s.targetRoot.isSome) (i : Fin n) :
    Rep (countOne v s i) (σ.processAtt ⟨i, v.height, v.root, v.timeout, v.finality⟩) := by
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp hs
  have hTh : σ.Th = T := by simpa [hT] using r.root
  have ht : onTarget s v = decide (v.height = σ.h ∧ v.root = σ.Th) := by
    simp [onTarget, hT, r.height, hTh]
  -- the finality vote
  have first : Rep (if credits s v then { s with pending := s.pending.map fun p =>
        { p with votes := Function.update p.votes i true } } else s)
      (match v.finality with
        | some p => if p ∈ σ.pending then
            { σ with fin := Function.update σ.fin p.1 (insert i (σ.fin p.1)) } else σ
        | none => σ) := by
    have hP := r.pending
    rcases hp : s.pending with _ | p <;> rcases hf : v.finality with _ | q
    · simpa [credits, hf] using r
    · simpa [credits, pendingPair, hp, hf, hP] using r
    · simpa [credits, hf] using r
    · by_cases hq : q = (p.height, p.root)
      · have hm : q ∈ σ.pending := by simp [hP, hp, hq]
        have hc : credits s v = true := by simp [credits, pendingPair, hp, hf, hq]
        have := rep_credit r hp i
        rw [hp] at this
        simp only [hc, hm, ite_true]
        rw [hq]
        exact this
      · have hm : q ∉ σ.pending := by simp [hP, hp, hq]
        have hc : credits s v = false := by simp [credits, pendingPair, hp, hf, hq]
        simpa [hc, hm] using r
  -- the height vote
  have same : onTarget (if credits s v then { s with pending := s.pending.map fun p =>
        { p with votes := Function.update p.votes i true } } else s) v = onTarget s v := by
    split_ifs <;> rfl
  unfold countOne ChainState.processAtt
  dsimp only
  rw [same, ht]
  by_cases hO : v.height = σ.h ∧ v.root = σ.Th
  · rw [ite_eq_left (by simpa using hO), ite_eq_left hO]
    exact rep_height first i v.timeout
  · rw [ite_eq_right (by simpa using hO), ite_eq_right hO]
    exact first

/-- The model's attestation of the signer `i` of `v`. -/
abbrev attOf (v : Vote n) (i : Fin n) : Att n := ⟨i, v.height, v.root, v.timeout, v.finality⟩

theorem signers_rep {v : Vote n} (l : List (Fin n)) {s : State n} {σ : ChainState n}
    (r : Rep s σ) (hs : s.targetRoot.isSome) :
    Rep (l.foldl (countOne v) s) ((l.map (attOf v)).foldl ChainState.processAtt σ) ∧
      Same s (l.foldl (countOne v) s) := by
  induction l generalizing s σ with
  | nil => exact ⟨r, .rfl' s⟩
  | cons i l ih =>
    have h := countOne_same v s i
    obtain ⟨h1, h2⟩ := ih (countOne_rep r hs i) (by rw [h.2.2.1]; exact hs)
    exact ⟨h1, h.trans h2⟩

theorem att_valid {v : Vote n} {s : State n} {σ : ChainState n} (r : Rep s σ)
    (hs : s.targetRoot.isSome) (hw : wellFormed v = true) (hl : live s v = true) (i : Fin n) :
    (attOf v i).WellFormed ∧ σ.validAtt (attOf v i) := by
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp hs
  have hTh : σ.Th = T := by simpa [hT] using r.root
  simp only [wellFormed, Bool.and_eq_true, decide_eq_true_eq, Option.all_eq_true] at hw
  refine ⟨⟨hw.1, fun p hp => hw.2 p (by simpa using hp)⟩, ?_⟩
  simp only [live, onTarget, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hT,
    Option.some.injEq] at hl
  rcases hl with ⟨h1, h2⟩ | ⟨⟨-, h1⟩, h2⟩
  · exact .inl ⟨h1.trans r.height.symm, h2.trans hTh.symm⟩
  · right
    simp only [credits, Bool.and_eq_true, decide_eq_true_eq] at h2
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp h2.1
    refine ⟨q, by simp [hq], ?_, hw.2 q hq, ?_⟩
    · have h3 : some q = pendingPair s := hq ▸ h2.2
      rw [r.pending]
      rcases hp : s.pending with _ | p
      · simp [pendingPair, hp] at h3
      · simp only [pendingPair, hp, Option.map_some, Option.some.injEq] at h3
        simp [h3]
    · have : v.height = s.previousTarget.1 := congrArg Prod.fst h1
      change v.height < σ.h
      rw [r.height, this]
      exact r.previous

theorem votes_rep (b : Block n) {s₀ : State n} {σ₀ : ChainState n} (r₀ : Rep s₀ σ₀)
    (hs : s₀.targetRoot.isSome) (vs : List (Vote n)) {s t : State n} {σ : ChainState n}
    (r : Rep s σ) (h₀ : Same s₀ s) (h : processVotes b s vs = some t) :
    Rep t ((vs.flatMap (attsOf b s₀)).foldl ChainState.processAtt σ) ∧ Same s₀ t ∧
      ∀ a ∈ vs.flatMap (attsOf b s₀), a.WellFormed ∧ σ₀.validAtt a := by
  induction vs generalizing s σ with
  | nil =>
    obtain rfl : s = t := by simpa [processVotes] using h
    exact ⟨r, h₀, by simp⟩
  | cons v vs ih =>
    simp only [processVotes, processVote, (h₀.reads v).2.2] at h
    have hs' : s.targetRoot.isSome := by rw [h₀.2.2.1]; exact hs
    split_ifs at h with h1 h2
    · obtain ⟨r1, h3⟩ := signers_rep (v := v) (v.signers.filter b.active) r hs'
      obtain ⟨r2, h4, h5⟩ := ih r1 (h₀.trans h3) h
      simp only [List.flatMap_cons, List.foldl_append, attsOf, h2, ite_true]
      refine ⟨r2, h4, fun a ha => ?_⟩
      rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
        exact att_valid r₀ hs (by simp_all) h2 i
      · exact h5 a ha
    · obtain ⟨r2, h4, h5⟩ := ih r h₀ h
      have h6 : attsOf b s₀ v = [] := by simp [attsOf, h2]
      rw [List.flatMap_cons, h6, List.nil_append]
      exact ⟨r2, h4, h5⟩
    · simp at h

/-! ### Height events and the dynasty switch -/

/-- The next height, before a dynasty switch. -/
def raised (s : State n) : State n := { s with
  previousTarget := (s.targetHeight, s.targetRoot.getD 0)
  targetHeight := s.targetHeight + 1
  targetRoot := none
  targetSlot := s.slot
  target := fun _ => false
  progress := fun _ => false }

/-- The dynasty switch changes nothing that the model's state shows. -/
theorem advance_of (P : Preset) (b : Block n) {s : State n} {σ : ChainState n}
    (key : Rep (raised s) σ) : Rep (advanceHeight P b s) σ := by
  unfold advanceHeight
  dsimp only
  split_ifs
  · exact { key with }
  · exact key

theorem advance_rep {s : State n} {σ : ChainState n} (r : Rep s σ) : Rep (raised s) σ.advance :=
  { r with
    height := by simp [raised, ChainState.advance, r.height]
    root := by simp [raised, ChainState.advance, r.latest]
    entry := r.slot
    target := by simp [raised, ChainState.advance, voters_none]
    progress := by simp [raised, ChainState.advance, voters_none]
    above := fun p hp => ⟨(r.above p hp).1, Nat.lt_succ_of_lt (r.above p hp).2⟩
    below := Nat.lt_succ_of_lt r.below
    previous := Nat.lt_succ_self _ }

variable {Q : Finset (Fin n) → Prop} [DecidablePred Q]

theorem finalize_rep {b : Block n} {s : State n} {σ : ChainState n}
    (hq : ∀ f, hasQuorum s b f = decide (Q (voters f))) (r : Rep s σ) :
    Rep (finalizePending b s) (QuorumStep.finalizePrune Q σ) := by
  have hP := r.pending
  unfold finalizePending QuorumStep.finalizePrune QuorumStep.bestFinal
  rcases hp : s.pending with _ | p
  · simp only [hp, Option.toList_none, List.map_nil] at hP
    simp only [hP, List.foldl_nil, List.filter_nil]
    exact { r with pending := by simp [hp] }
  · simp only [hp, Option.toList_some, List.map_cons, List.map_nil] at hP
    have hv := r.votes p (by simp [hp])
    have ha := r.above p (by simp [hp])
    by_cases hQ : Q (voters p.votes)
    · simp only [hP, List.foldl_cons, List.foldl_nil, hv, hQ, ite_true, hq, decide_true]
      exact { r with
        hF := rfl
        F := fun _ => rfl
        pending := by simp
        votes := by simp
        above := by simp
        below := ha.2 }
    · have h1 := ha.1
      rw [← r.hF] at h1
      simp only [hP, List.foldl_cons, List.foldl_nil, hv, hQ, ite_false, hq, decide_false]
      exact { r with
        pending := by simp [hp, h1] }

theorem events_rep (P : Preset) {b : Block n} {s : State n} {σ : ChainState n}
    (hs : s.targetRoot.isSome) (hq : ∀ f, hasQuorum s b f = decide (Q (voters f)))
    (r : Rep s σ) :
    Rep (processHeightEvents P b s) (QuorumStep.heightEvents Q P.timeoutDelay σ) := by
  have r' := finalize_rep hq r
  have hq' : ∀ f, hasQuorum (finalizePending b s) b f = decide (Q (voters f)) := by
    intro f
    rw [← hq f]
    unfold finalizePending
    split
    · split_ifs <;> rfl
    · rfl
  have hs' : (finalizePending b s).targetRoot.isSome := by
    unfold finalizePending
    split
    · split_ifs <;> exact hs
    · exact hs
  unfold processHeightEvents QuorumStep.heightEvents
  generalize finalizePending b s = c at r' hq' hs' ⊢
  generalize QuorumStep.finalizePrune Q σ = τ at r' ⊢
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp hs'
  have hTh : τ.Th = T := by simpa [hT] using r'.root
  have hJ : (hasQuorum c b c.target && (!(decide (0 < c.justified.1) &&
      decide (c.justified.1 + 1 = c.targetHeight)) ||
      decide (c.finalized.1 = c.justified.1))) = decide (QuorumStep.justifies Q τ) := by
    rw [hq', Bool.eq_iff_iff]
    simp [QuorumStep.justifies, ChainState.previousHeightJustified, r'.height, r'.target, r'.hj,
      r'.hF]
  have hO : (hasQuorum c b c.progress && decide (c.targetSlot + P.timeoutDelay ≤ c.slot)) =
      decide (QuorumStep.timesOut Q P.timeoutDelay τ) := by
    rw [hq', Bool.eq_iff_iff]
    simp [QuorumStep.timesOut, r'.slot, r'.entry, r'.progress]
  dsimp only
  simp only [hJ, hO, decide_eq_true_eq]
  split_ifs
  · have h := advance_rep r'
    refine advance_of P b { h with
      hj := r'.height
      J := fun _ => by simp [raised, ChainState.advance, hT, hTh]
      pending := ?_
      votes := ?_
      above := ?_ }
    · rcases hp : c.pending with _ | p <;>
        simp [raised, ChainState.advance, r'.pending, hp, hT, hTh, r'.height, FGParams.KW]
    · simp [raised, ChainState.advance, r'.height, voters_none]
    · simpa [raised] using r'.below
  · exact advance_of P b (advance_rep r')
  · exact r'

theorem events_chain (δ : Nat) (σ : ChainState n) :
    (QuorumStep.heightEvents Q δ σ).chain = σ.chain := by
  have h : (QuorumStep.finalizePrune Q σ).chain = σ.chain := by
    unfold QuorumStep.finalizePrune
    dsimp only
    split <;> rfl
  unfold QuorumStep.heightEvents ChainState.advance
  dsimp only
  split_ifs <;> exact h

/-! ### One block -/

/-- **The link for one block.** If the spec's step accepts the block `b` in the state `s`, then the
model accepts the block `blockOf s b` in every state that `s` stands for, and the results
correspond. The premise `hq` says that the model's quorum rule, at the chain so far, is the spec's
quorum. -/
theorem step_link (P : Preset) (gp : FGParams) (hd : gp.δt = P.timeoutDelay)
    {s s' : State gp.n} {σ : ChainState gp.n} (r : Rep s σ) {b : Block gp.n}
    (hq : ∀ f, hasQuorum s b f = decide (gp.quorum.On σ.chain (voters f)))
    (h : step P s b = some s') :
    ∃ σ', gp.stateTransition σ (blockOf s b) = some σ' ∧ Rep s' σ' ∧
      σ'.chain = σ.chain ++ [blockOf s b] := by
  unfold step at h
  split_ifs at h with h1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 h
  set σ₀ : ChainState gp.n :=
    { σ with s := b.slot, L := b.root, chain := σ.chain ++ [blockOf s b] }
  have r₀ : Rep (openBlock b s) σ₀ := { r with
    slot := rfl
    latest := rfl
    root := r.root }
  obtain ⟨r1, hsame, hv⟩ := votes_rep b r₀ rfl b.votes r₀ (.rfl' _) ht
  have hs : t.targetRoot.isSome := by rw [hsame.2.2.1]; rfl
  have hq' : ∀ f, hasQuorum t b f = decide (gp.quorum.On σ.chain (voters f)) := by
    intro f
    rw [← hq f]
    unfold hasQuorum
    rw [hsame.2.2.2.2.1, hsame.2.2.2.2.2]
    rfl
  have r2 := events_rep P hs hq' r1
  -- the model sets the latest block after counting, which changes nothing
  have comm : ∀ (l : List (Att gp.n)) (τ : ChainState gp.n) (L : Nat) (c : List (FGBlock gp.n)),
      l.foldl ChainState.processAtt { τ with L := L, chain := c } =
        { l.foldl ChainState.processAtt τ with L := L, chain := c } := by
    intro l
    induction l with
    | nil => exact fun _ _ _ => rfl
    | cons a l ih =>
      intro τ L c
      rw [List.foldl_cons, List.foldl_cons, ← ih]
      congr 1
      unfold ChainState.processAtt
      dsimp only
      rcases a.fin with _ | p
      · dsimp only; split_ifs <;> rfl
      · by_cases hp : p ∈ τ.pending <;> simp only [hp, ite_true, ite_false] <;> split_ifs <;> rfl
  refine ⟨_, ?_, r2, ?_⟩
  · unfold FGParams.stateTransition
    rw [ite_eq_left ⟨by rw [r.slot]; exact h1.1, hv⟩, hd]
    rw [← comm]
    rfl
  · rw [events_chain]
    obtain ⟨_, _, _, he⟩ := ChainState.foldl_processAtt_eq σ₀
      (b.votes.flatMap (attsOf b (openBlock b s)))
    rw [he]

/-! ## A chain of blocks, and a guarantee about the runnable code

Nothing below that a reader of `finalized_conflict_convicts` needs mentions the model. -/

/-- The state at the fork, with the root `g` of the fork's block and slots counted from it. -/
def forkState (g : Nat) (prefork : Nat) (w : Fin n → Nat) : State n where
  slot := 0
  latest := g
  targetHeight := 1
  targetRoot := some g
  targetSlot := 0
  previousTarget := (0, 0)
  target := fun _ => false
  progress := fun _ => false
  justified := (0, prefork)
  finalized := (0, prefork)
  finalizedSlot := 0
  pending := none
  dynasty := 0
  dynastyStart := 0
  previousWeights := w
  weights := w
  nextWeights := w

/-- The state after the blocks `bs`, oldest first, or `none` if one is invalid. -/
def run (P : Preset) (s : State n) : List (Block n) → Option (State n)
  | [] => some s
  | b :: bs => (step P s b).bind fun s => run P s bs

/-- `is_slashable_attestation_data`. -/
def slashableVotes (v w : Vote n) : Prop :=
  (v.timeout = false ∧ w.timeout = false ∧ v.height = w.height ∧ v.root ≠ w.root) ∨
  (∃ p ∈ w.finality, v.height = p.1 ∧ v.root ≠ p.2) ∨
  (∃ p ∈ v.finality, w.height = p.1 ∧ w.root ≠ p.2)

/-- A block in which nobody is slashed or loses weight for inactivity, and that captures one unit of
weight for everybody. -/
def Block.Plain (b : Block n) : Prop :=
  (∀ i, b.slashed i = false) ∧ (∀ i, b.multiplier i = 1) ∧ ∀ i, b.captured i = 1

/-- The model's blocks along a run. -/
def blocksOf (P : Preset) (s : State n) : List (Block n) → List (FGBlock n)
  | [] => []
  | b :: bs => blockOf s b :: ((step P s b).elim [] fun s => blocksOf P s bs)

theorem unit_quorum (hn : 1 ≤ n) {s : State n} {b : Block n} (hb : b.Plain)
    (h1 : ∀ i, s.previousWeights i = 1) (h2 : ∀ i, s.weights i = 1) (f : Flags n) (c) :
    hasQuorum s b f = decide ((QuorumRule.stock n hn).On c (voters f)) := by
  have key : ∀ w : Fin n → Nat, (∀ i, w i = 1) →
      dynastyQuorum b w f = decide ((2 * n + 2) / 3 ≤ (voters f).card) := by
    intro w hw
    have e1 : (∑ i, if (f i && !b.slashed i) = true then w i * b.multiplier i else 0) =
        (voters f).card := by
      simp only [hb.1, Bool.not_false, Bool.and_true, hw, hb.2.1, mul_one]
      exact (Finset.card_filter _ _).symm
    have e2 : (∑ i, w i * b.multiplier i) = n := by simp [hw, hb.2.1]
    unfold dynastyQuorum sum
    dsimp only
    rw [e1, e2, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  unfold hasQuorum
  rw [key _ h1, key _ h2, Bool.and_self]
  simp [QuorumRule.On, QuorumRule.stock]

/-- Everybody weighs one unit in every table. -/
def Units (s : State n) : Prop :=
  (∀ i, s.previousWeights i = 1) ∧ (∀ i, s.weights i = 1) ∧ ∀ i, s.nextWeights i = 1

theorem count_units (v : Vote n) (l : List (Fin n)) {s : State n} (h : Units s) :
    Units (l.foldl (countOne v) s) := by
  induction l generalizing s with
  | nil => exact h
  | cons i l ih =>
    refine ih ?_
    unfold countOne
    dsimp only
    split_ifs <;> exact h

theorem votes_units (b : Block n) (vs : List (Vote n)) {s t : State n} (h : Units s)
    (ht : processVotes b s vs = some t) : Units t := by
  induction vs generalizing s with
  | nil => obtain rfl : s = t := by simpa [processVotes] using ht
           exact h
  | cons v vs ih =>
    simp only [processVotes, processVote] at ht
    split_ifs at ht
    · exact ih (count_units v _ h) ht
    · exact ih h ht
    · simp at ht

theorem advance_units (P : Preset) {b : Block n} (hb : ∀ i, b.captured i = 1) {s : State n}
    (h : Units s) : Units (advanceHeight P b s) := by
  unfold advanceHeight
  dsimp only
  split_ifs
  · exact ⟨h.2.1, h.2.2, hb⟩
  · exact h

theorem step_units {P : Preset} {s s' : State n} {b : Block n} (hb : ∀ i, b.captured i = 1)
    (h : step P s b = some s') (hu : Units s) : Units s' := by
  unfold step at h
  split_ifs at h
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 h
  have h1 : Units t := votes_units b _ (s := openBlock b s) hu ht
  have h2 : Units (finalizePending b t) := by
    unfold finalizePending
    split
    · split_ifs <;> exact h1
    · exact h1
  unfold processHeightEvents
  dsimp only
  split_ifs
  · exact advance_units P hb h2
  · exact advance_units P hb h2
  · exact h2

/-- **The link for a chain**, with one unit of weight for everybody. -/
theorem run_link (P : Preset) (gp : FGParams) (hd : gp.δt = P.timeoutDelay)
    (hQ : gp.quorum = .stock gp.n gp.hn) (bs : List (Block gp.n)) (hb : ∀ b ∈ bs, b.Plain)
    {s s' : State gp.n} {σ : ChainState gp.n} (r : Rep s σ) (hu : Units s)
    (h : run P s bs = some s') :
    ∃ σ', (blocksOf P s bs).foldl (fun o B => o.bind fun σ => gp.stateTransition σ B) (some σ) =
      some σ' ∧ Rep s' σ' := by
  induction bs generalizing s σ with
  | nil =>
    obtain rfl : s = s' := by simpa [run] using h
    exact ⟨σ, rfl, r⟩
  | cons b bs ih =>
    obtain ⟨t, ht, h'⟩ := Option.bind_eq_some_iff.1 h
    have hp := hb b (by simp)
    obtain ⟨τ, h1, h2, -⟩ := step_link P gp hd r
      (fun f => by rw [hQ]; exact unit_quorum gp.hn hp hu.1 hu.2.1 f _) ht
    obtain ⟨σ', h3, h4⟩ := ih (fun b hb' => hb b (by simp [hb'])) h2 (step_units hp.2.2 ht hu) h'
    refine ⟨σ', ?_, h4⟩
    simp only [blocksOf, ht, List.foldl_cons, Option.bind_some, h1, Option.elim_some]
    exact h3

theorem fork_rep (gp : FGParams) (prefork : Nat) :
    Rep (forkState gp.genesis prefork fun _ => 1) (ChainState.init gp) := by
  constructor <;> simp [forkState, ChainState.init, voters_none]

theorem atts_of_blocks (P : Preset) (bs : List (Block n)) (s : State n) {a : Att n}
    (h : a ∈ (blocksOf P s bs).flatMap FGBlock.atts) :
    ∃ v ∈ bs.flatMap Block.votes, a.val ∈ v.signers ∧ a = attOf v a.val := by
  induction bs generalizing s with
  | nil => simp [blocksOf] at h
  | cons b bs ih =>
    simp only [blocksOf, List.flatMap_cons, List.mem_append] at h ⊢
    rcases h with h | h
    · obtain ⟨v, hv, h⟩ := List.mem_flatMap.1 h
      unfold attsOf at h
      split_ifs at h
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
        exact ⟨v, .inl hv, (List.mem_filter.1 hi).1, rfl⟩
      · simp at h
    · rcases hs : step P s b with _ | t
      · simp [hs] at h
      · rw [hs] at h
        obtain ⟨v, hv, h⟩ := ih t h
        exact ⟨v, .inr hv, h⟩

theorem roots_of_blocks (P : Preset) (bs : List (Block n)) (s : State n) {x : Nat}
    (h : x ∈ (blocksOf P s bs).map FGBlock.root) : x ∈ bs.map Block.root := by
  induction bs generalizing s with
  | nil => simp [blocksOf] at h
  | cons b bs ih =>
    simp only [blocksOf, List.map_cons, List.mem_cons] at h ⊢
    rcases h with h | h
    · exact .inl h
    · rcases hs : step P s b with _ | t
      · simp [hs] at h
      · rw [hs] at h
        exact .inr (ih t h)

/-- **Conflicting finality in the runnable code convicts a third of the validators.** Two chains of
blocks start at the same fork state, each validator has one unit of weight throughout, and the code
accepts both. If each finalizes a block that the other does not contain, then a third of the
validators signed slashable pairs of attestations contained in the two chains. -/
theorem finalized_conflict_convicts (P : Preset) (hn : 1 ≤ n) (g prefork : Nat)
    {bs bs' : List (Block n)} (hb : ∀ b ∈ bs, b.Plain) (hb' : ∀ b ∈ bs', b.Plain)
    {s s' : State n} (h : run P (forkState g prefork fun _ => 1) bs = some s)
    (h' : run P (forkState g prefork fun _ => 1) bs' = some s')
    (hF : 0 < s.finalized.1) (hF' : 0 < s'.finalized.1)
    (hc : s.finalized.2 ∉ g :: bs'.map Block.root) (hc' : s'.finalized.2 ∉ g :: bs.map Block.root) :
    ∃ S : Finset (Fin n), n ≤ 3 * S.card ∧ ∀ i ∈ S,
      ∃ v ∈ (bs ++ bs').flatMap Block.votes, ∃ w ∈ (bs ++ bs').flatMap Block.votes,
        i ∈ v.signers ∧ i ∈ w.signers ∧ slashableVotes v w := by
  let gp : FGParams := { n := n, hn := hn, δt := P.timeoutDelay, genesis := g }
  have : gp.StockRule := ⟨rfl⟩
  obtain ⟨σ, h1, r⟩ := run_link P gp rfl rfl bs hb (fork_rep gp prefork)
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩ h
  obtain ⟨σ', h1', r'⟩ := run_link P gp rfl rfl bs' hb' (fork_rep gp prefork)
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩ h'
  have hroot : ∀ (bs : List (Block n)) s x, x ∉ g :: bs.map Block.root →
      x ∉ gp.roots (blocksOf P s bs) := fun bs s x hx hm => hx <| by
    rcases List.mem_cons.1 hm with hm | hm
    · exact hm ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (roots_of_blocks P bs s hm)
  obtain ⟨S, hS, hv⟩ := accountable_safety gp _ _ σ σ' h1 h1'
    (r.F hF ▸ hroot _ _ _ hc) (r'.F hF' ▸ hroot _ _ _ hc')
  refine ⟨S, by have : gp.q = (2 * n + 2) / 3 := rfl
                change 2 * gp.q - n ≤ _ at hS
                omega, fun i hi => ?_⟩
  have vote : ∀ a ∈ gp.chainAtts (blocksOf P (forkState g prefork fun _ => 1) bs) ++
      gp.chainAtts (blocksOf P (forkState g prefork fun _ => 1) bs'),
      ∃ v ∈ (bs ++ bs').flatMap Block.votes, a.val ∈ v.signers ∧ a = attOf v a.val := by
    intro a ha
    rw [List.flatMap_append]
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨v, hv, h⟩ := atts_of_blocks P bs _ ha
      exact ⟨v, List.mem_append_left _ hv, h⟩
    · obtain ⟨v, hv, h⟩ := atts_of_blocks P bs' _ ha
      exact ⟨v, List.mem_append_right _ hv, h⟩
  obtain ⟨a, ha, a', ha', rfl, hval, hsl⟩ := hv i hi
  obtain ⟨v, hv, hi1, e⟩ := vote a ha
  obtain ⟨w, hw, hi2, e'⟩ := vote a' ha'
  refine ⟨v, hv, w, hw, hi1, hval ▸ hi2, ?_⟩
  rw [e, e'] at hsl
  rcases hsl with ⟨p, hp, h2⟩ | ⟨p, hp, h2⟩ | ⟨h2, h3, h4, h5⟩
  · exact .inr (.inr ⟨p, by simpa using hp, h2⟩)
  · exact .inr (.inl ⟨p, by simpa using hp, h2⟩)
  · exact .inl ⟨h3, h4, h2, h5⟩

/-! ## Where the setting is too narrow -/

/-- **The model's quorum rule can't read what the spec's quorum reads.** The model decides the
quorum from the chain before the block. The spec leaves out validators slashed by this very block,
and discounts by scores that depend on the block's slot. Here one state and one set of flags pass
for one block and fail for another, so no `QuorumRule` satisfies the premise of `step_link` for
both. -/
theorem rule_too_narrow : ∃ (s : State 3) (b b' : Block 3) (f : Flags 3),
    ∀ (Q : QuorumRule 3) (c : List (FGBlock 3)),
      ¬ (hasQuorum s b f = decide (Q.On c (voters f)) ∧
        hasQuorum s b' f = decide (Q.On c (voters f))) := by
  let b (x : Bool) : Block 3 := ⟨1, 1, 0, 0, [], fun _ => true, fun i => x && decide (i = 0),
    fun _ => 1, fun _ => 1, true, true⟩
  refine ⟨forkState 0 0 fun _ => 1, b false, b true, ![true, true, false], fun Q c h => ?_⟩
  have := h.1.trans h.2.symm
  revert this
  decide

/-- The code runs: with four validators, two blocks that each carry the votes of three of them
justify heights 1 and 2 and finalize height 1, whose target is the fork's block. -/
theorem two_blocks_finalize : ((run (n := 4) ⟨8, 8, 64⟩ (forkState 0 0 fun _ => 1)
    [⟨1, 10, 0, 0, [⟨1, 0, false, none, [0, 1, 2], true⟩], fun _ => true, fun _ => false,
        fun _ => 1, fun _ => 1, true, true⟩,
      ⟨2, 20, 0, 0, [⟨2, 10, false, some (1, 0), [0, 1, 2], true⟩], fun _ => true, fun _ => false,
        fun _ => 1, fun _ => 1, true, true⟩]).map fun s => (s.finalized, s.justified)) =
    some ((1, 0), (2, 10)) := by decide

end Consensus.Goldilocks.Test.FinalityStep
end

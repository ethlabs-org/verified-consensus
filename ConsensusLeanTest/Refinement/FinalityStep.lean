module
public import ConsensusLean.Instances.Goldilocks.Spec.FG.State
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Client
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.State
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Transition
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Certificates
import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Countable.Basic
import Mathlib.Tactic.DeriveCountable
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

`conflicting_finality` is a guarantee about the runnable code alone, carried over from the model
with the spec's own quorum (`specRule`): any weights, slashing in the block itself, inactivity. -/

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
  deriving Countable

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
  votes : List (Vote n)
  active : Flags n
  slashed : Flags n
  /-- `EJECTION_INACTIVITY_SCORE² - inactivity_score²`. -/
  multiplier : Fin n → Nat
  captured : Fin n → Nat
  sealFinal : Bool
  otherChecks : Bool
  deriving Countable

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

/-- `is_well_formed_attestation_data`. The root `0` stands for the empty root. -/
def wellFormed (v : Vote n) : Bool :=
  decide (1 ≤ v.height ∧ v.root ≠ 0) && v.finality.all fun p => decide (p.1 < v.height ∧ p.2 ≠ 0)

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
  if wellFormed v && (live s v || (v.recorded && decide (v.height < s.targetHeight))) then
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

/-- Some encoding of blocks as numbers. -/
noncomputable def code : Block n → Nat := (exists_injective_nat (Block n)).choose

theorem code_injective : Function.Injective (code (n := n)) :=
  (exists_injective_nat (Block n)).choose_spec

/-- The model's block: the counted attestations, and the whole content as its input. -/
noncomputable def blockOf (s : State n) (b : Block n) : FGBlock n :=
  ⟨b.root, b.slot, b.proposer, b.votes.flatMap (attsOf b (openBlock b s)), code b⟩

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
  refine ⟨⟨hw.1.1, fun p hp => (hw.2 p (by simpa using hp)).1⟩, ?_⟩
  simp only [live, onTarget, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hT,
    Option.some.injEq] at hl
  rcases hl with ⟨h1, h2⟩ | ⟨⟨-, h1⟩, h2⟩
  · exact .inl ⟨h1.trans r.height.symm, h2.trans hTh.symm⟩
  · right
    simp only [credits, Bool.and_eq_true, decide_eq_true_eq] at h2
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp h2.1
    refine ⟨q, by simp [hq], ?_, (hw.2 q hq).1, ?_⟩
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
    (hq : ∀ f, hasQuorum s b f = decide (gp.quorum.On (σ.chain ++ [blockOf s b]) (voters f)))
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
  have hq' : ∀ f, hasQuorum t b f =
      decide (gp.quorum.On (σ.chain ++ [blockOf s b]) (voters f)) := by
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

/-- The model's blocks along a run. -/
noncomputable def blocksOf (P : Preset) (s : State n) : List (Block n) → List (FGBlock n)
  | [] => []
  | b :: bs => blockOf s b :: ((step P s b).elim [] fun s => blocksOf P s bs)

/-- The flags of a set of validators. -/
def flags (A : Finset (Fin n)) : Flags n := fun i => decide (i ∈ A)

theorem flags_voters (f : Flags n) : flags (voters f) = f := by
  funext i; simp [flags, voters]

/-- Two quorums in one table of weights, under one discount, share a third of its weight. Slashed
validators are left out of each count, by the block that counts. -/
theorem share_third {b b' : Block n} {w : Fin n → Nat} {A A' : Finset (Fin n)}
    (hm : b'.multiplier = b.multiplier) (h : dynastyQuorum b w (flags A) = true)
    (h' : dynastyQuorum b' w (flags A') = true) :
    0 < sum (fun i => w i * b.multiplier i) ∧
      sum (fun i => w i * b.multiplier i) ≤ 3 * ∑ i ∈ A ∩ A', w i * b.multiplier i := by
  have le : ∀ (c : Block n) (B : Finset (Fin n)), c.multiplier = b.multiplier →
      sum (fun i => if flags B i && !c.slashed i then w i * c.multiplier i else 0) ≤
        ∑ i ∈ B, w i * b.multiplier i := by
    intro c B hc
    unfold sum
    rw [← Finset.sum_filter, hc]
    exact Finset.sum_le_sum_of_subset fun i hi => by simp_all [flags]
  simp only [dynastyQuorum, Bool.and_eq_true, decide_eq_true_eq, hm] at h h'
  have h1 := le b A rfl
  have h2 := le b' A' hm
  rw [hm] at h2
  simp only [Bool.and_eq_true] at h1 h2
  have h3 := Finset.sum_union_inter (s₁ := A) (s₂ := A') (f := fun i => w i * b.multiplier i)
  have h4 : ∑ i ∈ A ∪ A', w i * b.multiplier i ≤ sum fun i => w i * b.multiplier i :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h5 : ∑ i ∈ A, w i * b.multiplier i ≤ sum fun i => w i * b.multiplier i :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  omega

theorem dynastyQuorum_mono {b : Block n} {w : Fin n → Nat} {A A' : Finset (Fin n)} (hs : A ⊆ A')
    (h : dynastyQuorum b w (flags A) = true) : dynastyQuorum b w (flags A') = true := by
  have : sum (fun i => if flags A i && !b.slashed i then w i * b.multiplier i else 0) ≤
      sum fun i => if flags A' i && !b.slashed i then w i * b.multiplier i else 0 := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h1 : i ∈ A
    · simp [flags, h1, hs h1]
    · simp [flags, h1]
  simp only [dynastyQuorum, Bool.and_eq_true, decide_eq_true_eq] at h this ⊢
  omega

open Classical in
/-- **The spec's quorum as a rule of the model.** It reads the blocks of the chain back, runs the
code on all but the last, and asks `has_quorum` for the last. So real weights, slashing in the block
itself and inactivity discounts are all in it, and nothing in the model names them. -/
noncomputable def specRule (P : Preset) (s₀ : State n) : QuorumRule n where
  pass c A := decide (∃ bs b s, c.map FGBlock.input = (bs ++ [b]).map code ∧
    run P s₀ bs = some s ∧ hasQuorum s b (flags A) = true)
  mono h hS := by
    obtain ⟨bs, b, s, h1, h2, h3⟩ := of_decide_eq_true hS
    refine decide_eq_true ⟨bs, b, s, h1, h2, ?_⟩
    rw [hasQuorum, Bool.and_eq_true] at h3 ⊢
    exact ⟨dynastyQuorum_mono h h3.1, dynastyQuorum_mono h h3.2⟩
  meet hS hT := by
    obtain ⟨bs, b, s, h1, h2, h3⟩ := of_decide_eq_true hS
    obtain ⟨bs', b', s', h1', h2', h3'⟩ := of_decide_eq_true hT
    obtain ⟨rfl, e⟩ := List.append_inj' (code_injective.list_map (h1.symm.trans h1')) rfl
    obtain rfl : b = b' := by simpa using e
    obtain rfl : s = s' := Option.some.inj (h2.symm.trans h2')
    rw [hasQuorum, Bool.and_eq_true] at h3 h3'
    have := share_third rfl h3.2 h3'.2
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    rw [h0, Finset.sum_empty] at this
    omega

theorem specRule_iff {P : Preset} {s₀ : State n} {c : List (FGBlock n)} {A : Finset (Fin n)} :
    (specRule P s₀).On c A ↔ ∃ bs b s, c.map FGBlock.input = (bs ++ [b]).map code ∧
      run P s₀ bs = some s ∧ hasQuorum s b (flags A) = true := by
  simp [QuorumRule.On, specRule]

theorem specRule_on {P : Preset} {s₀ s : State n} {bs : List (Block n)} {b : Block n}
    {c : List (FGBlock n)} (hc : c.map FGBlock.input = (bs ++ [b]).map code)
    (hs : run P s₀ bs = some s) (f : Flags n) :
    hasQuorum s b f = decide ((specRule P s₀).On c (voters f)) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  constructor
  · exact fun h => specRule_iff.2 ⟨bs, b, s, hc, hs, by rwa [flags_voters]⟩
  · intro h
    obtain ⟨bs', b', s', h1, h2, h3⟩ := specRule_iff.1 h
    obtain ⟨rfl, e⟩ := List.append_inj' (code_injective.list_map (h1.symm.trans hc)) rfl
    obtain rfl : b' = b := by simpa using e
    obtain rfl : s' = s := Option.some.inj (h2.symm.trans hs)
    rwa [flags_voters] at h3

theorem run_append (P : Preset) (s : State n) (bs cs : List (Block n)) :
    run P s (bs ++ cs) = (run P s bs).bind fun s => run P s cs := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    simp only [run, List.cons_append, Option.bind_assoc]
    exact Option.bind_congr fun t _ => ih t

/-- **The link for a chain**, with the spec's own quorum: any weights, slashing and inactivity. -/
theorem run_link (P : Preset) (gp : FGParams) (hd : gp.δt = P.timeoutDelay) {s₀ : State gp.n}
    (hQ : gp.quorum = specRule P s₀) (bs : List (Block gp.n)) (pre : List (Block gp.n))
    {s s' : State gp.n} {σ : ChainState gp.n} (r : Rep s σ) (h₀ : run P s₀ pre = some s)
    (hc : σ.chain.map FGBlock.input = pre.map code) (h : run P s bs = some s') :
    ∃ σ', (blocksOf P s bs).foldl (fun o B => o.bind fun σ => gp.stateTransition σ B) (some σ) =
      some σ' ∧ Rep s' σ' := by
  induction bs generalizing s σ pre with
  | nil =>
    obtain rfl : s = s' := by simpa [run] using h
    exact ⟨σ, rfl, r⟩
  | cons b bs ih =>
    obtain ⟨t, ht, h'⟩ := Option.bind_eq_some_iff.1 h
    have hc' : (σ.chain ++ [blockOf s b]).map FGBlock.input = (pre ++ [b]).map code := by
      simp [hc, blockOf]
    obtain ⟨τ, h1, h2, h5⟩ := step_link P gp hd r
      (fun f => by rw [hQ]; exact specRule_on hc' h₀ f) ht
    obtain ⟨σ', h3, h4⟩ := ih (pre ++ [b]) h2 (by simp [run_append, h₀, run, ht])
      (by rw [h5]; exact hc') h'
    refine ⟨σ', ?_, h4⟩
    simp only [blocksOf, ht, List.foldl_cons, Option.bind_some, h1, Option.elim_some]
    exact h3

theorem fork_rep (gp : FGParams) (prefork : Nat) (w : Fin gp.n → Nat) :
    Rep (forkState gp.genesis prefork w) (ChainState.init gp) := by
  constructor <;> simp [forkState, ChainState.init, voters_none]

theorem inputs_of_blocks (P : Preset) (bs : List (Block n)) {s s' : State n}
    (h : run P s bs = some s') : (blocksOf P s bs).map FGBlock.input = bs.map code := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨t, ht, h'⟩ := Option.bind_eq_some_iff.1 h
    simp [blocksOf, ht, ih h', blockOf]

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

/-- A finality count and the certificate with which the other chain left that height, for any quorum
rule: whoever signed both is slashable. -/
theorem certificates_clash (gp : FGParams) {c₁ c₂ : List (FGBlock gp.n)} {σ₁ σ₂ : ChainState gp.n}
    (h₁ : gp.chainState c₁ = some σ₁) (h₂ : gp.chainState c₂ = some σ₂) (hF : 1 ≤ σ₁.hF)
    (hlt : σ₁.hF < σ₂.h) (hnot : σ₁.F ∉ gp.roots c₂) :
    ∃ d₁ S₁ d₂ S₂, d₁ <+: c₁ ∧ gp.quorum.On d₁ S₁ ∧ d₂ <+: c₂ ∧ gp.quorum.On d₂ S₂ ∧
      ∀ v ∈ S₁ ∩ S₂, ∃ a ∈ gp.chainAtts c₁, ∃ b ∈ gp.chainAtts c₂, a.val = v ∧ slashable a b := by
  obtain ⟨d₁, D₁, S₁, hd₁, hS₁, -⟩ := (gp.certified h₁).final hF
  obtain ⟨d₂, D₂, x, S₂, hd₂, hS₂, hx, -⟩ := (gp.certified h₂).leaves _ hF hlt
  refine ⟨_, S₁, _, S₂, hd₁, let ⟨_, _, _, _, h, _⟩ := hS₁; h, hd₂,
    hS₂.elim (fun ⟨_, _, _, _, h, _⟩ => h) fun ⟨_, _, _, _, h, _⟩ => h, fun v hv => ?_⟩
  obtain ⟨a, ha, b, hb, h⟩ := hS₁.slashable_of_leavesBy hS₂ (fun e => hnot (e ▸ hx)) v hv
  exact ⟨a, (hd₁.sublist.flatMap _).subset ha, b, (hd₂.sublist.flatMap _).subset hb, h⟩

/-- The code counted `A` as a quorum for a block of `bs`, in the state `t` before that block. -/
def CountedOn (P : Preset) (s₀ : State n) (bs : List (Block n)) (t : State n) (b : Block n)
    (A : Finset (Fin n)) : Prop :=
  ∃ pre, pre ++ [b] <+: bs ∧ run P s₀ pre = some t ∧ hasQuorum t b (flags A) = true

/-- `i` signed two slashable attestations contained in the blocks `bs`. -/
def Convicted (bs : List (Block n)) (i : Fin n) : Prop :=
  ∃ v ∈ bs.flatMap Block.votes, ∃ w ∈ bs.flatMap Block.votes,
    i ∈ v.signers ∧ i ∈ w.signers ∧ slashableVotes v w

/-- **Conflicting finality in the runnable code, for any weights.** The code accepts two chains from
one fork state, and each finalizes a block that the other does not contain. Then it counted a quorum
`A` for a block of the one and a quorum `A'` for a block of the other, and whoever is in both signed
slashable attestations that the chains contain. Weights, slashing and inactivity scores are
arbitrary, and may differ between the chains. How much stake `A` and `A'` share is a question about
the weights alone: `share_third` answers it if both use one table and one discount. -/
theorem conflicting_finality (P : Preset) (hn : 1 ≤ n) (g prefork : Nat) (w : Fin n → Nat)
    {bs bs' : List (Block n)} {s s' : State n} (h : run P (forkState g prefork w) bs = some s)
    (h' : run P (forkState g prefork w) bs' = some s')
    (hF : 0 < s.finalized.1) (hF' : 0 < s'.finalized.1)
    (hc : s.finalized.2 ∉ g :: bs'.map Block.root) (hc' : s'.finalized.2 ∉ g :: bs.map Block.root) :
    ∃ t b A t' b' A', CountedOn P (forkState g prefork w) bs t b A ∧
      CountedOn P (forkState g prefork w) bs' t' b' A' ∧
      ∀ i ∈ A ∩ A', Convicted (bs ++ bs') i := by
  set s₀ : State n := forkState g prefork w
  let gp : FGParams := { n := n, hn := hn, δt := P.timeoutDelay, genesis := g
                         quorum := specRule P s₀ }
  obtain ⟨σ, h1, r⟩ := run_link P gp rfl rfl bs [] (fork_rep gp prefork w) rfl rfl h
  obtain ⟨σ', h1', r'⟩ := run_link P gp rfl rfl bs' [] (fork_rep gp prefork w) rfl rfl h'
  have hroot : ∀ (bs : List (Block n)) s x, x ∉ g :: bs.map Block.root →
      x ∉ gp.roots (blocksOf P s bs) := fun bs s x hx hm => hx <| by
    rcases List.mem_cons.1 hm with hm | hm
    · exact hm ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (roots_of_blocks P bs s hm)
  -- a quorum that the model counted is one that the code counted
  have counted : ∀ {bs : List (Block n)} {s d S}, run P s₀ bs = some s →
      d <+: blocksOf P s₀ bs → gp.quorum.On d S → ∃ t b, CountedOn P s₀ bs t b S := by
    intro bs s d S h hd hS
    obtain ⟨pre, b, t, e, h2, h3⟩ := specRule_iff.1 hS
    refine ⟨t, b, pre, ?_, h2, h3⟩
    have := hd.map FGBlock.input
    rw [e, inputs_of_blocks P bs h] at this
    exact (List.prefix_map_iff_of_injective code_injective).1 this
  -- a slashable pair of the model is one of the code
  have vote : ∀ (bs : List (Block n)), ∀ a ∈ gp.chainAtts (blocksOf P s₀ bs),
      ∃ v ∈ bs.flatMap Block.votes, a.val ∈ v.signers ∧ a = attOf v a.val :=
    fun bs a ha => atts_of_blocks P bs _ ha
  have pair : ∀ {bs₁ bs₂ : List (Block n)} {i : Fin n},
      (∃ a ∈ gp.chainAtts (blocksOf P s₀ bs₁), ∃ b ∈ gp.chainAtts (blocksOf P s₀ bs₂),
        a.val = i ∧ slashable a b) → ∃ v ∈ bs₁.flatMap Block.votes,
          ∃ w ∈ bs₂.flatMap Block.votes, i ∈ v.signers ∧ i ∈ w.signers ∧ slashableVotes v w := by
    rintro bs₁ bs₂ i ⟨a, ha, a', ha', rfl, hval, hsl⟩
    obtain ⟨v, hv, hi1, e⟩ := vote _ a ha
    obtain ⟨w, hw, hi2, e'⟩ := vote _ a' ha'
    refine ⟨v, hv, w, hw, hi1, hval ▸ hi2, ?_⟩
    rw [e, e'] at hsl
    rcases hsl with ⟨p, hp, h2⟩ | ⟨p, hp, h2⟩ | ⟨h2, h3, h4, h5⟩
    · exact .inr (.inr ⟨p, by simpa using hp, h2⟩)
    · exact .inr (.inl ⟨p, by simpa using hp, h2⟩)
    · exact .inl ⟨h3, h4, h2, h5⟩
  have hb := r.below
  have hb' := r'.below
  rcases le_total s.finalized.1 s'.finalized.1 with hle | hle
  · obtain ⟨d₁, S₁, d₂, S₂, hd₁, hq₁, hd₂, hq₂, hv⟩ := certificates_clash gp h1 h1'
      (by rw [r.hF]; exact hF) (by rw [r.hF, r'.height]; omega) (r.F hF ▸ hroot _ _ _ hc)
    obtain ⟨t, b, H⟩ := counted h hd₁ hq₁
    obtain ⟨t', b', H'⟩ := counted h' hd₂ hq₂
    refine ⟨t, b, S₁, t', b', S₂, H, H', fun i hi => ?_⟩
    obtain ⟨v, hv, w, hw, h⟩ := pair (hv i hi)
    exact ⟨v, by simp_all, w, by simp_all, h⟩
  · obtain ⟨d₁, S₁, d₂, S₂, hd₁, hq₁, hd₂, hq₂, hv⟩ := certificates_clash gp h1' h1
      (by rw [r'.hF]; exact hF') (by rw [r'.hF, r.height]; omega) (r'.F hF' ▸ hroot _ _ _ hc')
    obtain ⟨t, b, H⟩ := counted h' hd₁ hq₁
    obtain ⟨t', b', H'⟩ := counted h hd₂ hq₂
    refine ⟨t', b', S₂, t, b, S₁, H', H, fun i hi => ?_⟩
    obtain ⟨v, hv, w, hw, h⟩ := pair (hv i (Finset.inter_comm S₂ S₁ ▸ hi))
    exact ⟨v, by simp_all, w, by simp_all, h⟩

/-- The code runs: with four validators, two blocks that each carry the votes of three of them
justify heights 1 and 2 and finalize height 1, whose target is the fork's block. -/
theorem two_blocks_finalize : ((run (n := 4) ⟨8, 8, 64⟩ (forkState 5 0 fun _ => 1)
    [⟨1, 10, 0, [⟨1, 5, false, none, [0, 1, 2], true⟩], fun _ => true, fun _ => false,
        fun _ => 1, fun _ => 1, true, true⟩,
      ⟨2, 20, 0, [⟨2, 10, false, some (1, 5), [0, 1, 2], true⟩], fun _ => true, fun _ => false,
        fun _ => 1, fun _ => 1, true, true⟩]).map fun s => (s.finalized, s.justified)) =
    some ((1, 5), (2, 10)) := by decide

end Consensus.Goldilocks.Test.FinalityStep
end

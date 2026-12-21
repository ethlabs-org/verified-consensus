module
public import ConsensusLean.Instances.Goldilocks.DynastyRule.Spec
import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section

/-! # The dynasty rule for proofs

The dynasty rule with its tables written out: each remembers its number, the block that captured it
and every transaction up to that block. `dynasty_quorum` proves that it is the rule of the
mechanism `dynasty`. -/

namespace Consensus.Goldilocks.DynastyRule
open FG TableRule

variable {n : Nat}

/-- A table: its number, the root of the block that captured it, and the requests that it applies,
in chain order. -/
structure Capture where
  index : Nat
  block : Nat
  requests : List Tx

/-- The weights of a table. -/
abbrev Capture.weights (n : Nat) (C : Capture) : Weight (Fin n) := Valset.weightsOf n C.requests

/-- The two tables of a chain, the capture that the next rotation installs, and the slot of the
last rotation block. -/
structure Tables where
  previous : Capture
  current : Capture
  next : Capture
  start : Nat

/-- The tables of genesis, whose root is `g`. -/
abbrev Tables.genesis (g : Nat) : Tables := ⟨⟨0, g, []⟩, ⟨0, g, []⟩, ⟨1, g, []⟩, 0⟩

/-- The two tables that test the next block. -/
abbrev Tables.installed (T : Tables) : List Capture := [T.previous, T.current]

/-- Two thirds of the weight in both tables. A table without weight passes nobody. -/
def Tables.Passes (T : Tables) (A : Finset (Fin n)) : Prop :=
  ∀ C ∈ T.installed, 0 < total (C.weights n) ∧ 2 * total (C.weights n) ≤ 3 * mass (C.weights n) A

theorem Tables.passes_iff {T : Tables} {A : Finset (Fin n)} : T.Passes A ↔ ∀ C ∈ T.installed,
    0 < total (C.weights n) ∧ 2 * total (C.weights n) ≤ 3 * mass (C.weights n) A := Iff.rfl

instance (T : Tables) (A : Finset (Fin n)) : Decidable (T.Passes A) :=
  decidable_of_iff' _ Tables.passes_iff

/-- The tables after a block took the chain state from `σ` to `σ'`. -/
def Tables.rotate (T : Tables) (σ σ' : ChainState n) : Tables :=
  if σ.h < σ'.h ∧ 0 < σ'.hF ∧ T.start ≤ slotOf σ'.chain σ'.F then
    ⟨T.current, T.next, ⟨T.next.index + 1, σ'.L, txs σ'.chain⟩, σ'.s⟩
  else T

theorem Tables.rotate_eq (T : Tables) (σ σ' : ChainState n) : T.rotate σ σ' =
    if σ.h < σ'.h ∧ 0 < σ'.hF ∧ T.start ≤ slotOf σ'.chain σ'.F then
      ⟨T.current, T.next, ⟨T.next.index + 1, σ'.L, txs σ'.chain⟩, σ'.s⟩
    else T := by rfl

theorem Tables.passes_mono {T : Tables} {A B : Finset (Fin n)} (h : A ⊆ B) (hA : T.Passes A) :
    T.Passes B := fun H hH => ⟨(hA H hH).1, (hA H hH).2.trans (Nat.mul_le_mul_left 3
  (Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => Nat.zero_le _))⟩

theorem Tables.passes_meet {T : Tables} {A B : Finset (Fin n)} (hA : T.Passes A)
    (hB : T.Passes B) : (A ∩ B).Nonempty := by
  by_contra h
  have h0 := hA T.current (by simp [installed])
  have h1 := hB T.current (by simp [installed])
  have hi : mass (T.current.weights n) (A ∩ B) = 0 := by
    rw [Finset.not_nonempty_iff_eq_empty.mp h]; rfl
  have hu : mass (T.current.weights n) (A ∪ B) + mass (T.current.weights n) (A ∩ B) =
      mass (T.current.weights n) A + mass (T.current.weights n) B := Finset.sum_union_inter
  have hle : mass (T.current.weights n) (A ∪ B) ≤ total (T.current.weights n) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
  omega

/-- The rule of fixed tables. -/
def Tables.rule (T : Tables) : QuorumRule n where
  pass _ A := decide (T.Passes A)
  mono h hS := by simpa using Tables.passes_mono h (by simpa using hS)
  meet hA hB := by
    simp only [decide_eq_true_eq] at hA hB
    exact Tables.passes_meet hA hB

theorem Tables.rule_pass (T : Tables) (c : List (FGBlock n)) (A : Finset (Fin n)) :
    T.rule.pass c A = decide (T.Passes A) := by rfl

theorem Tables.rule_on (T : Tables) (c : List (FGBlock n)) (A : Finset (Fin n)) :
    T.rule.On c A ↔ T.Passes A :=
  (iff_of_eq (congrArg (· = true) (T.rule_pass c A))).trans decide_eq_true_iff

/-- The chain state and the tables of a chain, block by block: each block is counted with the
tables of its parent. `none`: a block is refused. -/
def run (gp : FGParams) (c : List (FGBlock gp.n)) : Option (ChainState gp.n × Tables) :=
  c.foldl (fun o B => o.bind fun s =>
    (({ gp with quorum := s.2.rule } : FGParams).stateTransition s.1 B).map
      fun σ' => (σ', s.2.rotate s.1 σ')) (some (ChainState.init gp, .genesis gp.genesis))

theorem run_nil (gp : FGParams) :
    run gp [] = some (ChainState.init gp, .genesis gp.genesis) := by rfl

theorem run_append (gp : FGParams) (c : List (FGBlock gp.n)) (B : FGBlock gp.n) :
    run gp (c ++ [B]) = (run gp c).bind fun s =>
      (({ gp with quorum := s.2.rule } : FGParams).stateTransition s.1 B).map
        fun σ' => (σ', s.2.rotate s.1 σ') := by
  unfold run; rw [List.foldl_append]; rfl

/-- **The dynasty's quorum rule.** -/
def quorum (gp : FGParams) : QuorumRule gp.n where
  pass c A := match run gp c with
    | some s => decide (s.2.Passes A)
    | none => false
  mono {c S T} h hS := by
    cases hr : run gp c with
    | none => simp [hr] at hS
    | some s =>
      simp only [hr, decide_eq_true_eq] at hS ⊢
      exact Tables.passes_mono h hS
  meet {c S T} hS hT := by
    cases hr : run gp c with
    | none => simp [hr] at hS
    | some s =>
      simp only [hr, decide_eq_true_eq] at hS hT
      exact Tables.passes_meet hS hT

theorem quorum_pass (gp : FGParams) (c : List (FGBlock gp.n)) (A : Finset (Fin gp.n)) :
    (quorum gp).pass c A = match run gp c with
      | some s => decide (s.2.Passes A)
      | none => false := by rfl

/-- After a refused chain nobody is a quorum. -/
theorem quorum_none {gp : FGParams} {c : List (FGBlock gp.n)} (h : run gp c = none)
    (A : Finset (Fin gp.n)) : ¬ (quorum gp).On c A := by
  intro hA
  have h1 := quorum_pass gp c A
  rw [h] at h1
  exact absurd (h1.symm.trans hA) nofun

end Consensus.Goldilocks.DynastyRule
end

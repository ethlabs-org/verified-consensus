module
public import ConsensusLeanTest.Layers.BlankSlate.Voting.Unit
public import ConsensusLeanTest.Layers.BlankSlate.Voting.Slow
public import ConsensusLeanTest.Layers.BlankSlate.Voting.OneProposer
public import Mathlib.Order.Cover
public import Mathlib.Logic.Relation

@[expose] public section

/-! # D2. Today's count, and the walk

G1 with the head of today's protocol. For the result a validator that voted twice counts for no
block, as in G1. For the head it counts for every block. Two conflicting blocks can then both have
a majority, so the head is not "the highest block with a majority": it is found by a walk from the
highest lock, or from genesis, to the child with the greatest score for as long as that child has a
majority, with ties broken by a fixed order.

This is not a protocol of the voting family, whose rules fix the head. It is a member of the
carrying family directly. Of `Voting` it uses the run, the rules about what nodes see (`Run.Net`),
and the parts `unit`, `slow` and `one`. -/

namespace Consensus.Slate.D2

open Consensus.Slate.Voting Consensus.Slate.Carry

variable {V B : Type} [PartialOrder B]

/-- For the head, the validators that count for `C`: those with a vote for an extension of `C`, and
those with two different votes. -/
def headSupport (votes : Votes V B) (C : B) : Set V :=
  {v | (∃ X, (v, X) ∈ votes ∧ C ≤ X) ∨ ∃ X Y, (v, X) ∈ votes ∧ (v, Y) ∈ votes ∧ X ≠ Y}

/-- The score of a block for the head. -/
noncomputable def score (votes : Votes V B) (C : B) : Nat := (headSupport votes C).ncard

/-- More than half of the validators heard from count for `C`. -/
def HeadMajority (votes : Votes V B) (C : B) : Prop := (heard votes).ncard < 2 * score votes C

/-- **One step of the walk**: from `X` to its child `D` that has a majority and the greatest score
among the children of `X`, the first in the fixed order among equals. -/
def Step (first : B → B → Prop) (votes : Votes V B) (X D : B) : Prop :=
  X ⋖ D ∧ HeadMajority votes D ∧ ∀ D', X ⋖ D' → D' ≠ D →
    score votes D' < score votes D ∨ (score votes D' = score votes D ∧ first D D')

/-- **The walk** from `X` ends at `H`: steps lead from `X` to `H`, and none leads on. -/
def Walk (first : B → B → Prop) (votes : Votes V B) (X H : B) : Prop :=
  Relation.ReflTransGen (Step first votes) X H ∧ ∀ D, ¬ Step first votes H D

variable [OrderBot B]

/-- **The head** of node `v` for slot `s + 1`: where the walk ends that starts at its highest lock,
or at genesis if it holds none. -/
def Head (first : B → B → Prop) (r : Run V B) (v : V) (s : Nat) (votes : Votes V B) (H : B) :
    Prop :=
  ∃ X, ((r.locked v (s + 1) X ∧ ∀ Y, r.locked v (s + 1) Y → Y ≤ X) ∨
    ((∀ Y, ¬ r.locked v (s + 1) Y) ∧ X = ⊥)) ∧ Walk first votes X H

/-- **The rules**: those of G1, with this head. -/
structure Follows (first : B → B → Prop) (k : Nat) (r : Run V B) : Prop extends Run.Net r where
  results : ∀ s, ∀ v ∈ r.awake s, ∀ C,
    (unit : Counting V B).Majority s (r.seen v s 2) (r.seen v s 6) C ↔
      ∃ R, r.result v s = some R ∧ C ≤ R
  asleep : ∀ s, ∀ v ∉ r.awake s, r.result v s = none
  locks : ∀ v s X, r.locked v s X ↔
    ∃ j, j + 2 ≤ s ∧ s ≤ j + k ∧ (slow k : LockKind V B).writes r v j X
  votes : ∀ s, ∀ v ∈ r.voters (s + 1), ∃ H, Head first r v s (one.view r v s) H ∧
    one.casts r s v H
  proposes : ∀ s q P, (q, P) ∈ r.leaders (s + 1) → q ∈ r.awake s ∧
    P.votes = r.seen q s 4 ∧ Head first r q s P.votes P.parent
  proposers : (one : Proposing V B).allowed r

/-- What the arguments of the carrying family read. -/
def sys (k : Nat) (r : Run V B) : Sys V B := r.sys unit [slow k] one

variable (V B)

/-- **Safety**, with recovery after a bad start. -/
def Safe (first : B → B → Prop) (k : Nat) : Prop :=
  ∀ r : Run V B, Follows first k r → (sys k r).Safe (k + k)

/-- **Progress.** -/
def Live (first : B → B → Prop) (k : Nat) : Prop :=
  ∀ r : Run V B, Follows first k r → (sys k r).Live (k + k)

/-- **The output survives an outage.** -/
def Survives (first : B → B → Prop) (k : Nat) : Prop :=
  ∀ r : Run V B, Follows first k r → (sys k r).Survives k k

end Consensus.Slate.D2

end

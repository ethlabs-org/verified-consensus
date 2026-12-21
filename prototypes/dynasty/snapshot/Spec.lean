module
public import ConsensusLean.Instances.Goldilocks.Spec.FG.State
public import ConsensusLean.Dynamic.Spec.Membership
public import ConsensusLean.Spec.Blocks.Payload
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! # Goldilocks dynasties: a quorum rule

A dynasty changes one thing in Goldilocks: which signer sets are finality quorums. A block is
tested with two tables, the *previous* and the *current* one, and needs two thirds of the weight
in each. A table is a *capture*: every validator-set request on the chain up to one block.

To know the tables for a block, read the chain of its parent (roots, slots, attestations and
inputs); the transaction ledger alone does not determine them. A block *rotates* the tables when
it advances the height and the chain has finalized a block whose slot is no earlier than the last
rotation block's (genesis does not count as finalized). It then captures every request on the chain up to and including itself. After
`k` rotations the current table is the capture of rotation `k - 1` and the previous one that of
rotation `k - 2`; where there is no such rotation it is genesis, which applies no request. -/

namespace Consensus.Valset

/-- The weights after applying the requests `H` in order to genesis. Transactions that are not
requests change nothing. -/
def weightsOf (n : Nat) (H : List Tx) : Weight (Fin n) :=
  (H.foldl (fun s x => match Request.decode n x with
    | some q => applyRequest s q
    | none => s) (genesis n, [])).1

end Consensus.Valset

namespace Consensus.Goldilocks.DynastyRule
open FG

variable {n : Nat}

/-- The requests on a chain: the decoded inputs of its blocks. In ePBS, transactions carried only by
a payload are not among them and do not change the validator set. -/
def requests (c : List (FGBlock n)) : List Tx := c.flatMap fun B => Blocks.decodeTxs B.input

/-- The slot of the block of `c` with the given root; genesis has slot `0`. -/
def slotOf (c : List (FGBlock n)) (root : Nat) : Nat :=
  ((c.reverse.find? fun B => B.root = root).map (·.slot)).getD 0

/-- A table: its number, the root of the block that captured it, and the requests that it applies,
in chain order. -/
structure Capture where
  index : Nat
  block : Nat
  requests : List Tx

/-- The weights of a table. -/
def Capture.weights (n : Nat) (C : Capture) : Weight (Fin n) := Valset.weightsOf n C.requests

/-- The two tables of a chain, the capture that the next rotation installs, and the slot of the
last rotation block. -/
structure Tables where
  previous : Capture
  current : Capture
  next : Capture
  start : Nat

/-- The tables of genesis, whose root is `g`. -/
def Tables.genesis (g : Nat) : Tables := ⟨⟨0, g, []⟩, ⟨0, g, []⟩, ⟨1, g, []⟩, 0⟩

/-- The two tables that test the next block. -/
def Tables.installed (T : Tables) : List Capture := [T.previous, T.current]

/-- Two thirds of the weight in both tables. A table without weight passes nobody. -/
def Tables.Passes (T : Tables) (A : Finset (Fin n)) : Prop :=
  ∀ C ∈ T.installed, 0 < total (C.weights n) ∧ 2 * total (C.weights n) ≤ 3 * mass (C.weights n) A

instance (T : Tables) (A : Finset (Fin n)) : Decidable (T.Passes A) :=
  inferInstanceAs (Decidable (∀ C ∈ T.installed, _))

/-- The tables after a block took the chain state from `σ` to `σ'`. -/
def Tables.rotate (T : Tables) (σ σ' : ChainState n) : Tables :=
  if σ.h < σ'.h ∧ 0 < σ'.hF ∧ T.start ≤ slotOf σ'.chain σ'.F then
    ⟨T.current, T.next, ⟨T.next.index + 1, σ'.L, requests σ'.chain⟩, σ'.s⟩
  else T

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

/-- The chain state and the tables of a chain, block by block: each block is counted with the
tables of its parent. `none`: a block is refused. -/
def run (gp : FGParams) (c : List (FGBlock gp.n)) : Option (ChainState gp.n × Tables) :=
  c.foldl (fun o B => o.bind fun s =>
    (({ gp with quorum := s.2.rule } : FGParams).stateTransition s.1 B).map
      fun σ' => (σ', s.2.rotate s.1 σ')) (some (ChainState.init gp, .genesis gp.genesis))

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

end Consensus.Goldilocks.DynastyRule
end

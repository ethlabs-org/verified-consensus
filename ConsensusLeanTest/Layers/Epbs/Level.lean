module
public import ConsensusLeanTest.Layers.Chain.Run
public import ConsensusLeanTest.Layers.Epbs.Blocks
public import ConsensusLeanTest.Layers.Paper.SlowLocks
public import Mathlib.Data.Set.Card

@[expose] public section

/-! # The paper level with ePBS

The chain and the locks are those of the paper level. The blocks are places (`Epbs.Blocks`). A node
that has the payload of its head builds and votes on it, and else it goes on without it. Left out:
who builds and pays, and votes on whether the payload came in time. -/

namespace Consensus.Layers.Epbs

open Chain

variable {V B : Type} [PartialOrder B] [OrderBot B] {onPayload : B → Prop}

open Classical in
/-- A head whose payload is settled. If it was open, the node goes on with the payload if it has it,
and else without it. `has` are the blocks whose payload the node has. -/
noncomputable def withPayload (has : Set B) (H : Place onPayload) : Place onPayload :=
  if H.payload = .open then ⟨H.block, if H.block ∈ has then .paid else .missed⟩ else H

/-- **Proposals under ePBS.** As for one proposal, but from the head with its payload. `has s v` are
the payloads that `v` has when it votes or proposes in slot `s`. -/
def payloadBallot (has : Nat → V → Set B) : Ballot V (Place onPayload) where
  takes _ _ S := {Q | S = {Q}}
  builds s v H X := X = withPayload (has s v) H
  picks s v S H X := (∃ Q, S = {Q} ∧ Q.parent = withPayload (has s v) H ∧ X = Q.block) ∨
    (∀ Q, S = {Q} → Q.parent ≠ withPayload (has s v) H) ∧ X = withPayload (has s v) H

/-- **The protocol.** -/
noncomputable def goldilocks (k : Nat) (has : Nat → V → Set B) : Parts V (Place onPayload) :=
  simple (fun _ A => A.ncard) { writes := slowLocks k } (payloadBallot has)

/-- In slot `s` all nodes have the same payloads. -/
def SamePayloads (has : Nat → V → Set B) (s : Nat) : Prop := ∀ v w, has s v = has s w

/-- **A payload gets in**: if the block of a sole honest proposer of slot `s + 1` has its payload
revealed to everybody before the votes of slot `s + 2`, every awake node confirms it there. -/
def PayloadIn (r : Run V (Place onPayload)) (k : Nat) (has : Nat → V → Set B) : Prop :=
  ∀ g s p Q a, (r.outcome (goldilocks k has)).Settled k g s →
    (r.outcome (goldilocks k has)).GoodFrom s (s + 2) → r.OnlyLeader s p Q →
    Q.block = ⟨a, .open⟩ → SamePayloads has (s + 1) → (∀ v, a ∈ has (s + 2) v) →
      ∀ v ∈ r.awake (s + 2), r.Confirms (goldilocks k has) v (s + 2) ⟨a, .paid⟩

/-- **What is claimed.** A confirmed payload is safe and survives an outage like any other place.
The chain is live in the slots in which nodes agree on which payloads came, and payloads get in. -/
def Claims (V B : Type) [PartialOrder B] [OrderBot B] (onPayload : B → Prop) (k : Nat) : Prop :=
  ∀ (has : Nat → V → Set B) (r : Run V (Place onPayload)), r.Follows (goldilocks k has) →
    (r.outcome (goldilocks k has)).Guarantees k k (progress := SamePayloads has) ∧
      PayloadIn r k has

end Consensus.Layers.Epbs
end

module
public import ConsensusLeanTest.Layers.Modules.Feature.Proposals

@[expose] public section

/-! # Blocks whose payload may be missing

As in `Feature/Proposals`, but a block and its payload travel apart (ePBS). The payload of a block
may come late or never. The next block says whether it builds on this payload, and a node votes for
it only if it has seen the same. -/

namespace Consensus.Layers.Modules

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-- Proposals with payloads. -/
structure Payloads (V B : Type) extends Proposals V B where
  /-- The block just below a block, and whether the block builds on the payload of that one. -/
  below : B → B
  builds : B → Prop
  /-- The blocks whose payload a node has when it votes or proposes in a slot. -/
  has : Nat → V → Set B

/-- What the block says about the payload below it is what node `v` sees in slot `s`. -/
def Payloads.Right (q : Payloads V B) (s : Nat) (v : V) (X : B) : Prop :=
  q.builds X ↔ q.below X ∈ q.has s v

/-- **The rules of proposing and voting with payloads.** -/
structure Payloads.Rules (q : Payloads V B) (D : Design V B) (r : Run V B) : Prop where
  /-- A proposal is one new block on its parent. -/
  onParent : ∀ s v P, q.received s v = some P → P.parent = q.below P.block ∧ P.parent < P.block ∧
    ∀ X < P.block, X ≤ P.parent
  lists : ∀ s v, r.listed s v = {x | ∃ P, q.received s v = some P ∧ x ∈ P.votes}
  /-- **Voting**: for the proposal if it sits on the voter's head and is right about the payload,
  and else for the head. -/
  votes : ∀ s, ∀ v ∈ r.voters (s + 1),
    (∃ P, q.received (s + 1) v = some P ∧ P.parent = r.head (s + 1) v ∧ q.Right (s + 1) v P.block ∧
      r.vote (s + 1) v = P.block) ∨
    (∀ P, q.received (s + 1) v = some P → P.parent = r.head (s + 1) v →
      ¬ q.Right (s + 1) v P.block) ∧ r.vote (s + 1) v = r.head (s + 1) v
  /-- **Proposing**: as before, and the new block is right about the payload. -/
  proposes : ∀ s p P, q.leader (s + 1) = some (p, P) → p ∈ r.awake s ∧ P.votes = r.seen p s 4 ∧
    r.Head D p s P.votes P.parent ∧ q.Right (s + 1) p P.block

/-- A run of the chain with payloads. -/
structure Paid (D : Design V B) where
  chain : Run V B
  payloads : Payloads V B
  follows : chain.Follows D
  proposed : payloads.Rules D chain

/-- **What is due**: as without payloads, if all awake nodes also have the payload below the new
block, or none has it. -/
def Paid.Due {D : Design V B} (p : Calm V B) (r : Paid D) (X : B) (v : V) (t : Nat) : Prop :=
  ∃ g s u P, t = s + 1 ∧ p r.chain g s ∧ r.payloads.leader (s + 1) = some (u, P) ∧
    (∀ w ∈ r.chain.awake s, r.payloads.received (s + 1) w = some P ∧
      (P.parent ∈ r.payloads.has (s + 1) w ↔ P.parent ∈ r.payloads.has (s + 1) u)) ∧
    v ∈ r.chain.awake (s + 1) ∧ X = P.block

/-- **No confirmed block builds on a payload that nobody has**: some voter had it when it voted. -/
def Paid.PayloadsSeen {D : Design V B} (r : Paid D) : Prop := (∀ i, r.chain.Good D i) →
  ∀ v s C, r.chain.Confirms v s C → ∀ X ≤ C, X ≠ ⊥ → r.payloads.builds X →
    ∃ i ≤ s, ∃ u ∈ r.chain.voters i, r.payloads.below X ∈ r.payloads.has i u

end Consensus.Layers.Modules
end

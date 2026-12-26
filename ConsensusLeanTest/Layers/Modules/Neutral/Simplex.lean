module
public import ConsensusLeanTest.Layers.Modules.Generic.Claims
public import Mathlib.Data.Set.Card

@[expose] public section

/-! # A protocol with rounds and two-thirds quorums

Simplex, with a final output only. Nodes go through rounds at their own speed, so two nodes can be
in different rounds at one time. In a round its leader proposes a block, and nodes vote for it, or
to skip the round when it takes too long. A node that did not vote to skip also votes to close the
round, and a closed round makes its block final. Time is counted in message delays. -/

namespace Consensus.Layers.Modules.Simplex

variable {V B : Type} [PartialOrder B]

/-- What nodes sign. -/
inductive Msg (B : Type) where
  | vote (h : Nat) (b : B)
  | skip (h : Nat)
  | close (h : Nat)

structure Run (V B : Type) where
  honest : Set V
  leader : Nat → V
  /-- The block that the leader of round `h` proposes, if it is honest. -/
  proposal : Nat → B
  /-- The round of a node at a time. Rounds start at 1. -/
  round : V → Nat → Nat
  /-- What a node has signed by a time, and what it has seen, with the signers. -/
  signed : V → Nat → Set (Msg B)
  seen : V → Nat → Set (V × Msg B)

namespace Run

variable (r : Run V B)

/-- At time `t` node `v` has seen `m` from two thirds of the nodes. -/
def Quorum (v : V) (t : Nat) (m : Msg B) : Prop :=
  2 * Nat.card V ≤ 3 * {u | (u, m) ∈ r.seen v t}.ncard

/-- `b` can follow in round `h`: its parent `a` has a quorum of an earlier round, or is the first
block, and all rounds between were skipped. -/
def Extends [OrderBot B] (v : V) (t h : Nat) (b : B) : Prop := ∃ a < b, ∃ g < h,
  (g = 0 ∧ a = ⊥ ∨ r.Quorum v t (.vote g a)) ∧ ∀ i, g < i → i < h → r.Quorum v t (.skip i)

/-- **The rules.** -/
structure Follows [OrderBot B] : Prop where
  /-- Two blocks below one block are on one chain. -/
  tree : ∀ a b c : B, a ≤ c → b ≤ c → OneChain a b
  genuine : ∀ v t, ∀ u ∈ r.honest, ∀ m, (u, m) ∈ r.seen v t → m ∈ r.signed u t
  grows : ∀ v, ∀ t t', t ≤ t' → r.signed v t ⊆ r.signed v t' ∧ r.seen v t ⊆ r.seen v t'
  /-- A node enters the next round when it has seen a quorum for a block of its round, or to skip
  it. -/
  enters : ∀ v ∈ r.honest, ∀ t h, h < r.round v t ↔
    ∀ i, 1 ≤ i → i ≤ h → r.Quorum v t (.skip i) ∨ ∃ b, r.Quorum v t (.vote i b)
  /-- One vote in a round, for a block of its leader that can follow. -/
  votes : ∀ v ∈ r.honest, ∀ t h b, .vote h b ∈ r.signed v t → r.Extends v t h b ∧
    (r.leader h ∈ r.honest → b = r.proposal h) ∧ ∀ t' b', .vote h b' ∈ r.signed v t' → b' = b
  /-- Nobody both skips and closes a round. -/
  closes : ∀ v ∈ r.honest, ∀ t t' h, .close h ∈ r.signed v t → .skip h ∉ r.signed v t'
  /-- A node skips a round after four delays in it. -/
  patient : ∀ v ∈ r.honest, ∀ t h, .skip h ∈ r.signed v t →
    ∃ t', t' + 4 ≤ t ∧ h ≤ r.round v t'
  /-- An honest leader's block can follow, and nodes vote for it when they get it in its round. -/
  proposes : ∀ h, r.leader h ∈ r.honest → ∀ t, r.round (r.leader h) t = h →
    r.Extends (r.leader h) t h (r.proposal h) ∧ .vote h (r.proposal h) ∈ r.signed (r.leader h) t
  answers : ∀ v ∈ r.honest, ∀ t h, r.round v t = h → r.leader h ∈ r.honest →
    (r.leader h, .vote h (r.proposal h)) ∈ r.seen v t → .vote h (r.proposal h) ∈ r.signed v t
  /-- A node that leaves a round with a quorum for a block, and did not skip it, closes it. -/
  closing : ∀ v ∈ r.honest, ∀ t h b, r.Quorum v t (.vote h b) → .skip h ∉ r.signed v t →
    .close h ∈ r.signed v t

/-- From time `g` on the network is good: what one honest node has seen or signed, all have seen
one delay later. -/
def GoodFrom (g : Nat) : Prop := ∀ v ∈ r.honest, ∀ w ∈ r.honest, ∀ t ≥ g,
  r.seen v t ⊆ r.seen w (t + 1) ∧ ∀ m ∈ r.signed v t, (v, m) ∈ r.seen w (t + 1)

/-- **The output**: `v` shows all blocks up to a block of a closed round. -/
def Final (v : V) (t : Nat) (x : B) : Prop :=
  ∃ h b, x ≤ b ∧ r.Quorum v t (.vote h b) ∧ r.Quorum v t (.close h)

end Run

variable (V B) in
/-- What users see: a final output only. -/
def system [OrderBot B] : System V Nat B B where
  Run := {r : Run V B // r.Follows}
  out
    | .final => some fun r => r.1.Final
    | _ => none
  has y x := x ≤ y

/-- **The terms**: safety with less than a third faulty, on any network. If the leader of round `h`
is honest, and the network has been good since before the first honest node entered the round, its
block is final everywhere five delays later. -/
def terms [OrderBot B] : Terms (system V B) where
  honest r v _ := v ∈ r.1.honest
  agree _ r v _ w _ := v ∈ r.1.honest ∧ w ∈ r.1.honest ∧ 3 * r.1.honestᶜ.ncard < Nat.card V
  keep _ r v t w u := v = w ∧ v ∈ r.1.honest ∧ t ≤ u
  survive _ _ _ _ _ := False
  due _ r x v t := v ∈ r.1.honest ∧ 3 * r.1.honestᶜ.ncard < Nat.card V ∧ ∃ h g, 1 ≤ h ∧
    r.1.leader h ∈ r.1.honest ∧ x = r.1.proposal h ∧ r.1.GoodFrom g ∧
    (∀ w ∈ r.1.honest, r.1.round w g < h) ∧ ∃ w ∈ r.1.honest, ∃ s, h ≤ r.1.round w s ∧ s + 5 ≤ t

/-- The claims. -/
def Claims : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B],
  Meets (system V B) terms

end Consensus.Layers.Modules.Simplex
end

module
public import ConsensusLeanTest.Layers.Steps.Node.Level
public import ConsensusLeanTest.Layers.Steps.Node.Obligations
public import ConsensusLeanTest.Layers.Steps.Paper.Glue

public section

/-! # The claims of the paper level carry down to nodes -/

namespace Consensus.Layers.Steps.Node

open Chain

/-- What is still to be proved about nodes in general. -/
structure NodesWork : Prop where
  follow : NodesFollow
  agree : OutcomesAgree

/-- **A level of the nodes gets the claims of the paper level with the same parts**, once its keeper
keeps the locks. -/
theorem NodesWork.down (h : NodesWork) {V B : Type} [Finite V] [PartialOrder B] [OrderBot B]
    {P : Parts V B} {locks : (Nat → Note V B) → Nat → Set B} (hc : Counts P.size)
    (hK : P.keeper.Keeps locks) (fin : ∀ X : B, ({Y | Y ≤ X} : Set B).Finite) {r : Run P}
    (hr : r.Follows) : r.paper.Follows ⟨P.size, locks, P.ballot⟩ ∧
      r.outcome.Refines (r.paper.outcome ⟨P.size, locks, P.ballot⟩) :=
  ⟨h.follow V B P locks r hc hK fin hr, h.agree V B P locks r hK hr⟩

/-- **The claims at the node level**, from those at the paper level. -/
theorem claims (h : NodesWork) (hK : SlowKept) (hn : Paper.NumbersCount) (V B : Type) [Finite V]
    [SemilatticeInf B] [OrderBot B] (fin : ∀ X : B, ({Y | Y ≤ X} : Set B).Finite) (k : Nat)
    (paper : Paper.Claims V B k) : Claims V B k := by
  intro r hr
  obtain ⟨h1, h2⟩ := h.down (locks := slowLocks k) (hn V) (hK V B k) fin hr
  obtain ⟨-, a, b, c⟩ := paper _ h1
  exact ⟨fun g => h2.safe (a g), fun g => h2.live (b g), h2.survives c⟩

end Consensus.Layers.Steps.Node
end

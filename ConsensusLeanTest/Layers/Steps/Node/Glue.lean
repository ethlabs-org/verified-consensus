module
public import ConsensusLeanTest.Layers.Steps.Node.Level
public import ConsensusLeanTest.Layers.Steps.Node.Obligations
public import ConsensusLeanTest.Layers.Steps.Restart.Glue

public section

/-! # The claims carry down to nodes with messages

They go through the level with restarts. `NodesWork.down` is the step from nodes with messages to
the paper level. -/

namespace Consensus.Layers.Steps.Node

open Chain

/-- What is still to be proved about nodes in general. -/
structure NodesWork : Prop where
  follow : NodesFollow
  agree : OutcomesAgree
  restart : Restart.RestartsFollow

/-- **A level of the nodes gets the claims of the paper level with the same parts**, once its keeper
keeps the locks. -/
theorem NodesWork.down (h : NodesWork) {V B : Type} [Finite V] [PartialOrder B] [OrderBot B]
    {P : Parts V B} {locks : (Nat → Note V B) → Nat → Set B} (hc : Counts P.size)
    (hK : P.keeper.Keeps locks) (fin : ∀ X : B, ({Y | Y ≤ X} : Set B).Finite) {r : Run P}
    (hr : r.Follows) : r.paper.Follows (simple P.size locks P.ballot) ∧
      r.outcome.Refines (r.paper.outcome (simple P.size locks P.ballot)) :=
  have ⟨h1, h2⟩ := h.restart V B P locks r.slots hK (h.follow V B P r hc fin hr)
  ⟨h1, (h.agree V B P r hr).trans h2⟩

/-- **The claims at the node level**, from those at the level with restarts. -/
theorem claims (h : NodesWork) (hn : Paper.NumbersCount) (V B : Type) [Finite V]
    [SemilatticeInf B] [OrderBot B] (fin : ∀ X : B, ({Y | Y ≤ X} : Set B).Finite) (k : Nat)
    (slots : Restart.Claims V B k) : Claims V B k := by
  intro r hr
  have h2 := h.agree V B _ r hr
  obtain ⟨a, b, c⟩ := slots _ (h.follow V B _ r (hn V) fin hr)
  exact ⟨fun g => h2.safe (a g), fun g => h2.live (b g), h2.survives c⟩

end Consensus.Layers.Steps.Node
end

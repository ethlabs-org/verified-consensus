module
public import ConsensusLeanTest.Layers.Node.Level
public import ConsensusLeanTest.Layers.Node.Obligations
public import ConsensusLeanTest.Layers.Restart.Glue

public section

/-! # The claims carry down to nodes with messages

They go through the level with restarts. `NodesWork.down` is the step from nodes with messages to
the paper level. -/

namespace Consensus.Layers.Node

open Chain

/-- What is still to be proved about nodes in general. -/
structure NodesWork : Prop where
  follow : NodesFollow
  agree : OutcomesAgree
  restart : Restart.RestartsFollow

/-- **A level of the nodes gets the claims of the paper level with the same parts**, once its keeper
keeps the locks. -/
theorem NodesWork.down (h : NodesWork) {V B : Type} [Finite V] [PartialOrder B] [OrderBot B]
    {P : Parts V B} {Λ : Locks V B} (hc : Counts P.size) (hb : Balloting P.ballot)
    (hK : P.keeper.Keeps Λ) (fin : ∀ X : B, ({Y | Y ≤ X} : Set B).Finite) {r : Run P}
    (hr : r.Follows) : r.paper.Follows (simple P.size Λ P.ballot) ∧
      r.outcome.Refines (r.paper.outcome (simple P.size Λ P.ballot)) :=
  have ⟨h1, h2⟩ := h.restart V B P Λ r.slots hK (h.follow V B P r hc hb fin hr)
  ⟨h1, (h.agree V B P r hb hr).trans h2⟩

/-- **The claims at the node level**, from those at the level with restarts. -/
theorem claims (h : NodesWork) (hn : Paper.NumbersCount) (ho : Paper.OneProposal)
    (V B : Type) [Finite V] [SemilatticeInf B] [OrderBot B]
    (fin : ∀ X : B, ({Y | Y ≤ X} : Set B).Finite) (k : Nat)
    (slots : Restart.Claims V B k) : Claims V B k := by
  intro r hr
  have hb := (ho V B).1
  exact (h.agree V B _ r hb hr).guarantees (slots _ (h.follow V B _ r (hn V) hb fin hr))

end Consensus.Layers.Node
end

module
public import ConsensusLeanTest.Layers.Slots.TodayRun

@[expose] public section

/-! # When two nodes look at the same votes

What a node here reads is a `Look`, and what today's node reads is an `AC.View`. The proof that both
nodes read the same ends in `SameView`, and the proof that they then find the same head, count and
locks starts from it. -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V}

/-- **The same votes of slot `s`**, and the same of them support blocks. All votes of the view are
of this slot. -/
structure SameView (s : Nat) (L : Chain.Look V (Name S rho hn))
    (W : AC.View (params (E := E) S hn).n) : Prop where
  all : ∀ x X, (x, X) ∈ L.all ↔ (⟨rho.ownKey x, s, X.root⟩ : AC.Vote (Fintype.card V)) ∈ W.votes
  resolved : ∀ x X, (x, X) ∈ L.resolved ↔
    (⟨rho.ownKey x, s, X.root⟩ : AC.Vote (Fintype.card V)) ∈ W.support
  slot : (∀ y ∈ W.votes, y.slot = s) ∧ ∀ y ∈ W.support, y.slot = s

end Consensus.Layers.Slots.TodayRun
end

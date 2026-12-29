module
public import ConsensusLeanLayers.Combined.TodayCalls
public import ConsensusLeanLayers.Framed.Backed

@[expose] public section

/-! # Nodes that run today's Goldilocks, for any quorum rule

`Combined/TodayCalls` asks that more than a third of the validators are honest to the end. That is
used for one thing: whenever enough votes decided on a block, somebody honest signed one of them,
by the rules and before any node had the chain with these votes. Here this is asked itself
(`Run.Backed`), for any quorum rule, also one that chains give and change. **Nobody needs to stay
honest**: who signed may turn faulty afterwards.

What `TodayCalls` claims, and what is said there about recovery and outages, follows from this. For
a fixed set `Backed` follows from the numbers (`Run.Follows.backed` in `Check/TodayCallsStep`). -/

namespace Consensus.Layers.TodayCalls

open Chain Finality

variable {V B : Type} [PartialOrder B] [OrderBot B] {P : Parts V B} (r : Run P)

/-- **Somebody signed for the pair `p` before any node took the block `b`**, and signed it by the
rules: with what it had when it had taken its own block and vote of that time, it might
(`State.MaySign`). `honest t` are those who are honest at time `t`. -/
def Run.SignedOn (honest : (time : Nat) → Set V) (b : B) (p : Nat × B) : Prop :=
  ∀ v t, r.own v t = some b ∨ .block b ∈ r.calls v t → ∃ t' < t, ∃ u ∈ honest t',
    ∃ i, r.OwnFirst u t' i ∧ (r.within u t' i).MaySign (t' / 4) p.1 p.2

/-- **What enough votes decided, somebody honest signed for before**, and nothing is decided on the
chain of genesis. -/
def Run.Backed (honest : (time : Nat) → Set V) (enough : B → Set V → Prop) : Prop :=
  ∀ b p, P.text.record.Decided P.text.justified enough b p → b ≠ ⊥ ∧ r.SignedOn honest b p

end Consensus.Layers.TodayCalls
end

module
public import ConsensusLeanTest.Layers.BlankSlate.Levels.G3

@[expose] public section

/-! # G3: what is left to prove -/

namespace Consensus.Slate.G3

open Consensus.Slate.Voting Consensus.Slate.Finality Consensus.Slate.Carry

variable (V B : Type) [PartialOrder B] [OrderBot B]

/-- Two sets of two thirds share a third, and so on (`QuorumLaws`). -/
def Crossed : Prop := ∀ f : Record V B, QuorumLaws fixed f

/-- Two thirds of all validators include an honest one, if more than a third are honest. -/
def HonestInQuorum : Prop := ∀ honest S : Set V, 3 * honestᶜ.ncard < 2 * Nat.card V →
  2 * Nat.card V ≤ 3 * S.ncard → ∃ v ∈ honest, v ∈ S

/-- Every lock that anybody ever holds is on one chain with what was confirmed before an outage. -/
def LocksAgree (k : Nat) : Prop := ∀ r, (G1.paper V B k).Follows r → ∀ m e v s C,
  ((G1.paper V B k).sys r).Outage k k m e → s + k + 1 ≤ m →
    ((G1.paper V B k).sys r).Confirms v s C → ∀ w t X, r.locked w t X → OneChain C X

end Consensus.Slate.G3

end

module
public import ConsensusLeanTest.Layers.BlankSlate.Voting.Unit
public import ConsensusLeanTest.Layers.BlankSlate.Voting.SlowFor
public import ConsensusLeanTest.Layers.BlankSlate.Voting.OneProposer

@[expose] public section

/-! # E3. Goldilocks with another lock lifetime

G1 with a slow lock that still needs `k` results in a row, but binds for `l` slots, `2 ≤ l ≤ k`.
The claims are those of G1, with `l` where the lifetime matters: a run is settled `k + l - 2` slots
after its first good slot, and an outage may last until slot `m + l`. -/

namespace Consensus.Slate.E3

open Consensus.Slate.Voting

variable (V B : Type) [PartialOrder B] [OrderBot B]

/-- **The protocol.** -/
def shortPaper (k l : Nat) : Protocol V B := withSlowFor unit one k l

/-- **Safety**, with recovery after a bad start. -/
def Safe (k l : Nat) : Prop := (shortPaper V B k l).Safe

/-- **Progress.** -/
def Live (k l : Nat) : Prop := (shortPaper V B k l).Live

/-- **The output survives an outage.** -/
def Survives (k l : Nat) : Prop := (shortPaper V B k l).Survives

end Consensus.Slate.E3

end

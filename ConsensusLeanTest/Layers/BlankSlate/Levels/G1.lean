module
public import ConsensusLeanTest.Layers.BlankSlate.Voting.Unit
public import ConsensusLeanTest.Layers.BlankSlate.Voting.Slow
public import ConsensusLeanTest.Layers.BlankSlate.Voting.OneProposer

@[expose] public section

/-! # G1. Goldilocks at paper level: the available chain

One vote each, slow locks, one proposer in a slot. The rules are those of `Voting/Rules` with these
three choices, and the claims are those of `Carry/System`: safety also after a bad start, progress
in every slot with an honest proposer, and survival of an outage shorter than `k` slots.

Left out: how nodes store and send messages, transactions, finality, and three features of the full
protocol: fast locks, confirmation before the end of a slot, and giving up a lock early. -/

namespace Consensus.Slate.G1

open Consensus.Slate.Voting

variable (V B : Type) [PartialOrder B] [OrderBot B]

/-- **The protocol.** A lock rests on `k` results in a row and binds for the slots `j + 2` to
`j + k`. -/
def paper (k : Nat) : Protocol V B where
  counting := unit
  kinds := [slow k]
  proposing := one
  span := k
  life := k
  hold := k

/-- **Safety**, with recovery after a bad start. -/
def Safe (k : Nat) : Prop := (paper V B k).Safe

/-- **Progress.** -/
def Live (k : Nat) : Prop := (paper V B k).Live

/-- **The output survives an outage.** -/
def Survives (k : Nat) : Prop := (paper V B k).Survives

end Consensus.Slate.G1

end

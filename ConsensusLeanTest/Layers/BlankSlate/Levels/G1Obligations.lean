module
public import ConsensusLeanTest.Layers.BlankSlate.Levels.G1
public import ConsensusLeanTest.Layers.BlankSlate.Voting.Glue

@[expose] public section

/-! # G1: what is left to prove

Four obligations. The last three are stated for every way to count and, where it does not matter,
every way to propose and every list of locks, as long as these meet their laws: their arguments use
nothing else of them. A protocol that changes only those parts takes them over as they are. -/

namespace Consensus.Slate.G1

open Consensus.Slate.Voting Consensus.Slate.Carry

variable (V B : Type) [PartialOrder B] [OrderBot B]

/-- The protocol with slow locks only, for any counting and proposing. -/
def withSlow (c : Counting V B) (p : Proposing V B) (k : Nat) : Protocol V B where
  counting := c
  kinds := [slow k]
  proposing := p
  span := k
  life := k
  hold := k

/-- Counting one vote each meets the laws of counting. -/
def Counted : Prop := CountLaws (unit : Counting V B)

/-- A slow lock written after `k` good slots is voted for by all ever after. -/
def Lasting (k : Nat) : Prop :=
  ∀ c p, CountLaws c → ProposeLaws p → (withSlow V B c p k).Lasting

/-- A slow lock is written only on what was voted for, also in an outage shorter than `k`. -/
def Written (k : Nat) : Prop :=
  ∀ c p, CountLaws c → ProposeLaws p → (withSlow V B c p k).Written

/-- With one proposer, an honest proposer is followed. -/
def Followed : Prop :=
  ∀ (c : Counting V B) kinds (r : Run V B), CountLaws c → r.Follows c kinds one →
    LeadLaws (r.sys c kinds one)

end Consensus.Slate.G1

end

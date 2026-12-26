module
public import ConsensusLeanTest.Layers.BlankSlate.Levels.D2
public import ConsensusLeanTest.Layers.BlankSlate.Carry.Laws

@[expose] public section

/-! # D2: what is left to prove

Four obligations, each a law group of the carrying family for the runs of this level. The fifth
group, that locks rest on results, is proved in the glue. -/

namespace Consensus.Slate.D2

open Consensus.Slate.Voting Consensus.Slate.Carry

variable (V B : Type) [PartialOrder B] [OrderBot B] (first : B → B → Prop)

/-- One good slot. What all vote for is found, and two results agree, as in G1: the result does not
use the walk. New here: a voter's walk passes every block that some node found, unless a lock is
against it. -/
def Stepped (k : Nat) : Prop := ∀ r : Run V B, Follows first k r → StepLaws (sys k r)

/-- A lock written after `k` good slots is voted for by all ever after. -/
def Lasting (k : Nat) : Prop := ∀ r : Run V B, Follows first k r → RecoveryLaws k (sys k r)

/-- Locks through an outage: the walk starts at the highest lock, so a vote extends every lock. -/
def Outaged (k : Nat) : Prop := ∀ r : Run V B, Follows first k r → OutageLaws k k (sys k r)

/-- An honest proposer is followed: walks over the same votes from locks on one chain that all
voted for end at the same block. -/
def Led (k : Nat) : Prop := ∀ r : Run V B, Follows first k r → LeadLaws (sys k r)

end Consensus.Slate.D2

end

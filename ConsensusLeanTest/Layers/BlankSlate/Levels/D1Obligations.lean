module
public import ConsensusLeanTest.Layers.BlankSlate.Levels.D1
public import ConsensusLeanTest.Layers.BlankSlate.Carry.Laws

@[expose] public section

/-! # D1: what is left to prove

Six obligations of its own. Five say that a law group of the carrying family holds of an execution,
each from the facts about the frame that it needs. From G3 it takes `Crossed` and `HonestInQuorum`
as they are. -/

namespace Consensus.Slate.D1

open Consensus.Slate.Voting Consensus.Slate.Carry

variable (V B : Type) [PartialOrder B] [OrderBot B]

/-- One good slot, if the finalized block is voted for and what was found is allowed. -/
def Stepped (k : Nat) : Prop := ∀ (e : Exec V B) honest, e.Follows k honest → e.FinalVoted →
  e.FoundAllowed → StepLaws (e.sys k)

/-- A lock that has moved back still rests on a result of its holder. -/
def Rested (k : Nat) : Prop := ∀ (e : Exec V B) honest, e.Follows k honest → LockLaws k (e.sys k)

/-- A lock written after `k` good slots is voted for by all ever after. -/
def Lasting (k : Nat) : Prop := ∀ (e : Exec V B) honest, e.Follows k honest → e.Framed k →
  RecoveryLaws k (e.sys k)

/-- Locks through an outage, if a block that all vote for stays allowed. -/
def Outaged (k : Nat) : Prop := ∀ (e : Exec V B) honest, e.Follows k honest → e.FinalVoted →
  e.VotedPasses k → OutageLaws k k (e.sys k)

/-- An honest proposer is followed, if voters and proposer have one frame. -/
def Led (k : Nat) : Prop := ∀ (e : Exec V B) honest, e.Follows k honest → e.FoundAllowed →
  e.SameFrame → LeadLaws (e.sys k)

/-- Every lock that anybody ever holds is on one chain with what was confirmed before an outage. -/
def LocksAgree (k : Nat) : Prop := ∀ (e : Exec V B) honest, e.Follows k honest → e.Framed k →
  ∀ m o v s C, (e.sys k).Outage k k m o → s + k + 1 ≤ m → (e.sys k).Confirms v s C →
    ∀ w t X, e.run.locked w t X → OneChain C X

end Consensus.Slate.D1

end

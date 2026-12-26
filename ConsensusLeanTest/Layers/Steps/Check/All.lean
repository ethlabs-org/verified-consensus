module
public import ConsensusLeanTest.Layers.Steps.Check.Framed
public import ConsensusLeanTest.Layers.Steps.Check.Nodes
public import ConsensusLeanTest.Layers.Steps.Check.Rest
public import ConsensusLeanTest.Layers.Steps.Check.Restart
public import ConsensusLeanTest.Layers.Steps.Check.Walk
public import ConsensusLeanTest.Layers.Steps.Combined.FastWeightsGlue
public import ConsensusLeanTest.Layers.Steps.Combined.FullGlue
public import ConsensusLeanTest.Layers.Steps.Combined.NodeWeightsGlue
public import ConsensusLeanTest.Layers.Steps.Epbs.Glue
public import ConsensusLeanTest.Layers.Steps.Finality.Glue
public import ConsensusLeanTest.Layers.Steps.ShortLocks.Glue
public import ConsensusLeanTest.Layers.Steps.TwoProposers.Glue
public import ConsensusLeanTest.Layers.Steps.ValidatorSet.Glue
public import ConsensusLeanTest.Layers.Steps.Weights.Glue

public section

/-! # The claims of all levels hold

Not part of the design and not measured. Each claim follows from its glue and the checked
obligations. -/

namespace Consensus.Layers.Steps

open Chain Paper FastLocks

theorem chainWorks : ChainWorks :=
  ⟨countingWorks, majorityChooses, headsExist, startWorks, recoveryWorks, outageWorks⟩

theorem fastWorks : FastWorks := ⟨fastLocking, fastBacked⟩

theorem nodesWork : Node.NodesWork :=
  ⟨Node.nodesFollow, Node.outcomesAgree, Restart.restartsFollow⟩

section

variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k l c : Nat}

theorem finality_ok : Finality.Accountable V B ∧ Finality.Agrees V B k :=
  ⟨Finality.accountable Finality.conflictShows Finality.twoThirdsMeet, Finality.agrees chainWorks
    Finality.locksStay numbersCount slowLocks slowLocksBacked oneProposalOk k⟩

theorem framed_ok : Framed.Claims V B k :=
  Framed.claims chainWorks numbersCount oneProposalOk Finality.locksStay Framed.finalIsLock
    Framed.framedHeads Framed.framedChooses Framed.framedAgree Framed.framedLocks_ok

omit [OrderBot B] in
theorem validatorSet_ok : ValidatorSet.Accountable V B :=
  ValidatorSet.accountable Finality.conflictShows ValidatorSet.weightsMeet

theorem epbs_ok (onPayload : B → Prop) : Epbs.Claims V B onPayload k :=
  Epbs.claims chainWorks numbersCount slowLocks slowLocksBacked Epbs.payloadBallot_ok
    Epbs.payloadsGetIn V B onPayload k

theorem fast_ok (hc : c ≤ k) : FastLocks.Claims V B k c :=
  FastLocks.claims fastWorks chainWorks numbersCount slowLocks slowLocksBacked oneProposalOk
    slowSteady hc

theorem weights_ok : Weights.Claims V B k :=
  Weights.claims chainWorks Weights.weightsCount slowLocks slowLocksBacked oneProposalOk

theorem short_ok (hl : l ≤ k) : ShortLocks.Claims V B k l :=
  ShortLocks.claims chainWorks numbersCount ShortLocks.shortLocking ShortLocks.shortBacked
    oneProposalOk hl

theorem two_ok : TwoProposers.Claims V B k :=
  TwoProposers.claims chainWorks numbersCount slowLocks slowLocksBacked TwoProposers.twoProposalsOk

theorem fastWeights_ok (hc : c ≤ k) : FastWeights.Claims V B k c :=
  FastWeights.claims fastWorks chainWorks Weights.weightsCount slowLocks slowLocksBacked
    oneProposalOk slowSteady hc

theorem full_ok (hl : l ≤ k) : Full.Claims V B k l :=
  Full.claims chainWorks Weights.weightsCount ShortLocks.shortLocking ShortLocks.shortBacked
    TwoProposers.twoProposalsOk hl

end

variable {V B : Type} [Finite V] [SemilatticeInf B] [OrderBot B] {k l : Nat}

theorem restart_ok : Restart.Claims V B k :=
  Restart.claims Restart.restartsFollow Node.slowKept V B k (Paper.claimed V B k)

theorem node_ok (fin : ∀ X : B, ({Y | Y ≤ X} : Set B).Finite) : Node.Claims V B k :=
  Node.claims nodesWork numbersCount V B fin k restart_ok

theorem nodeWeights_ok (fin : ∀ X : B, ({Y | Y ≤ X} : Set B).Finite) (hl : l ≤ k) :
    NodeWeights.Claims V B k l :=
  NodeWeights.claims nodesWork chainWorks Node.shortKept Weights.weightsCount
    ShortLocks.shortLocking ShortLocks.shortBacked oneProposalOk fin hl

end Consensus.Layers.Steps
end

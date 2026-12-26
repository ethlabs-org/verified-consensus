module
public import ConsensusLeanTest.Layers.Check.Asleep
public import ConsensusLeanTest.Layers.Check.EpbsEarly
public import ConsensusLeanTest.Layers.Check.EpbsLone
public import ConsensusLeanTest.Layers.Check.Framed
public import ConsensusLeanTest.Layers.Check.GiveUp
public import ConsensusLeanTest.Layers.Check.Keeper
public import ConsensusLeanTest.Layers.Check.Nodes
public import ConsensusLeanTest.Layers.Check.NodesConfirm
public import ConsensusLeanTest.Layers.Check.NodesPaper
public import ConsensusLeanTest.Layers.Check.Occurs
public import ConsensusLeanTest.Layers.Check.Plain
public import ConsensusLeanTest.Layers.Check.QuickOutputRun
public import ConsensusLeanTest.Layers.Check.QuickRenewal
public import ConsensusLeanTest.Layers.Check.QuickSame
public import ConsensusLeanTest.Layers.Check.Rest
public import ConsensusLeanTest.Layers.Check.Restart
public import ConsensusLeanTest.Layers.Check.ThirdVote
public import ConsensusLeanTest.Layers.Check.TodayLocks
public import ConsensusLeanTest.Layers.Check.TodayCallsOccurs
public import ConsensusLeanTest.Layers.Check.TodayCallsStep
public import ConsensusLeanTest.Layers.Check.TodayMessages
public import ConsensusLeanTest.Layers.Check.TodayOutput
public import ConsensusLeanTest.Layers.Check.TodayOutputRuns
public import ConsensusLeanTest.Layers.Check.TodayRecovery
public import ConsensusLeanTest.Layers.Check.TodayRenewal
public import ConsensusLeanTest.Layers.Check.TodayRuns
public import ConsensusLeanTest.Layers.Check.TodaySteps
public import ConsensusLeanTest.Layers.Check.TodayStepsClaims
public import ConsensusLeanTest.Layers.Check.TodayWeights
public import ConsensusLeanTest.Layers.Check.Walk
public import ConsensusLeanTest.Layers.Combined.FastWeightsGlue
public import ConsensusLeanTest.Layers.Combined.FullGlue
public import ConsensusLeanTest.Layers.Combined.NodeTodayGlue
public import ConsensusLeanTest.Layers.Combined.NodeWeightsGlue
public import ConsensusLeanTest.Layers.Combined.TodayCallsGlue
public import ConsensusLeanTest.Layers.Combined.TodayGlue
public import ConsensusLeanTest.Layers.Combined.TodayWeightsGlue
public import ConsensusLeanTest.Layers.Epbs.Glue
public import ConsensusLeanTest.Layers.Finality.Glue
public import ConsensusLeanTest.Layers.Optimistic.NodesGlue
public import ConsensusLeanTest.Layers.ShortLocks.Glue
public import ConsensusLeanTest.Layers.TwoProposers.Glue
public import ConsensusLeanTest.Layers.ValidatorSet.Glue
public import ConsensusLeanTest.Layers.Walk.Glue
public import ConsensusLeanTest.Layers.Weights.Glue

public section

/-! # The claims of all levels hold

Not part of the design and not measured. Each claim follows from its glue and the checked
obligations. -/

namespace Consensus.Layers

open Chain Paper FastLocks

theorem nodesWork : Node.NodesWork :=
  ⟨Node.nodesFollow, Node.outcomesAgree, Restart.restartsFollow⟩

section

variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k l c : Nat}

theorem paper_ok : Paper.Claims V B k :=
  Paper.claims Plain.specialCase oneProposalOk (Paper.claimed V B k)

theorem finality_ok : Finality.Accountable V B ∧ Finality.Agrees V B k :=
  ⟨Finality.accountable Finality.conflictShows Finality.twoThirdsMeet, Finality.agrees chainWorks
    numbersCount slowLocks_ok slowFair oneProposalOk k⟩

theorem walk_ok : Walk.Claims V B k :=
  Walk.claims chainWorks numbersCount slowLocks_ok slowFair oneProposalOk Walk.walkReads
    Walk.walkHeads

theorem framed_ok : Framed.Claims V B k :=
  Framed.claims Framed.limitsWork chainWorks numbersCount slowLocks_ok slowFair oneProposalOk

omit [OrderBot B] in
theorem validatorSet_ok : ValidatorSet.Accountable V B :=
  ValidatorSet.accountable Finality.conflictShows ValidatorSet.weightsMeet

theorem epbs_ok (onPayload : B → Prop) : Epbs.Claims V B onPayload k :=
  Epbs.claims chainWorks numbersCount slowLocks_ok slowFair Epbs.payloadBallot_ok
    Epbs.payloadsGetIn V B onPayload k

theorem fast_ok (hc : c ≤ k) : FastLocks.Claims V B k c :=
  FastLocks.claims Plain.specialCase fastWorks chainWorks numbersCount slowLocks_ok slowFair
    oneProposalOk hc

theorem weights_ok : Weights.Claims V B k :=
  Weights.claims Plain.specialCase chainWorks Weights.weightsCount slowLocks_ok slowFair
    oneProposalOk

theorem short_ok (hl : l ≤ k) : ShortLocks.Claims V B k l :=
  ShortLocks.claims Plain.specialCase chainWorks numbersCount slowLocks_ok slowFair
    ShortLocks.shorterWorks
    oneProposalOk hl

theorem two_ok : TwoProposers.Claims V B k :=
  TwoProposers.claims Plain.specialCase chainWorks numbersCount slowLocks_ok slowFair
    TwoProposers.twoProposalsOk

theorem fastWeights_ok (hc : c ≤ k) : FastWeights.Claims V B k c :=
  FastWeights.claims Plain.specialCase fastWorks chainWorks Weights.weightsCount slowLocks_ok
    slowFair
    oneProposalOk hc

theorem todayLocks_ok (size : Nat → Set V → Nat) (committee : Nat → Set V) (hc : Counts size) :
    let Λ : Locks V B := Today.locks size committee k c
    Λ.writes.Sound k ∧ Λ.Lowers ∧ Λ.writes.Covers k k ∧ ∀ (P : Parts V B) (r : Run V B),
      P.size = size → r.Follows P → (∀ s, 2 * size s (r.others s) < size s (committee s)) →
        r.Reading P → Λ.writes.Fair r P k ∧ Λ.Keeps r P :=
  Today.locks_laws (V := V) (B := B) chainWorks fastWorks addsUpWithin slowLocks_ok slowFair
    GiveUp.givingUpLowers GiveUp.givingUpKeeps size committee k c hc

theorem nodeToday_ok (fin : ∀ X : B, ({Y | Y ≤ X} : Set B).Finite) : NodeToday.Claims V B k c :=
  NodeToday.claims nodesWork chainWorks fastWorks Node.locksKept NodeToday.todayRecent
    NodeToday.givingUpMovable addsUpWithin Weights.weightsCount slowLocks_ok slowFair
    GiveUp.givingUpLowers GiveUp.givingUpKeeps oneProposalOk fin

theorem today_ok : Today.Claims V B k c :=
  Today.claims Framed.limitsWork chainWorks fastWorks addsUpWithin numbersCount slowLocks_ok
    slowFair TwoProposers.twoProposalsOk GiveUp.givingUpLowers GiveUp.givingUpKeeps

theorem todayOutput_ok : Today.OutputClaims V B k c :=
  Today.output_claims (numbersCount V) Today.outputFacts today_ok

/-- Today's Goldilocks, counted by weight. -/
theorem todayWeights_ok : TodayWeights.Accountable V B ∧ TodayWeights.Claims V B k c :=
  ⟨TodayWeights.accountable TodayWeights.firstDispute, TodayWeights.claims Framed.limitsWork
    chainWorks fastWorks addsUpWithin Weights.weightsCount slowLocks_ok slowFair
    TwoProposers.twoProposalsOk GiveUp.givingUpLowers GiveUp.givingUpKeeps
    TodayWeights.firstDispute⟩

/-- Today's Goldilocks, when nodes weigh a slot differently. -/
theorem todaySteps_ok : TodaySteps.Claims V B k c := TodaySteps.claimed

/-- And when a voter can walk twice. -/
theorem todayWalks_ok : TodayWalks.Claims V B k c := TodayWalks.claimed

/-- Both together: good slots in which dynasties spread in time give all claims. -/
theorem todayMessages_ok : TodayMessages.Claims V B k c := TodayMessages.claimed

/-- Today's ePBS Goldilocks. The rules can be followed, also when some payloads come and others do
not. -/
theorem todayEpbs_ok (onPayload : B → Prop) : TodayEpbs.Claims V B onPayload k c :=
  TodayEpbs.claimed V B onPayload k c
theorem todayEpbs_occurs : TodayEpbs.BothOccur := TodayEpbs.Turns.bothOccur
theorem todayEpbs_lone : TodayEpbs.LoneActs := TodayEpbs.Alike.loneActs

/-- Its payload committee reports a payload that is out in time, and its rule for late and double
votes decides in some run. -/
theorem todayEpbsMembers_ok (onPayload : B → Prop) : TodayEpbs.MemberClaims V B onPayload k c :=
  TodayEpbs.memberClaimed V B onPayload k c
theorem todayEpbsMembers_occurs : TodayEpbs.RuleActs := TodayEpbs.Turns.ruleActs
theorem todayEpbsMembers_late : TodayEpbs.LateSeen := TodayEpbs.Alike.lateSeen

/-- Today's ePBS with optimistic confirmation, and its payload committee. In some run users see a
payload early. -/
theorem todayEpbsQuick_ok (onPayload : B → Prop) : TodayEpbsQuick.Claims V B onPayload k c :=
  TodayEpbsQuick.claimed V B onPayload k c
theorem todayEpbsQuick_members (onPayload : B → Prop) :
    TodayEpbsQuick.MemberClaims V B onPayload k c :=
  TodayEpbsQuick.memberClaimed V B onPayload k c
theorem todayEpbsQuick_early : TodayEpbsQuick.PaidEarly := TodayEpbsQuick.Turns.paidEarly

/-- Today's Goldilocks, as nodes run it. -/
theorem todayCalls_ok : TodayCalls.Claims V B k c := TodayCalls.claims TodayCalls.nodesRun today_ok

/-- Today's Goldilocks with optimistic confirmation. -/
theorem optimistic_ok : Optimistic.Claims V B k c := Optimistic.claims
theorem optimisticNodes_ok : Optimistic.NodeClaims V B k c :=
  Optimistic.nodeClaims Optimistic.quickNodesRun optimistic_ok
theorem optimisticRecovers_ok : Optimistic.Recovers V B k c := Optimistic.recovers
theorem optimisticOutput_ok : Optimistic.OutputClaims V B k c := Optimistic.outputClaims
theorem optimisticOutputRecovers_ok : Optimistic.OutputRecovers V B k c :=
  Optimistic.outputRecovers

theorem full_ok (hl : l ≤ k) : Full.Claims V B k l :=
  Full.claims Plain.specialCase chainWorks Weights.weightsCount slowLocks_ok slowFair
    ShortLocks.shorterWorks
    TwoProposers.twoProposalsOk hl

end

variable {V B : Type} [Finite V] [SemilatticeInf B] [OrderBot B] {k l : Nat}

theorem restart_ok : Restart.Claims V B k :=
  Restart.claims Restart.restartsFollow Node.slowKept V B k (Paper.claimed V B k)

theorem node_ok (fin : ∀ X : B, ({Y | Y ≤ X} : Set B).Finite) : Node.Claims V B k :=
  Node.claims nodesWork numbersCount oneProposalOk V B fin k restart_ok

theorem nodeWeights_ok (fin : ∀ X : B, ({Y | Y ≤ X} : Set B).Finite) (hl : l ≤ k) :
    NodeWeights.Claims V B k l :=
  NodeWeights.claims nodesWork chainWorks Node.shortKept Weights.weightsCount
    slowLocks_ok slowFair ShortLocks.shorterWorks oneProposalOk fin hl

end Consensus.Layers
end

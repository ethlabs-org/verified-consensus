module
public import ConsensusLean.Statements.Review
public import ConsensusLean.Main
public import ConsensusLean.Lemmas.Model.Alone
public import ConsensusLean.Proofs.RegimesRealizable.Main
public import ConsensusLean.Proofs.Faithful.Main
public import ConsensusLean.Instances.Goldilocks.Proofs.Growing.Obligations.Main
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Main
public import ConsensusLean.Instances.Goldilocks.Proofs.DynastyRule.Main
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Dynasty.Main

@[expose] public section

/-! # Proofs of the Challenge statements

The eight statements of `Challenge.lean` come from the library: the headlines of Goldilocks and of
ePBS, their regimes, `CutShort`, the two headlines with dynasties, and the obligations endpoint of
Goldilocks. Each statement of `ConsensusLean/Statements/Review.lean` is proved by the existing
theorem whose type it is, so the kernel checks the statement against that theorem's type; these are
not comparator roots. This module is the comparator's solution module (`comparator.json`). The other
Goldilocks milestones are proved lemmas, pinned by `ConsensusLeanTest/MilestoneAxioms.lean`
(`docs/decisions.md` §"Trusted surface and Challenge scope"). -/

namespace Consensus.Review

theorem obligationsSufficient : ObligationsSufficient := @Consensus.Shape.ShapeObligations.correct

theorem obligationsSufficientOn : ObligationsSufficientOn :=
  @Consensus.Shape.ShapeObligationsOn.correct

theorem regimesRealizable : RegimesRealizable := @Consensus.Shape.regimes_realizable

theorem logFaithful : LogFaithful := @Consensus.Model.sysOf_log_faithful

theorem heldIffServed : HeldIffServed := @Consensus.Model.Run.held_iff_served

end Consensus.Review

/-! ## The certified theorems

`Consensus.cutShort` is the theorem of `Lemmas/Model/Alone`, under that name. -/

/-- Goldilocks is correct. -/
theorem Consensus.Goldilocks.goldilocksCorrect : Consensus.Goldilocks.GoldilocksCorrect :=
  Consensus.Goldilocks.Growing.goldilocks_correct

/-- ePBS Goldilocks is correct. -/
theorem Consensus.EpbsGoldilocks.epbsCorrect : Consensus.EpbsGoldilocks.EpbsCorrect :=
  Consensus.EpbsGoldilocks.Correct.correct_all

/-- The regimes of Goldilocks occur. -/
theorem Consensus.Goldilocks.regimesOccur : Consensus.Goldilocks.GoldilocksRegimesOccur :=
  Consensus.Goldilocks.Growing.regimes_occur

/-- The regimes of ePBS Goldilocks occur. -/
theorem Consensus.EpbsGoldilocks.regimesOccur : Consensus.EpbsGoldilocks.EpbsRegimesOccur :=
  Consensus.EpbsGoldilocks.Correct.regimes_occur

/-- Goldilocks with dynasties is correct. -/
theorem Consensus.Goldilocks.dynastyCorrect :
    Consensus.Goldilocks.DynastyRule.GoldilocksDynastyCorrect :=
  Consensus.Goldilocks.DynastyRule.goldilocksDynastyCorrect

/-- ePBS Goldilocks with dynasties is correct. -/
theorem Consensus.EpbsGoldilocks.dynastyCorrect :
    Consensus.EpbsGoldilocks.EpbsDynastyCorrect :=
  Consensus.EpbsGoldilocks.epbsDynastyCorrect

/-- Goldilocks meets the obligations: the concrete obligations endpoint. -/
theorem Consensus.Goldilocks.meetsObligations : Consensus.Goldilocks.MeetsObligations :=
  Consensus.Goldilocks.Growing.meets_obligations

end

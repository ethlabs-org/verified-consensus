module
public import ConsensusLean.Milestones.Review
public import ConsensusLean.Main
public import ConsensusLean.Lemmas.Model.Alone
public import ConsensusLean.Proofs.RegimesRealizable.Main
public import ConsensusLean.Proofs.Faithful.Main
public import ConsensusLean.Instances.EpbsGoldilocks.DynastyCorrect
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
public import ConsensusLean.Instances.Goldilocks.DynastyRule.Dynamic
public import ConsensusLean.Instances.Goldilocks.Statements.Correct
public import ConsensusLeanLayers.Slots.Certified
public import ConsensusLeanLayers.Slots.CertifiedDynamic
public import ConsensusLeanLayers.Slots.CertifiedOccurs

@[expose] public section

/-! # Proofs of the Challenge statements

Six of the seven statements of `Challenge.lean` come from the layered model (`layers/DESIGN.md`):
the headlines of Goldilocks and of ePBS, their regimes, and the headlines of both protocols while
the validator set changes. `CutShort` comes from the library. Each statement of
`ConsensusLean/Milestones/Review.lean` is proved by the existing theorem whose type it is, so the
kernel checks the statement against that theorem's type; these are not comparator roots. This module
is the comparator's solution module (`comparator.json`). The Goldilocks milestones are proved
lemmas, pinned by `ConsensusLeanTest/MilestoneAxioms.lean` (`docs/decisions.md` §"Trusted surface
and Challenge scope"). -/

namespace Consensus.Review

theorem obligationsSufficient : ObligationsSufficient := @Consensus.Shape.ShapeObligations.correct

theorem regimesRealizable : RegimesRealizable := @Consensus.Shape.regimes_realizable

theorem logFaithful : LogFaithful := @Consensus.Model.sysOf_log_faithful

theorem heldIffServed : HeldIffServed := @Consensus.Model.Run.held_iff_served

end Consensus.Review

/-! ## The certified theorems

`Consensus.cutShort` (`Lemmas/Model/Alone`) already has the name that `Challenge.lean` gives it. -/

/-- Goldilocks is correct. -/
theorem Consensus.Goldilocks.goldilocksCorrect : Consensus.Goldilocks.GoldilocksCorrect :=
  Consensus.Layers.Slots.goldilocksCorrect

/-- ePBS Goldilocks is correct. -/
theorem Consensus.EpbsGoldilocks.epbsCorrect : Consensus.EpbsGoldilocks.EpbsCorrect :=
  Consensus.Layers.Slots.epbsCorrect

/-- The regimes of Goldilocks occur. -/
theorem Consensus.Goldilocks.regimesOccur : Consensus.Goldilocks.GoldilocksRegimesOccur :=
  Consensus.Layers.Slots.goldilocksRegimesOccur

/-- The regimes of ePBS Goldilocks occur. -/
theorem Consensus.EpbsGoldilocks.regimesOccur : Consensus.EpbsGoldilocks.EpbsRegimesOccur :=
  Consensus.Layers.Slots.epbsRegimesOccur

/-- Goldilocks is correct while its validator set changes. -/
theorem Consensus.Goldilocks.goldilocksDynamicCorrect :
    Consensus.Goldilocks.GoldilocksDynamicCorrect :=
  Consensus.Layers.Slots.goldilocksDynamicCorrect

/-- ePBS Goldilocks is correct while its validator set changes. -/
theorem Consensus.EpbsGoldilocks.epbsDynamicCorrect :
    Consensus.EpbsGoldilocks.EpbsDynamicCorrect :=
  Consensus.Layers.Slots.epbsDynamicCorrect

end

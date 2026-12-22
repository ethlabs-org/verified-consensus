module
public import ConsensusLean.Instances.Goldilocks.DynastyRule.Headline
public import ConsensusLean.Instances.EpbsGoldilocks.DynastyHost

@[expose] public section

/-! # What is certified (non-default library; never built by `lake build`)

Goldilocks and ePBS Goldilocks are correct with a fixed validator set, the regimes they are judged
under occur, and both stay correct while the validator set changes. A reader who only wants the fixed
set reads the first two statements. `lake comparator` checks that `Solution` proves exactly these. -/

theorem Consensus.Goldilocks.goldilocksCorrect : Consensus.Goldilocks.GoldilocksCorrect := sorry
theorem Consensus.EpbsGoldilocks.epbsCorrect : Consensus.EpbsGoldilocks.EpbsCorrect := sorry

theorem Consensus.Goldilocks.regimesOccur : Consensus.Goldilocks.GoldilocksRegimesOccur := sorry
theorem Consensus.EpbsGoldilocks.regimesOccur : Consensus.EpbsGoldilocks.EpbsRegimesOccur := sorry

theorem Consensus.Goldilocks.dynastyCorrect :
    Consensus.Goldilocks.DynastyRule.GoldilocksDynastyCorrect := sorry
theorem Consensus.EpbsGoldilocks.dynastyCorrect : Consensus.EpbsGoldilocks.EpbsDynastyCorrect := sorry

end

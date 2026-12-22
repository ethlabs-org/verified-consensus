module
public import ConsensusLean.Instances.Goldilocks.DynastyRule.Headline
public import ConsensusLean.Instances.EpbsGoldilocks.DynastyHost

@[expose] public section

/-! Negative fixture for check.sh step 9 (challenge_ok; never built): one statement
has no theorem. -/

theorem Consensus.Goldilocks.goldilocksCorrect :
    Consensus.Goldilocks.GoldilocksCorrect := sorry
theorem Consensus.EpbsGoldilocks.epbsCorrect :
    Consensus.EpbsGoldilocks.EpbsCorrect := sorry
theorem Consensus.Goldilocks.regimesOccur :
    Consensus.Goldilocks.GoldilocksRegimesOccur := sorry
theorem Consensus.EpbsGoldilocks.regimesOccur :
    Consensus.EpbsGoldilocks.EpbsRegimesOccur := sorry
theorem Consensus.cutShort :
    Consensus.CutShort := sorry
theorem Consensus.Goldilocks.dynastyCorrect :
    Consensus.Goldilocks.DynastyRule.GoldilocksDynastyCorrect := sorry
theorem Consensus.EpbsGoldilocks.dynastyCorrect :
    Consensus.EpbsGoldilocks.EpbsDynastyCorrect := sorry

end

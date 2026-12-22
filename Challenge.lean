module
public import ConsensusLean.Instances.Goldilocks.DynastyRule.Headline
public import ConsensusLean.Instances.EpbsGoldilocks.DynastyHost

@[expose] public section

/-! # What is certified (non-default library; never built by `lake build`)

`lake comparator` checks that `Solution` proves exactly these statements. -/

/-! ## Goldilocks and ePBS Goldilocks are correct, with a fixed validator set -/

theorem Consensus.Goldilocks.goldilocksCorrect : Consensus.Goldilocks.GoldilocksCorrect := sorry
theorem Consensus.EpbsGoldilocks.epbsCorrect : Consensus.EpbsGoldilocks.EpbsCorrect := sorry

/-! ## The assumptions can be met, and a failure lifts nothing before it -/

theorem Consensus.Goldilocks.regimesOccur : Consensus.Goldilocks.GoldilocksRegimesOccur := sorry
theorem Consensus.EpbsGoldilocks.regimesOccur : Consensus.EpbsGoldilocks.EpbsRegimesOccur := sorry
theorem Consensus.cutShort : Consensus.CutShort := sorry

/-! ## Both stay correct while the validator set changes -/

theorem Consensus.Goldilocks.dynastyCorrect :
    Consensus.Goldilocks.DynastyRule.GoldilocksDynastyCorrect := sorry
theorem Consensus.EpbsGoldilocks.dynastyCorrect :
    Consensus.EpbsGoldilocks.EpbsDynastyCorrect := sorry

/-! ## Supplement: the blocks of Goldilocks -/

theorem Consensus.Goldilocks.meetsObligations : Consensus.Goldilocks.MeetsObligations := sorry

end

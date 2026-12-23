module
public import ConsensusLean.Instances.Goldilocks.Statements.Obligations
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
public import ConsensusLean.Instances.Goldilocks.DynastyRule.Dynamic
public import ConsensusLean.Instances.EpbsGoldilocks.DynastyCorrect

@[expose] public section

/-! Negative fixture for check.sh step 9 (challenge_ok; never built): a declaration
between two comments on one line. -/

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
theorem Consensus.Goldilocks.meetsObligations :
    Consensus.Goldilocks.MeetsObligations := sorry
theorem Consensus.Goldilocks.goldilocksDynamicCorrect :
    Consensus.Goldilocks.GoldilocksDynamicCorrect := sorry
theorem Consensus.EpbsGoldilocks.epbsDynamicCorrect :
    Consensus.EpbsGoldilocks.EpbsDynamicCorrect := sorry
/- a -/ axiom Consensus.hidden : False /- b -/

end

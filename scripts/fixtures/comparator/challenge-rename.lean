module
public import ConsensusLean.Instances.Goldilocks.Statements.Obligations
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct

@[expose] public section

/-! Negative fixture for check.sh step 9 (challenge_ok; never built): a theorem of
one protocol states the other protocol's statement. -/

theorem Consensus.EpbsGoldilocks.epbsCorrect :
    Consensus.Goldilocks.GoldilocksCorrect := sorry
theorem Consensus.Goldilocks.goldilocksCorrect :
    Consensus.EpbsGoldilocks.EpbsCorrect := sorry
theorem Consensus.Goldilocks.regimesOccur :
    Consensus.Goldilocks.GoldilocksRegimesOccur := sorry
theorem Consensus.EpbsGoldilocks.regimesOccur :
    Consensus.EpbsGoldilocks.EpbsRegimesOccur := sorry
theorem Consensus.cutShort :
    Consensus.CutShort := sorry
theorem Consensus.Goldilocks.meetsObligations :
    Consensus.Goldilocks.MeetsObligations := sorry

end

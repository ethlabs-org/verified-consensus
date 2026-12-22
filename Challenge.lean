module
public import ConsensusLean.Statements.Review
public import ConsensusLean.Instances.Goldilocks.Statements.Obligations
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct

@[expose] public section

/-! # Comparator challenge (non-default library; never built by `lake build`)

The five review statements of `ConsensusLean/Statements/Review.lean`, the three Goldilocks
statements, the obligations endpoint and its headline forms (`MeetsObligations`,
`GoldilocksCorrect`, `GoldilocksCorrectWithExcuses`), and the ePBS Goldilocks headline
`EpbsGoldilocksCorrectAll` (`milestone_statements_modules` in `scripts/boundaries.toml`), with
`sorry` proofs.
`lake comparator` (`comparator.json`, CI only) checks that the solution module `Solution` proves
exactly these statements, built from Spec alone, under `propext`, `Quot.sound` and
`Classical.choice`. The other Goldilocks and ePBS milestones are proved lemmas, not certified here
(`docs/decisions.md` §"Trusted surface and Challenge scope"). -/

theorem Consensus.Review.obligationsSufficient : Consensus.Review.ObligationsSufficient := sorry
theorem Consensus.Review.regimesRealizable : Consensus.Review.RegimesRealizable := sorry
theorem Consensus.Review.logFaithful : Consensus.Review.LogFaithful := sorry
theorem Consensus.Review.heldIffServed : Consensus.Review.HeldIffServed := sorry
theorem Consensus.Review.obligationsSufficientOn : Consensus.Review.ObligationsSufficientOn := sorry
theorem Consensus.Goldilocks.meetsObligations : Consensus.Goldilocks.MeetsObligations := sorry
theorem Consensus.Goldilocks.goldilocksCorrect : Consensus.Goldilocks.GoldilocksCorrect := sorry

/-- For every setup that counts FG quorums with the stock rule and every assumption set, on every run
that respects the schedule and sleep rules: the whole property table of that run, or a signature
forgery, a delivered object that contains a signed object, other than a head vote, whose signer was
not selected for its role, or an inadmissible selection. The check of a head vote's membership proof
is assumed reliable. A hash collision excuses only the rows that name it. The selection covers every
role, slots beyond the horizon included, and is fixed before execution; its failure need not be
observed. That the regimes occur is part of `goldilocksCorrect`, not of this statement. -/
theorem Consensus.Goldilocks.goldilocksCorrectWithExcuses : Consensus.Goldilocks.GoldilocksCorrectWithExcuses := sorry

/-- For every parameter set `ep`: optimal fault-tolerance fractions; on every valid run, at any
timeout, the rows of the property table that assume no regime; and, if `3 * ep.fgSlots ≤
ep.timeout`, the direct ePBS family is `Correct` with no restriction of its valid runs, its
regimes occur, and every run that respects the schedule and sleep rules meets the table or names a
failed binding. `2 ≤ ep.fgSlots` is the standing bound of every `EpbsParams`. -/
theorem Consensus.EpbsGoldilocks.epbsGoldilocksCorrectAll : Consensus.EpbsGoldilocks.EpbsGoldilocksCorrectAll := sorry

end

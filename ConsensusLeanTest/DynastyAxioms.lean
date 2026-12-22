module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Endpoint.Headlines
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Realizable.Targets

@[expose] public section

/-! # Proved dynasty theorems (not certified)

The axiom pins of the dynasty headlines and of their premise realizability, whose statements are
the protected `Instances/Goldilocks/Dynasty/Statements`. None is a Challenge statement
(`docs/decisions.md` §"Trusted surface and Challenge scope"). check.sh step 3b gates their closure
(no unfinished proof, no other axiom), and the pins below fail on a new axiom.

A change that deletes the separate dynasty proofs (`Lemmas/Dynasty`) must, in the same change,
replace these four pins with pins of the dynasty theorem that takes their place. This file must not
be deleted without that replacement. -/

-- `#guard_msgs in #print axioms` puts the command off column 0; the pinned messages are longer
-- than 100 columns.
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-- info: 'Consensus.Goldilocks.Dynasty.dynamic_meets_obligations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Goldilocks.Dynasty.dynamic_meets_obligations

/-- info: 'Consensus.Goldilocks.Dynasty.dynamic_goldilocks_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Goldilocks.Dynasty.dynamic_goldilocks_correct

/--
info: 'Consensus.Goldilocks.Dynasty.dynamic_goldilocks_correct_with_excuses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Consensus.Goldilocks.Dynasty.dynamic_goldilocks_correct_with_excuses

/-- info: 'Consensus.Goldilocks.Dynasty.dynamic_premises_realizable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Goldilocks.Dynasty.dynamic_premises_realizable

end

# Which Goldilocks rules the proof uses

An experiment, not for landing: this commit weakens fifteen protocol rules at once and keeps the certified statements
unchanged. `goldilocks_correct`, `goldilocksDynamicCorrect` and `regimes_occur` still build and use only the three
standard axioms.

- The source changes of this commit are the joint experiment. Four intermediate lemmas that these theorems do not use
  no longer hold or were not repaired; three of them are closed with `sorry` (`admission_slots`, `source_age`,
  `opponents_subset_of_merged`), and the fourth, that the confirmed block is at or below the head, is weakened in its statement.
- `patches/` has one patch per weakened rule, against the parent of this commit; they are not applied here.
- `results.md` counts, per patch, the proofs that the kernel rejects when only that definition changes, and the proof
  scripts of those modules that fail against it. A failed script does not mean that the guarantee is false.
- `muts.py` lists the rules; `python3 gen.py <file>` writes a Lean file with a weakened copy of each definition and the
  recheck, run with `MUTS=<ids> OUT=<dir> lake lean <file>` on the parent commit. `paths.lean.in` prints the chain of
  lemmas from `goldilocks_correct` to a given lemma (`TARGETS=<names>`).

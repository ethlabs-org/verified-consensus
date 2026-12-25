# Which ePBS rules the proof uses

An experiment, not for landing: this commit weakens 29 rules of ePBS at once and keeps every statement file unchanged.
`EpbsCorrect`, `EpbsRegimesOccur` and `EpbsDynamicCorrect` still build and use only the three standard axioms.

- The source changes of this commit are the joint experiment. About twenty
  lemmas that these theorems do not need were deleted, half of them the lemmas behind `optimisticBeacon` with that theorem,
  because the experiment switches optimistic confirmation off. About thirty intermediate lemmas are restated for the
  weakened definitions; no statement file changes. There is no `sorry`.
  Modules outside the import closure of the three theorems, among them the payload inclusion results, were not adapted.
- `patches/` has one patch per weakened rule, 131 in all, against the parent of this commit; they are not applied here.
  A patch that also changes proof files is a repaired proof.
- `results.md` gives, per patch, the outcome, the number of proofs that the kernel rejects when only that definition
  changes, and the number of proof scripts of those modules that fail against it. A failed script does not mean that the
  guarantee is false. The recheck misses users of equation lemmas such as `chooseStatus.eq_1`; only the joint build finds
  them.
- `proofs/LockPayload.lean` proves that a FULL lock always has its payload, so the payload test of `AC.live` never moves a
  lock (`run_live_eq`). It compiles against the parent commit, and against patch `lockNoEnvelope`; it is not in a library.
- `muts.py` lists the rules; `python3 gen.py <file>` writes a Lean file with a weakened copy of each definition and the
  recheck, run with `MUTS=<ids> OUT=<dir> lake lean <file>` on the parent commit. `paths.lean.in` prints the chain of
  lemmas from `correct_all` to a given lemma (`TARGETS=<names>`).

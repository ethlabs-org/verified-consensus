# Rule-change cost of the ePBS proofs (not for landing)

How many library proofs break when one ePBS rule changes, counted on `fa8e900117`.

- `measure.sh after`: builds the base, then checks out one changed commit at a time and runs the census. Set `PK` to an
  unpacked `.lake/packages` directory, which stays read-only (`bwrap`), and `RUN_DIR` and `JOB_SCRATCH` to two directories on
  a disk with 291 GiB free, or lower the limits in the script. The paths come from the environment here; the counts were made
  with the same script and fixed paths.
- `commits.txt`: the base and the changed commits. They are parents of this commit, so they stay available.
- `census.py`: builds the library, replaces the proof of each failing declaration by `sorry`, and builds again until it
  passes. A file breaks if at least one of its proofs was replaced. Statements are never changed.
- `patches/`: the rule changes, each a diff against `fa8e900117`. `payload` undoes the payload availability rule, `own` the
  recording of own objects with their parts, `tie` lets FULL win a tie at the next slot without the payload committee, and
  `vote` splits the first test of the voting function in two with the same meaning. `payload` and `own` also adapt four
  interface files by hand (CallFields, CallLogFold, EventInd, LocalStep).
- `results/`: per rule, the replaced proofs (`sorried.tsv`), the first error of each (`first-errors.txt`) and `summary.txt`.

| Rule | Files that break | Proofs | Files to edit |
|---|---|---|---|
| payload | 27 | 44 | 29 |
| own | 21 | 28 | 23 |
| tie | 4 | 4 | 4 |
| vote | 54 | 66 | 54 |

"Files to edit" adds the interface files adapted by hand. Tests are not counted, and no broken proof was repaired.
A replaced proof keeps its statement, also when the changed rule makes the statement false.

## After the shared lemma for receiving a message

The same count for `payload` on a later commit, in which twelve proofs use one lemma about `receive` instead of opening it:
`measure.sh recv payload`. The change also adapts that lemma (`receive_eq` in CallFields) by hand to the older rule.

| Rule | Files that break | Proofs | Files to edit |
|---|---|---|---|
| payload | 23 | 36 | 25 |

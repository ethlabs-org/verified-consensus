# Moving the finality-gadget proofs into one folder

These scripts produce the commit "Put the shared finality-gadget proofs into one folder" on any base. They are not
part of the library: this branch only keeps them. Do not land this folder.

The move changes no proof and no statement. It turns 67 files into 32 under `ProtocolBlocks/Lemmas/FG`, `Frame.lean`
and two files of `Arithmetic`, and rewrites imports, layers, roots and paths in comments. It must land alone and last:
it touches about 490 files.

## Run it again

1. Copy this folder out of the repository, for example to `/srv/runs/<user>/verified-consensus/fg-move`.
2. In your own clean worktree, check out the new base on a new branch.
3. `fg-move/run.sh <worktree> <data directory> all`. It needs about 14 GB of memory and has three steps, which can also
   be run one by one:
   - `prepare` builds the base, lists which declaration uses which, and dumps every constant (12 minutes when the base is already built).
   - `move` rewrites the files (1 minute) and checks the import boundaries.
   - `compare` builds the result with `--wfail --iofail` and compares every constant with the base (11 minutes).
4. Commit with `message.txt`, after checking its numbers against the output.

`move.py` deletes the old files, so repeat a run from a clean checkout. `prepare` need not run again unless the base changed.

## What to look for in the output

- `TEXT not found` in `move.log`: a sentence in a document or comment that `move.py` rewrites has changed. Update the
  pair in the list `TEXT` of `move.py`, or edit the text by hand.
- `SKIP` in `move.log`: a file would need a later part. This is harmless if the build passes.
- An error in the build about an unknown name: a file needs one more import.
- `diff.log` lists the declarations that moved, and `FAIL` for each difference. Exactly these four are expected, all with
  "copy added" or "copy removed": `FGParams.mk.congr_simp`, `QuorumStep.heightEvents.congr_simp`, `Record.run.eq_def` and
  `Trace.state.eq_def`. Lean generates such lemmas in each file that needs them. Because of them `run.sh` ends with exit
  code 1. Any other `FAIL`, above all in a type or a value, is a real difference.
- A new finality-gadget file in the old folders must be added to `LAYOUT` in `layout_table.py`; otherwise it stays
  where it is.

## Files

| File | What it does |
|---|---|
| `run.sh` | the three steps |
| `layout_table.py` | which old files make which new file, the introductions, and the lemmas that go to another part |
| `move.py` | rewrites the files, imports, `boundaries.toml`, `rule-contracts.toml` and documents |
| `uses.lean` | lists the constants that each declaration uses |
| `names.py`, `norm.py` | prepare the dumps for `scripts/const-diff.py` |
| `message.txt` | the commit message |

## Last run

On b5111259 (branch `work/fradamt/fg-base-2`): d2494797, the commit "Prove small facts once that Goldilocks had proved
again" (fe111372), the two commits of `tests-proposal-1` and the two of `comments-3`. The result is the branch
`work/fradamt/fg-layout-8`. The library, the tests and `Solution` build; 23,789 constants compared, only the four
expected copies differ; the import boundaries pass. The witness library and GitHub CI were not run.

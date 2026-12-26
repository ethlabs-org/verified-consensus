# The common test for the layered model

Several structures are built for the same small slice and compared here. This file fixes the slice, the
extensions and the measurements, so that the numbers can be compared. How the levels are organized is
free, and is what the test is about.

**What matters, in this order:** a feature or a level can be added without editing the others; a level can
be made by combining features; a reader of a level sees nothing from a more detailed one; proofs are
reused; rebuilds are short. Fewer lines are good only if a consensus researcher can still read the text.

## Ground rules

- Work in `ConsensusLeanTest/Layers/<YourName>/`, on your own branch from `work/layers`.
- No `sorry`, and no axioms beyond `propext`, `Classical.choice`, `Quot.sound`. `lake build --wfail` of
  your modules and `python3 -I scripts/check-boundaries.py` pass.
- Do not weaken a claim to make it provable. If one below is false or cannot be stated, say so and give a
  counterexample or the reason. That counts as a good answer.
- Every level has an example run with an outage, so that its claims are not empty. An example may be shared
  by levels if a theorem carries it over.
- One commit per step, with the subject starting `base:`, `node:`, `E1:` and so on. Repairs to earlier
  levels belong in the commit of the extension that needs them. If you change the design later, redo the
  extensions on top, so that the measured commits show the final design. Do not prepare the base for an
  extension by building it in unused: if you do prepare, say what, and count it.
- Record your levels in `layers/levels.toml`.

## The slice

**Base level.** The available chain of `ConsensusLeanTest/Refinement/Paper.lean`: `Run`, its rules, `Good`,
`Outage`, and the claims `Safe`, `Live` and `Survives`. Finality is not part of the slice. Your text may
look different. To show that it says the same, prove `anchor`: from your theorems, for every
`r : Paper.Run V B` with `r.Follows k`, the original `r.Safe k`, `r.Live k` and `r.Survives k`, without
using `PaperProof` for the claims (its lemmas may be copied or moved).

**Node level**, with more detail below it. Here `seen`, `result` and the locks are no longer given:

- A node has a *state*: the votes it holds for the current and the last slot with their arrival delays, the
  results it kept, and a list of locks, each a block with its slot. Old results and expired locks are
  dropped.
- *Step functions* change the state: a vote arrives; the slot's result is computed after 6 delays, kept,
  and a lock written if the last `k` results allow it; expired locks are dropped. The vote and the proposal
  are computed from the state.
- The *network* is a record of who gets which message after how many delays. A node sends its own vote, and
  forwards each vote when it first receives it. In a good slot, what an awake node sends reaches every
  awake node within one delay. In an outage nothing is assumed.
- Prove that every run of the node level gives a run of the base level, with good slots and outages carried
  over, and conclude the three claims in terms of node states.

## The extensions

For each one, the claims to prove are given. "All three" means `Safe`, `Live` and `Survives`.

| Step | Extension | To prove |
| --- | --- | --- |
| **E1** | **Fast locks.** A committee is given for each slot, and all who may vote are in it. After slot `j`, a node writes a fast lock on the highest block below its result that at least half of the committee supports, unless the block conflicts with a lock (slow or fast) that the node still holds in slot `j + 1`, that is, one that binds a vote in slot `j + 1` or later. The fast lock binds votes in slots `j + 2` to `j + c`, with `2 ≤ c ≤ k` | A node always has a head. `Safe` for `g = 0`, `Live` for `g = 0`. `Survives`, assuming that in every slot the others are fewer than half of the committee. For recovery (`g > 0`): prove a bound, or give a counterexample |
| **E2** | **Weights.** In each slot every validator has a weight, the same at all nodes. All counts are by weight | All three |
| **E3** | **Another lock lifetime.** A slow lock still needs `k` results in a row, but binds votes in slots `j + 2` to `j + l`, with `2 ≤ l ≤ k` | All three, with `l` in place of `k` where the lifetime matters. An outage may then last until slot `e ≤ m + l` |
| **E4** | **Two proposers.** A slot can have up to two honest proposers, and a node can receive both proposals. It uses the votes listed in a proposal only if it received exactly one. It votes for a received proposal that sits on its head, and for its head if there is none. If both do, either choice is allowed | `Safe` and `Survives` as before. `Live` for slots with one proposer |
| **E5** | **Combine.** A level with fast locks and weights, made from E1 and E2. "Half of the committee" is by weight | As for E1 |
| **E6** | **Take out.** Make the level with E1 to E4 together. Then remove E1 from it, in a second commit | The claims of the combination, before and after |
| **E7** | **Carry down.** The node level with weights and the lifetime `l` | As for the node level |

**Two more extensions are not announced.** They come when E1 to E4 are done, and must be built on the
finished design. Report how much of the design had to change for them.

## What to measure

Use `layers/measure.py`, and report for each step:

1. **Reading:** `read`. The code lines and files that a reader of each level reads, and leaks. The base
   level must not grow by a single line through E1 to E7.
2. **Change:** `cost`. New files and lines, and edits to existing files. Edits are the real price of a
   poor fit. Split them into text and proof.
3. **Breakage:** how many existing proofs, in levels other than the new one, had to be edited, and why.
4. **Rebuild:** `rebuild`, on your own modules. Use one machine with nothing else running, twice, and give
   the better time. Also: how many of your modules depend on the file you had to touch.
5. **Making a level:** for E5 and E6, the lines written by hand for the combination.
6. **Dead ends:** what you tried and dropped, and why.

Then say in at most ten sentences what the structure is, how a new feature is added, which kinds of features
will not fit, and what its weakest point is.

## What to compare against

Numbers for today's library, at `47acfd1f`, and for the paper level, at `5d9afcb0`:

| Measure | Today's Goldilocks | Paper level (available chain only) |
| --- | --- | --- |
| Text to read | 5,580 lines in 50 files; 2,622 without comments and blank lines | 193 lines in 1 file |
| Proofs | 949 files | 449 lines |
| Lock lifetimes for fast locks (the closest to E1 and E3 together) | 29 commits, 97 files, +7,840 −6,144 lines | |
| A separate increment for ePBS fast locks (a small lock change) | 12 files, +76 −47 | |
| Finality from deep blocks (an added feature) | 47 files, +3,634 −600 in its main commit | |
| Any quorum rule in the Goldilocks proofs (a new setting) | 294 files, +4,314 −13,470 in the largest of its commits, deletions of duplicates included | |
| Weights (E2), not done | 346 Goldilocks files name a count | |
| Two proposers (E4), not done | 592 Goldilocks files name the proposer | |
| Modules that depend on the lock rules (`Spec/AC/Locks.lean`) | 1,459 of 1,766 | |

The commit figures come from the history of `main`. They include renames and clean-up, so they show the
order of magnitude and no more. The file counts for weights and proposers are text searches, and so upper
bounds.

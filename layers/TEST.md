# The common test for the layered model: design phase

Three structures are designed for the same task and compared here. This phase settles the **definitions and
statements** of the generic layer and of the protocol layer. Proofs are ported or written only after that. This
file fixes the task, the extensions and the measurements. The structure is free, and is what is being tested.

**What matters, in this order:** a feature or a level can be added without editing the others; a level can be made
by combining features; a reader of a level sees nothing from a more detailed one; proofs written against an
interface serve every protocol that meets it; rebuilds are short. Fewer lines are good only if a consensus
researcher can still read the text.

## Ground rules

- Work in `ConsensusLeanTest/Layers/<YourName>/`, on your own branch, with this commit merged in. Earlier code may
  stay in the history, but the measured text is the text of this phase.
- **Everything builds.** `lake build --wfail` of your modules and `python3 -I scripts/check-boundaries.py` pass.
- **No `sorry`.** What still has to be proved is an *obligation*: a named `def … : Prop` in a module that holds
  only obligations, listed under `obligations` in `layers/levels.toml`.
- **Glue is proved.** A theorem `obligations → claims` shows that the split into obligations is enough. If a glue
  proof would exceed about 150 lines, stop, and sketch the rest in at most ten sentences: that is a finding too.
- Do not port proofs. A small proof or counterexample that decides a design choice is welcome; say what it decided.
- Do not weaken a claim to make it fit. If something below is false or cannot be stated, say so and why.
- One commit per part and per extension, with the subject starting `A:`, `B:`, `E1:` and so on. If the design
  changes later, redo the extensions on top, so that the measured commits show the final design. Do not prepare
  for an extension unused; if you do prepare, say what, and count it.

## Part A. The generic layer

It says what a correct protocol for Ethereum is, and nothing about how a protocol achieves it: no locks, justified
checkpoints, vote rules, or number of phases.

**Start from today's** (`ConsensusLean/Spec`, 2,274 lines) and state for each part whether you keep, change or
drop it. These properties of today's layer must survive, or their loss must be argued:

- The claims are about ledgers that users read, on every run of an execution model with restarts, growing faults
  and an adversarial network. A protocol cannot redefine its own claims.
- Up to three outputs (available, stable, final), any of which may be missing.
- Honest code sees only its own state, messages and public parameters.
- Cryptographic failures are named where they matter, and assumptions are shown to be satisfiable (`Occurs`).
- One statement serves Goldilocks and ePBS Goldilocks.

**Settle these candidates for leaks.** For each: is it part of the problem, part of a family of protocols, or a
mistake? Say where it goes.

1. `Correct` takes `Leaders`: a slot grid and a proposer role. Liveness is stated by patterns of honest leaders.
2. `committee`, `βK` and `committeeAhead`: a watched committee inside the regimes.
3. `slow` and `slowDelay`: messages that a protocol marks as allowed to be late.
4. The outage numbers `lag`, `budget`, `η`, `recovery`, and one `Params` record for all protocols.
5. The validator set: a fixed finite type here, with a second set of definitions in `Spec/Dynamic`.
6. The execution model as a whole. A paper-level protocol has no messages, clocks or keys. Is there a statement of
   the problem that both a paper-level protocol and today's `Protocol` can meet, or are there two, linked by a
   theorem? A claim about ledgers must not become weaker for today's model.

**Test for neutrality.** Write these two protocols against your generic layer, definitions and claims only:

- **N1.** A protocol with rounds and rotating leaders, two thirds quorums, a final output only, no slots and no
  proposer per slot known in advance to the statement (Tendermint, Simplex or Streamlet; your choice).
- **N2.** A longest-chain protocol with an available output only, in which a slot can have no proposer, one or
  several, and a block is confirmed at a depth. Safety may assume a named condition on the run.

If one needs an edit of the generic layer, that is a leak. Make the edit, and report it.

## Part B. The protocol layer

It holds families of protocols, each given by an interface, so that a proof is written once for the family. Then
define these members. Each needs its text, its claims, its obligations and the glue.

- **G1. Goldilocks at paper level:** the available chain of `ConsensusLeanTest/Refinement/Paper.lean` with its
  claims `Safe`, `Live` and `Survives`. The text may look different. State the anchor: how your claims give the
  original ones for every `Paper.Run`, and prove it if it is short.
- **G2. Goldilocks at node level:** nodes with a state, messages and step functions. A node holds the votes of the
  current and the last slot with their arrival delays, the results it kept, and a list of locks, each a block with
  its slot; old results and expired locks are dropped. The network says who gets which message after how many
  delays: within one delay in a good slot, anything in an outage. State the link from G2 to G1.
- **G3. Finality** (quorums, justified and finalized blocks) as something added to G1, with its accountable safety
  claim. It must not change the text that a reader of G1 without finality reads.
- **G4. ePBS:** enough to show that it fits. The payload of a block may be missing, and a block says whether it
  builds on its parent's payload.
- **G5. A changing validator set:** enough to show that it fits, on the finality part: the quorum for a vote
  depends on the chain being voted on. A reader of a fixed set must not meet it.
- **G6. Today's certified model.** No Lean needed. Name the definitions of `ConsensusLean/Instances/Goldilocks`
  that would become a member of your family as they are, those that would change, and the certified statements that
  would keep their exact text.

## Part C. The extensions

For each one: write the changed or added **text**, **claims** and **obligations**, prove the glue, and record what
happens to the obligations that existed before.

| Step | Extension | Claims |
| --- | --- | --- |
| **E1** | **Fast locks** (at G1). A committee is given for each slot, and all who may vote are in it. After slot `j`, a node writes a fast lock on the highest block below its result that at least half of the committee supports, unless the block conflicts with a lock (slow or fast) that the node still holds in slot `j + 1`, that is, one that binds a vote in slot `j + 1` or later. The fast lock binds votes in slots `j + 2` to `j + c`, with `2 ≤ c ≤ k` | A head always exists. `Safe` and `Live` for `g = 0`. `Survives`, if in every slot the others are fewer than half of the committee |
| **E2** | **Weights.** In each slot every validator has a weight, the same at all nodes. All counts are by weight | All three |
| **E3** | **Another lock lifetime.** A slow lock still needs `k` results in a row, but binds votes in slots `j + 2` to `j + l`, with `2 ≤ l ≤ k` | All three, with `l` for `k` where the lifetime matters. An outage may then last until slot `e ≤ m + l` |
| **E4** | **Two proposers.** A slot can have up to two honest proposers, and a node can receive both proposals. It uses the votes listed in a proposal only if it received exactly one. It votes for a received proposal that sits on its head, and for its head if there is none. If both do, either choice is allowed | `Safe` and `Survives`. `Live` for slots with one proposer |
| **E5** | **Combine.** A level with fast locks and weights, made from E1 and E2. "Half of the committee" is by weight | As for E1 |
| **E6** | **Take out.** The level with E1 to E4 together. Then remove E1 from it, in a second commit | Those of the combination, before and after |
| **E7** | **Carry down.** G2 with weights and the lifetime `l` | As for G2 |

**Two more extensions are not announced.** They come when E1 to E7 are designed. Report how much of the design has
to change for them.

**Sort every earlier obligation**, for each extension, into one of these:

- *same*: the extension does not touch it, and its future proof is not touched either;
- *general*: it was already stated for a setting that covers the extension. Say for which earlier step you made it
  general, and what that costs a reader and a prover of the simple level;
- *again*: the same claim, but the proof has to be redone for the new rule;
- *new*.

Be strict: an obligation that quantifies over features moves the work into its proof and does not save it. For
*general* and *again*, give the reason in one sentence that names the step of the argument. The proofs at paper
level (`PaperProof.lean`) and of today's model (`ConsensusLean/Instances`, `docs/goldilocks-mapping.md`) are the evidence.

## Part D. Two rules of today's Goldilocks, and the way to it

This part comes after the two unannounced extensions. The simple levels must one day be connected to the certified
model (`ConsensusLean/Instances/Goldilocks`), and two of its rules fit none of the first designs. Work as in Part C:
text, claims, obligations and glue, one commit each, edits counted. Proofs are welcome only where they settle whether
a claim holds. A reader of G1 must not meet any of it.

- **D1. Finality and the chain limit each other.** Today each call of the available chain reads a frame
  (`Spec/Frame.lean`): the finalized block, the accepted blocks above it, and the blocks on which a head may stop.
  Add to G3: a node has, in each slot, a finalized block and a set of allowed blocks, which finality determines and
  which can differ between nodes. Results lie at or above the finalized block. The head is an allowed block. A lock
  moves back to its highest ancestor that is allowed or is not above the finalized block. In the other direction,
  finality votes for blocks that the chain gives it, as in G3.
  *Claims:* those of G3. Name what the chain needs of the allowed blocks, such as "a block that all voters vote for
  stays allowed", as laws; and say which of these laws follow from the rules of finality, and which are assumptions on
  the run. Nothing may be assumed that is as strong as the claim.
- **D2. Today's count, and the walk.** For the head, a validator that voted twice counts for *every* block
  (`headScore`). For the result, it counts for none (`confirmationScore`). Two conflicting blocks can then both have a
  majority for the head, so the head is not "the highest block with a majority". It is found by a walk: start at the
  highest lock, or at the finalized block, and go to the child with the greatest score as long as that child has a
  majority, with ties broken by a fixed order (`getHead`).
  *Claims:* those of G1. Say which laws of the simple rule still hold, and whether both rules are members of one
  family.
- **D3. The way to today's model**, on paper only. Name the level that a run of today's certified Goldilocks would map
  to: which features it has, how its slots, blocks, votes, results and locks are read off `NodeState` and the engine's
  run, and which features are still missing. For each rule of that level, name the fact in `ConsensusLean/Instances`
  that would give it, or say that there is none. At most one page.

## What to report

1. **Reading:** `layers/measure.py read`: the code lines and files that a reader of the generic layer, of G1 and of
   each other level reads, and leaks. G1 must not grow through G2 to G5 and E1 to E7.
2. **Change:** `layers/measure.py cost` for each step. Edits to existing files are the real price of a poor fit.
3. **Obligations:** a table of same, general, again and new for G2 to G5 and E1 to E7.
4. **Making a level:** for E5 and E6, the lines written by hand for the combination.
5. **Rebuild:** how many of your modules depend on each file that an extension edits.
6. **Leaks:** your answers to the six candidates, and what N1 and N2 showed.
7. **Dead ends:** what you tried and dropped, and why.
8. **In at most ten sentences:** the structure, how to add a feature, which kinds of features will not fit, its
   weakest point, and which part of the coming proof work can be split between people from the start.

Send your notes on other verification projects separately and first: the idea, its source, what it would change
here, and whether to take it.

## What to compare against

Numbers for today's library, at `47acfd1f`, and for the paper level, at `5d9afcb0`:

| Measure | Today's Goldilocks | Paper level (available chain only) |
| --- | --- | --- |
| Generic layer | 2,274 lines in 17 files | none |
| Text to read, protocol included | 5,580 lines in 50 files; 2,622 without comments and blank lines | 193 lines in 1 file |
| Proofs | 949 files | 449 lines |
| Lock lifetimes for fast locks (the closest to E1 and E3 together) | 29 commits, 97 files, +7,840 −6,144 lines | |
| A separate increment for ePBS fast locks (a small lock change) | 12 files, +76 −47 | |
| Finality from deep blocks (an added feature) | 47 files, +3,634 −600 in its main commit | |
| Any quorum rule in the Goldilocks proofs (a new setting) | 294 files, +4,314 −13,470 in the largest of its commits, deletions of duplicates included | |
| Weights (E2), not done | 346 Goldilocks files name a count | |
| Two proposers (E4), not done | 592 Goldilocks files name the proposer | |
| Modules that depend on the lock rules (`Spec/AC/Locks.lean`) | 1,459 of 1,766 | |

The commit figures come from the history of `main`. They include renames and clean-up, so they show the order of
magnitude and no more. The file counts for weights and proposers are text searches, and so upper bounds.

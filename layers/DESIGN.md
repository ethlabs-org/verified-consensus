# The layered model: design

A reader takes a short, simple protocol and trusts the claims about it. More detailed versions, up to today's certified
Goldilocks, are built from it in small steps. This file fixes the structure. The code is in `layers/ConsensusLeanLayers`.

**The statements here are not certified, but the certified theorems are proved from them.** What we certify is in
`Challenge.lean`, and whoever wants to trust the protocols reads that ([`TRUST.md`](../TRUST.md)) and none of the layers. The
texts here are shorter, and a proof links them to today's protocols.

**State: the gate below is passed.** What is left is listed at the end.

**To read one proof from top to bottom,** start with the certified theorem and go down:

1. `Slots/Certified.lean` proves the certified statement from what the engine keeps.
2. `Slots/TodayRunCorrect.lean` says what the engine keeps, because the claims on paper hold for its runs ([`TODAY.md`](TODAY.md)).
3. `Combined/Today.lean` is Goldilocks on paper, a page of rules and its claims. `Paper/` is the simplest version of it.
4. `Check/All.lean` lists the claims of all levels with their proofs.

For ePBS the same files are `Slots/EpbsCorrect.lean` and `Combined/TodayEpbs.lean`. To change a rule of today's protocols, follow
[`docs/change-a-rule.md`](../docs/change-a-rule.md).

## On main

**The certified theorems stand on the layers.** `Solution` imports them, and inside `ConsensusLean` nothing does. The tests
may import them. A change of the library that breaks a layer module can break the certified proofs, so the same change
repairs it.

`scripts/check.sh` builds every layer module, also those that no certified proof uses, such as Simplex and the longest
chain. It checks their import rules and that every declaration uses only the three standard axioms. CI runs it on every pull
request and every push to main. `lake build` alone builds only the library and does not show that a layer broke: build
`ConsensusLeanLayers` too, or run `scripts/check-changed.sh`.

## Two layers

**1. The problem** (`Generic/Problem`, `Generic/Correct`). What a correct protocol for Ethereum is: guarantees over what
users see of a run. A ledger is safe, live, recovers, lasts through an outage, or is never taken back. It names no slots,
proposers, committees, votes, locks or messages. `Execution/ModelSame` proves that for today's execution model it says
what `ConsensusLean/Spec/Correct` says.

**2. Protocols, in families.** A family is a kind of protocol whose claims are proved once, from laws. It fixes something
about the protocol, and says so. The families are independent of each other:

| Family | What it fixes | Members |
| --- | --- | --- |
| Voting chain | one vote per validator and slot, a result per slot, locks | Goldilocks at paper level and all its variants, the chain of ePBS |
| Finality gadget | heights, quorums that meet | fixed or changing validator sets |
| Rounds with quorums | rounds without slots, each with a leader | Simplex (`Simplex/`) |
| Longest chain | a lottery for each slot, no votes | a longest-chain protocol (`LongestChain/`) |

**Goldilocks, Simplex and the longest chain are full members.** All three have a text, a claim in the words of the problem
layer and a proof, and `Members` states what each promises. Simplex and the longest chain stay at paper level. They are there
to keep the problem layer honest: what only suits Goldilocks cannot be said in it, because the other two could not claim it.

Today's execution model as a world (`Execution/Model`) is not part of the problem layer: it is made for protocols whose
duties have fixed times, and neither Simplex nor the longest chain fits it.

- **A change of the problem layer has to work for all three.** It may not pass by a weaker claim of one of them, by a copy
  of a generic definition for one of them, or by an exception.
- A change of a claim of any of the three is a change of a statement: read it back against the protocol before it lands.
- `layers/imports.py` checks that the problem layer imports nothing else of the project, and that Simplex and the longest
  chain import only the problem layer. `scripts/check.sh` runs it and builds all three.
- What the checks cannot see: a new guarantee in the problem layer that only Goldilocks claims, or an edit of the check itself.
  Both are visible in the diff, and a reviewer has to ask for the other two.

Optimistic confirmation, which confirms before the end of a slot, is a part of the voting chain: its locks act early and
then join the others (`layers/OPTIMISTIC.md`). A protocol that votes twice in a slot may need a family of its own. It reuses the
problem layer, the votes and the finality gadget. Nobody should bend the voting chain to hold it.

## Parts, levels and steps

- **A part** is one rule: how votes count, how a result is found, how the head is found, which locks are written, how locks
  move, what is done with proposals, which blocks finality allows. Each part has a small group of *laws*, the only facts
  about it that proofs use.
- **A level** is a list of parts and its claims. A simple level never imports a more detailed one.
- **A feature** is a new part, or a function that changes a part. A protocol with a feature is a *sibling* of the one without
  it, not a refinement: a node with a fast lock casts votes that the other protocol forbids.
- **A step** adds detail, and only a step is a refinement: paper, then nodes that sleep and restart, then nodes with
  messages, then today's engine. It is a proved map of runs that carries safety, deadlines and outages down.

## Rules of the design

1. **Locks are state that can change.** A lock rule says what a node writes after a slot, given the locks it holds and what
   it saw up to then, and for how long the lock binds. One recursive function holds locks and moves them back
   (`Chain/Held`). The time it binds may depend on older locks. The laws speak of one rule beside any others, so that
   combining rules needs no proof per pair. Coverage ("some lock stays") is a law of the whole collection.
2. **Result, head and locks are separate parts.** Proofs read results and heads only through a *reading*: the few facts
   that they need.
3. **A head is a walk**: a start, the blocks that may be crossed, the blocks where it may stop, a score with a fixed order
   among equals, and when a child may be entered. The highest block with a majority is the simple special case. What is
   filtered are the children, never the winner.
4. **What finality gives the chain** is stated as laws that name no finality: a finalized block was somebody's lock in an
   *earlier* slot; and a block that got a vote is allowed, *or lies at or below the finalized block*, as long as no lock is
   against it. Both are to be proved from the rules of finality and never assumed. The proof goes slot by slot: safety
   before slot `n` gives the limits at `n`, which give the votes and locks of `n`.
5. **That two nodes find the same head is an obligation of the combination.** With equal votes and different allowed
   blocks they can differ, so a level says what makes them agree. Equal frames may not simply be assumed.
6. **A claim says that it is not empty.** It names the ledgers that exist (`System.Serves`), and its situations occur, with
   a reader, an item that is owed, and enough time. A reader still has to check the `System` itself: that luck sees faults,
   sleep and the draw, and nothing that nodes did, and that `shown` describes the run truthfully.
7. **Recovery is claimed only with the premise it needs.** If finality limits the chain and many validators stay asleep
   after an outage, a confirmed block can be rolled back. The level says so.
8. Obligations are named propositions in their own files, and proofs import statements only. **A link between levels counts
   once it is proved.** Hand checks have missed errors.
9. G1, the simplest level, stays below about 200 lines of code, and meets no feature that it does not have.
10. **Each claim is written once.** The guarantees of a voting chain are one definition with named fields, and a level gives
    its numbers and conditions. "The same as at the paper level" in a comment must mean the same definition.
11. **Each contract exists once, about one run.** No second version for a special case beside the first. One exception: a
    special case may have its own text if it is proved to be one. The simple levels share such a text (`Plain/Text`).
12. A function that works for any rule imports no particular feature. A level's file starts by naming its features.

Three rules keep this from decaying. They are checked by hand: no statement or design file imports a proof;
the size of G1 and the features it can reach (`layers/measure.py read`); and no rule or claim whose body appears twice.

## The gate

One level, `Combined/Today`, at paper level: slow and fast locks, giving up locks, limits from finality, and today's walk
with double voters. It is written as a list of parts, and no rule restates two parts. The gate is passed when these are
**proved**:

- a head always exists, and the walk ends in an allowed block;
- safety from a good start, and survival of an outage;
- progress, from premises that a reader can judge, without assuming equal frames for ever;
- an example run that meets all rules, in which a block beyond genesis is finalized, two nodes have different frames, a
  lock moves, and a validator votes twice.

**Stop and rethink** if this needs the conclusion as an assumption, excludes such a run, or needs a stronger premise than
today's certified statement.

**The gate is passed.** `Combined/Today`, its two runs (`allAct`, `limitsAct`) and recovery are proved. The step
from the engine shows that the level leaves none of today's rules out: every clean run of today's engine, with optimistic
confirmation or without it, gives a run of the level (`engineRunsWith`, `NodesRun`, and together `Check/TodayEngine`). A
run is clean if no signature is forged, no two blocks share a hash, and the quorums are the stock ones (`Clean`).

Weights are a level of their own (`Combined/TodayWeights`), with the same weights at all nodes for each slot. Optimistic
confirmation is one too (`layers/OPTIMISTIC.md`). A node there writes optimistic locks at any moment, as today. The claims of
both are proved.

Recovery inside the limits of finality is proved from the moment when the chain is renewed (`Combined/TodayRecovery`). In a
healthy run of today's engine this moment comes in time, so the engine recovers (`EngineRecovers` in
`Slots/TodayRunRecovery`, `layers/RENEWAL.md`).

## Then

In this order:

1. What is left of the certified statement (`layers/CERTIFIED.md`): runs with a forged signature, and what it says about
   messages and keys. For clean runs, the sleepy, the outage and the healthy situation are done for all ledgers at the
   certified numbers (`engineComplete`), and so is what the levels say whatever the network does (`engineAlways`).
2. The same for ePBS (`layers/CERTIFIED-EPBS.md`), also at the certified numbers (`engineSleepyCorrect`, `engineHealthyCorrect`,
   `engineAlways`).
3. Changing validator sets. The certified statements about them need nearly all of today's proofs, so the layers cannot
   replace these before they cover them too. They do for the sleepy and
   the healthy part, for Goldilocks (`GoldilocksChanging`) and for ePBS (`EpbsChanging`). With what the library
   says about every run (`AlwaysCorrect`) they give both certified theorems word for word (`Slots/CertifiedDynamic`).

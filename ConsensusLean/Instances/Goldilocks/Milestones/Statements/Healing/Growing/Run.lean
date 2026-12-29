module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Healing.Run
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Regimes.Growing
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Compose.Growing.Run
public import ConsensusLean.ProtocolBlocks.Milestones.Statements.FGStore.Growing

@[expose] public section

/-! # Goldilocks milestone Healing under growing faults: the run-level statements (statements)

The run-level healing vocabulary and G1.9 (b) (`CacheAcceptance`, the growing form of HR.5) for a
time-indexed honest set `H` (antitone), over `Growing.GoldilocksRun`: the definitions the growing
healing proofs read. HR.1–HR.4, H.2 (run), H.3 and H.4 are not
stated under growing faults. The definitions read the honest set as follows:

* **who is honest where**: a node at a cut is honest at the time of the cut; a signer at its
  signing cut; "the state at `t`" and "after all events at `t`" are read over the validators
  honest at `t`, and "every honest node by `t`" is every node honest at `t`;
* **the snapshot height `H_z`** is read over every node while it was honest, up to `c_z`, also over
  nodes compromised by `c_z`. A signer has an entry of its row's height in its own tree when it
  signs. So a row signed by `c_z` by a validator honest at its signing has height at most `H_z`, and
  a higher row was signed after `c_z`, by a validator that was honest at `c_z`;
* **when faults are charged**: `Healthy(g)` charges `3 f_t ≤ n − 1` at every `t`, and
  the (K1) clause of HR.1 (c) charges the namers of an entry at the acceptance of the block that
  they would certify (`Store.Growing.namers`);
* **the proposer** of a healed slot `s` is honest through `t_s + hold`
  (`Regimes.Growing.hold`).

The vocabulary that binds no honest set (`FirstCutAfter`, `cutZ`, the constants, `T_heal`) is the
static one.

Statements only: no proofs here. -/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload gbar declaredSupportVotes)
open Regimes.Growing (hold)

/-- **G1.9 (b) under growing faults, cache acceptance.** In a Goldilocks run under growing
faults, from any starts, under `NoColl`: at every acceptance of a block `B` by a node honest at
that cut, with fewer than a third of the validators compromised by the cut (`3 f ≤ n − 1`, charged
where it is consumed), `F* = σ[B].F` satisfies `F* ⪯ Σ.F` after that `fg_on_block` call. (The
claims' reset and height bound are not needed, as in the static HR.5.) The FG uses the stock
quorum rule. -/
def CacheAcceptance : Prop :=
  ∀ (sp : ACParams) [sp.toParams.fg.StockRule]
    (proposer : Nat → Fin sp.n)
    (dg : Digest (List (FG.Att sp.n)) (Payload sp.n)) (H : Time → Set (Fin sp.n))
    (tr : GoldilocksTrace sp) (ini : Fin sp.n → (goldilocksNode sp).State),
    Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini →
    Compose.NoCollRun dg tr →
      ∀ y k B, y ∈ H (tr.time k) → 3 * (H (tr.time k))ᶜ.ncard ≤ sp.n - 1 →
        tr.AcceptAt y k B →
        ∀ Fs ∈ (tr.post k).fg.tree, Fs.root = ((tr.post k).fg.σ B.root).F →
          (tr.post k).fg.Anc Fs (tr.post k).fg.F

section Top

variable {sp : ACParams}
  (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n))

/-- `P` is the honest proposal of slot `p`, by a proposer honest through `t_p + hold`. -/
def HonestProposalRun (proposer : Nat → Fin sp.n)
    (p : Nat) (P : AC.Blk sp.n (List (FG.Att sp.n))) : Prop :=
  proposer p ∈ H (sp.ts p + hold sp) ∧ AC.HonestProposal tr.projAC (proposer p) p P

end Top

end Consensus.Goldilocks.Healing.Growing

end

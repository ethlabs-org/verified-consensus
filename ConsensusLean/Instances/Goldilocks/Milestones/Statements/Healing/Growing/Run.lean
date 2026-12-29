module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Healing.Run
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Regimes.Growing
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Compose.Growing.Run
public import ConsensusLean.ProtocolBlocks.Milestones.Statements.FGStore.Growing

@[expose] public section

/-! # Goldilocks milestone Healing under growing faults: the run level

For a time-indexed honest set `H` (antitone), over `Growing.GoldilocksRun`: `CacheAcceptance`, the
growing form of HR.5 (G1.9 (b)), and `HonestProposalRun`. A node at a cut is honest at the time of
the cut. The proposer of slot `s` is honest through `t_s + hold` (`Regimes.Growing.hold`).

Definitions only: no proofs here. -/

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

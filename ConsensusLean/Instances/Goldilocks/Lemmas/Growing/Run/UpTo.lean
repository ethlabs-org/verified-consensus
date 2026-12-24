module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.Goldilocks
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Compose.Run
public import ConsensusLean.ProtocolBlocks.Lemmas.Growing.Compose.UpTo
public import ConsensusLean.ProtocolBlocks.Lemmas.Growing.Compose.Retention
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Trees

public section

/-! # Retention: the prefix of a growing-fault run is a static run

A validator honest at `d` was honest at every earlier time (`Growing.LocalRun.antitone`), so on
the prefix `tr.upTo d` (`Trace.upTo`: the cuts after `d` stutter, nobody is awake after `d`) the
validators of `H d` obey every law of a run with the constant honest set `H d`
(`Growing.GoldilocksRun.upTo`). The state of a node before a cut whose earlier cuts are all at
times `≤ d` is the same in the prefix (`Trace.upTo_state`); every call, event and wake of the
prefix is one of the run at a time `≤ d`. With `SyncOnAt.upTo` and `NoCollRun.upTo`, a static
statement whose conclusion is about nodes honest at `d`, read at cuts up to `d`, applies to a
growing-fault run unchanged.

The static sleepy and healthy premises are not retained: `SleepyRun (H d)` would charge every slot
point with the faults of `d` (the terminal budget), and `HealthyRun` is infinite. -/

namespace Consensus.Goldilocks

variable {P : Params}

namespace Growing

open AC (ACParams Payload)

variable {sp : ACParams} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp}

/-- Restriction preserves the selected law and original event/origin suppliers.
Origin cuts preceding a retained call coincide with the original trace's cuts. -/
theorem GoldilocksRunWith.upTo {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)}
    {ini : Fin sp.n → (goldilocksNode sp).State}
    {ownOrigin : Fin sp.n → Nat → (goldilocksNode sp).Blk → Prop}
    (h : Growing.GoldilocksRunWith law labels proposer dg H tr ini ownOrigin)
    {d : Time} (hd : 0 ≤ d) :
    Consensus.Goldilocks.GoldilocksRunWith law labels proposer dg (H d) (tr.upTo d) ini ownOrigin :=
  { toLocalRun := h.toLocalRun.upTo hd
    genesis_root_ok := h.genesis_root_ok
    vstart := h.vstart }

/-- **Retention.** The prefix through `d` of a run under growing faults is a static run for the
validators honest at `d` (`0 ≤ d`: they were honest at the start), from the same starts. -/
theorem GoldilocksRun.upTo {ini : Fin sp.n → (goldilocksNode sp).State}
    (h : Growing.GoldilocksRun proposer dg H tr ini) {d : Time} (hd : 0 ≤ d) :
    Consensus.Goldilocks.GoldilocksRun proposer dg (H d) (tr.upTo d) ini :=
  { toLocalRun := LocalRun.upTo h.toLocalRun hd
    vstart := h.vstart
    genesis_root_ok := h.genesis_root_ok }

/-- **Reachability at a held-state observation**, not necessarily the time of cut `i`: the FG state
of a reader honest at `t ≥ 0`, before a cut whose earlier cuts are at or before `t`, is reachable.
It is the static reachability on the prefix through `t`. -/
theorem _root_.Consensus.Goldilocks.Healing.Growing.fg_reachable_at
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Growing.GoldilocksRun proposer dg H tr ini) {y : Fin sp.n} {i : Nat} {t : Time}
    (ht : 0 ≤ t) (hle : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t) :
    (tr.state y i).fg.Reachable (goldilocksNode sp).genesisPayload := by
  have h := Compose.fg_reachable (hrun.upTo ht).toLocalRun hy i
  rwa [Trace.upTo_state tr y hle] at h

end Growing

end Consensus.Goldilocks

end

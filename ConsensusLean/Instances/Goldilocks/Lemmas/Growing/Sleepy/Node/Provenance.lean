module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.QuorumFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.FrameFrozen
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Provenance
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Chain
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.FixedFaults
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.QuorumFree
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.StockFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.HistoricalProvenance

public section

/-! # Goldilocks under `Sleepy` with growing faults: provenance of records, sources, rows, caches

The provenance part of S1 under growing faults, for any quorum rule under `FaultyFail`:

* `record_origin_at` (state read at `t`, the node honest at `t`): the record names a block of the
  node's tree that is genesis or an origin within `b ≥ t`;
* `source_on_chain_at` (the node honest at its cut): every FG source is on the chain of the origins
  within `b`, tracing a finalized fallback through strictly earlier signed rows;
* `caches_on_chain_at` (state read at `t`, the node honest at `t`): `Σ.F` and `Σ.J` are on the chain
  of the origins within `b ≥ t`. The certificate of each has a signer honest when it signed. -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Vote Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}

/-- **The record names genesis or an origin**: the state of `y` before cut `i`, read at a time
`t ∈ [0, b]` at or after every earlier cut, with `y` honest at `t`. -/
theorem record_origin_at {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr)
    {y : Fin sp.n} {i : Nat} {t b : Time} (ht0 : 0 ≤ t) (hi : ∀ k < i, tr.time k ≤ t)
    (htb : t ≤ b) (hy : y ∈ H t) :
    ∃ C ∈ (tr.state y i).fg.tree, C.root = (tr.state y i).ac.latestConfirmed ∧
      (C.root = sp.genesisRoot ∨ ∃ s, OriginWithin tr H C s b) := by
  have hst := Trace.upTo_state tr y hi
  obtain ⟨C, hC, hCr, h⟩ := Compose.record_origin_before (hrun.upTo ht0) (hnc.upTo _) hy i
  rw [hst] at hC hCr
  refine ⟨C, hC, hCr, h.imp_right fun ⟨s, hs⟩ => ⟨s, ?_⟩⟩
  exact (originBefore_of_upTo hrun hs).within fun k hk => (hi k hk).trans htb

/-- **Every FG source is on the chain of the origins within `b`**, for a node honest at its cut,
whose earlier cuts are at times `≤ b`. -/
theorem source_on_chain_at {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {y : Fin sp.n} {i : Nat} {b : Time} (hF : FaultyFail tr H b)
    (hb : 0 ≤ b) (hy : y ∈ H (tr.time i)) (hi : ∀ k < i, tr.time k ≤ b)
    {ℓ : ACLabel (goldilocksNode sp)} {C : AC.Blk sp.n (List (FG.Att sp.n))}
    (h : AC.ToFGAt tr.projAC y i ℓ C) : OnOriginChainWithin tr H C b := by
  have hbefore := (SleepyKernel.Historical.provenance_at
    (SleepyKernel.historical_facts hrun hnc hF) i).2.1 (min (tr.time i) b)
    (le_min (hrun.time_nonneg i) hb) (min_le_right _ _)
    (fun k hk => le_min (hrun.time_mono hk.le) (hi k hk)) y
    (hrun.antitone (min_le_left _ _) hy) hy ℓ C h
  rw [SleepyKernel.Historical.before_iff] at hbefore
  exact onOriginChainWithin_iff.2
    (hbefore.imp_right fun ⟨D, s, hD, hCD⟩ => ⟨D, s, hD.within hi, hCD⟩)

/-- **`Σ.F` and `Σ.J` are on the chain of the origins within `b`**: the state of `y` before cut
`i`, read at `t ∈ [0, b]` at or after every earlier cut, with `y` honest at `t`. -/
theorem caches_on_chain_at {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {y : Fin sp.n} {i : Nat} {t b : Time} (hF : FaultyFail tr H b)
    (ht0 : 0 ≤ t) (hi : ∀ k < i, tr.time k ≤ t) (htb : t ≤ b) (hy : y ∈ H t) :
    OnOriginChainWithin tr H (tr.state y i).fg.F b ∧
      OnOriginChainWithin tr H (tr.state y i).fg.J b :=
  SleepyKernel.Historical.held_caches_on_chain (SleepyKernel.historical_facts hrun hnc hF)
    ht0 htb hi hy

end Consensus.Goldilocks.Compose.Growing

end

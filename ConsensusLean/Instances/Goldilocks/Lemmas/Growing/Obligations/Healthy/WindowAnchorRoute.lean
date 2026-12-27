module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.WindowAnchorsUpTo
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Rows
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.FinalWindowDefs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.WindowParents
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Confirmed
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.ServedBase
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.Supplier
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Regimes.Sleepy
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Progress
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Cache
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Rows
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Records
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Window
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Heights
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.FixedFaults
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Replay
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Finalized
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Compare
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Frame
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.ResultAnc
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Relay
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.High
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Projection.Run
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.HealingCut
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.OperationalReports
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.ProposalJustifiesSigned
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.ConsumeCrossing
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.FinalWindow
import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.QuorumFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.FGProjection

public section

/-! # The anchor route to window coverage, under growing faults

The trace part of the route. Its store-level lemmas (`finalizesAt_of_timelyLeaders` and its
helpers) are in ProtocolBlocks/Lemmas/FG/FinalWindow.

* `cacheCoverage_of_timelyLeaders_upTo_at`: for a holder of a block `B` above the anchors of a
  window whose leaders come in time, honest at an observation time after the store's cuts, the block
  `F` of root `σ[B].F` is held and the first anchor is below it in the honest blocks;
* `reader_cache_covers_at`: a reader honest at a read time at or after that holder's cut has
  the first anchor below its finalized cache, once it accepts `B` before its read whenever its cache
  is below `B`. -/

namespace Consensus.Goldilocks.Obligations.Growing
open AsChainShape Simulation

open AC (ACParams Payload gbar)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}

/-- **Window coverage from leaders that come in time**, under growing faults. Anchors `P j` at the
slots `(P 0).slot + j` for `j ∈ O`, below `B` in the honest blocks, a height step between any two of
them at least `c` slots apart, and `O` in time for the timeout. For a holder `y` of `B` at cut `k`,
honest at an observation time `t` after its earlier cuts, the block `F` of root `σ[B].F` is held by
`y` and `P 0 ⪯ F` in the honest blocks. -/
theorem cacheCoverage_of_timelyLeaders_upTo_at
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {O : Set Nat} {c : Nat}
    (hO : ProtocolBlocks.TimelyLeaders O c sp.toParams.fg.δt)
    {P : Nat → AC.Blk sp.n (List (FG.Att sp.n))} {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hch : ∀ i ∈ O, Anc (tr.HonestBlocksAt H) (P i) B)
    (hstep : ∀ i ∈ O, ∀ j ∈ O, i + c ≤ j → AnchorStepAt tr H (P i) (P j))
    (hsl : ∀ i ∈ O, (P i).slot = (P 0).slot + i) {y : Fin sp.n} {k : Nat} {t : Time}
    (ht : 0 ≤ t) (hle : ∀ q < k, tr.time q ≤ t) (hy : y ∈ H t)
    (hB : B ∈ (tr.state y k).fg.tree) :
    ∃ F, (tr.state y k).fg.blocks ((tr.state y k).fg.σ B.root).F = some F ∧
      Anc (tr.HonestBlocksAt H) (P 0) F := by
  have hmem : ∀ i ∈ O, P i ∈ (tr.state y k).fg.tree := fun i hi =>
    Healing.Growing.mem_of_honest_anc_at hrun hnc ht hle hy (hch i hi) hB
  have hanc := fun i hi =>
    Healing.Growing.store_anc_of_honest_anc_at hrun hnc ht hle hy (hch i hi) hB
  have hr := Healing.Growing.fg_reachable_at hrun ht hle hy
  obtain ⟨hadv, hcov⟩ := ProtocolBlocks.finalizesAt_iff.1
    (ProtocolBlocks.finalizesAt_of_timelyLeaders hr hO hmem hanc hsl fun i hi j hj hij => by
      obtain ⟨z, m, m', hz, hz', hA, hX, hl⟩ := anchorStepAt_iff.mp (hstep i hi j hj hij)
      rwa [Healing.Growing.σ_eq_honest_at hrun hnc ht hle hy (hrun.time_nonneg m)
          (fun _ hq => hrun.time_mono hq.le) hz (hmem i hi) hA,
        Healing.Growing.σ_eq_honest_at hrun hnc ht hle hy (hrun.time_nonneg m')
          (fun _ hq => hrun.time_mono hq.le) hz' (hmem j hj) hX])
  obtain ⟨F, hF, hAF⟩ := hcov B hB (hanc 0 hO.first) .refl hadv
  exact ⟨F, hF, Healing.Growing.honest_anc_of_store_anc_at ht hle hy hAF⟩

/-- **The reader's finalized cache covers a held window anchor** under growing faults. A holder
`x` of `B` at cut `c + 1`, honest at `time c`, caches the block `X` of root `σ[B].F` with
`A ⪯ X`. A reader `y` read at `j` and honest at `t ≥ time c`, with every cut before `j` at a time
`≤ t` and the certificates through `t` agreeing, has `A` below its finalized cache. Finalized safety
puts `X` below the reader's cache or the cache below `X ⪯ B`. In the second case
the reader accepts `B` before `j` (`hacc`), caches `X` there, and its cache grows on the run up to
`j`. -/
theorem reader_cache_covers_at
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {x : Fin sp.n} {c : Nat}
    {A B X : AC.Blk sp.n (List (FG.Att sp.n))} (hx : x ∈ H (tr.time c))
    (hBx : B ∈ (tr.state x (c + 1)).fg.tree)
    (hX : (tr.state x (c + 1)).fg.blocks ((tr.state x (c + 1)).fg.σ B.root).F = some X)
    (hAX : Anc (tr.HonestBlocksAt H) A X) {y : Fin sp.n} {j : Nat} {t : Time}
    (hct : tr.time c ≤ t) (hle : ∀ q < j, tr.time q ≤ t) (hy : y ∈ H t)
    (hf : CertsAgree tr H t)
    (hacc : Anc (tr.HonestBlocksAt H) (tr.state y j).fg.F B → ∃ k < j, tr.AcceptAt y k B) :
    Anc (tr.HonestBlocksAt H) A (tr.state y j).fg.F := by
  have hc0 := hrun.time_nonneg c
  have hlc : ∀ q < c + 1, tr.time q ≤ tr.time c := fun q hq => hrun.time_mono (by omega)
  have ht0 : 0 ≤ t := hc0.trans hct
  -- the holder's covering block, below `B`
  have hRx := Healing.Growing.fg_reachable_at hrun hc0 hlc hx
  have hXR := hRx.blocks_root hX
  have hXt : X ∈ (tr.state x (c + 1)).fg.tree := by
    change (tr.state x (c + 1)).fg.blocks X.root = some X
    rwa [hXR]
  have hXB : Anc (tr.HonestBlocksAt H) X B := by
    obtain ⟨_, ⟨X', hX', hX'r, hanc⟩, _⟩ := Store.entry_state_of_source _ _ _ _ hRx _ hBx
    obtain rfl : X' = X := (Store.accepted_tree _ _ _ _ hRx).2.1.1 hX' hXt (hX'r.trans hXR.symm)
    exact Healing.Growing.honest_anc_of_store_anc_at hc0 hlc hx hanc
  -- finalized safety between the holder and the reader
  have hRy := Healing.Growing.fg_reachable_at hrun ht0 hle hy
  have hBxt : tr.HoldsBy H t x (c + 1) B := ⟨_, hc0, hct, hlc, hx, hBx⟩
  have hyt' : tr.HoldsBy H t y j _ := ⟨t, ht0, le_rfl, hle, hy, ProtocolBlocks.genesis_mem hRy⟩
  rcases ProtocolBlocks.finalized_compatible hRx hRy
    (Compose.Growing.honest_blocks_coherent hrun hnc) (fun _ h => ⟨x, c + 1, _, hc0, hlc, hx, h⟩)
    (fun _ h => ⟨y, j, t, ht0, hle, hy, h⟩) (hf.agreeWith hBxt hyt') (hf.agreeWith hyt' hBxt)
    hBx hXt hXR with hXF | hFX
  · exact hAX.trans hXF
  -- the reader's cache is below `X`: it accepts `B` before its read, on the prefix through it
  obtain ⟨k, hkj, ha⟩ := hacc (hFX.trans hXB)
  have hlk : ∀ q < k + 1, tr.time q ≤ t := fun q hq => hle q (by omega)
  have hstore {i : Nat} (hi : ∀ q < i, tr.time q ≤ t) :
      FGTrace.store (tr.projFG.upTo t) y i = (tr.state y i).fg := by
    have h := congrArg Prod.fst (Compose.projFG_state (hrun.upTo ht0).toLocalRun hy i)
    rwa [RunTrace.upTo_projFG, Trace.upTo_state tr y hi] at h
  have hBk : B ∈ (tr.state y (k + 1)).fg.tree := by
    have h := Healing.accept_mem_from (hrun.upTo ht0).toLocalRun hy
      ((RunTrace.upTo_acceptAt tr).2 ⟨hle k hkj, ha⟩)
    rwa [Trace.upTo_state tr y hlk] at h
  have hBy : tr.HoldsBy H t y (k + 1) B := ⟨t, ht0, le_rfl, hlk, hy, hBk⟩
  have hgrow {i i' : Nat} (hi : i ≤ i') (hj : i' ≤ j) :
      Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F (tr.state y i').fg.F :=
    Consensus.Goldilocks.Growing.LocalRun.finalized_mono_on_prefix hrun.toLocalRun ht0 hy hi
      fun q hq => hle q (hq.trans_le hj)
  have hcache := ProtocolBlocks.accepted_replay_finalized_cached (B := B) (X := X)
    ((Compose.Growing.fg_projection sp.toParams (goldilocksNode sp) dg H (fun v => v.val) tr
      proposer (fun z => Compose.requirements_from _ (hrun.vstart z)) hrun.genesis_root_ok
      hrun.toLocalRun hnc).upTo ht0) hy
    (by rw [hstore hlk]; exact hf.agreeWith hBy hBy)
    ((Trace.upTo_callAt tr.projFG).mpr ⟨hle k hkj, Compose.projFG_callAt.mpr ha⟩)
    (by rw [hstore hlk]; exact Healing.Growing.mem_of_honest_anc_at hrun hnc ht0 hlk hy hXB hBk)
    (by rw [hstore hlk, ← Healing.Growing.σ_eq_honest_at hrun hnc hc0 hlc hx ht0 hlk hy hBx hBk]
        exact hXR)
    (by rw [hstore fun q hq => hlk q (hq.trans k.lt_succ_self)]
        exact (hgrow hkj.le le_rfl).trans hFX)
  rw [hstore hlk] at hcache
  exact hAX.trans (hcache.trans (hgrow hkj le_rfl))

end Consensus.Goldilocks.Obligations.Growing

end

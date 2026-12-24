module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.WindowAnchorsUpTo
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Rows
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.FinalWindowDefs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.WindowParents
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Confirmed
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.ServedBase
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.Supplier
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Regimes.Sleepy
public import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Live
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Rows
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Records
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Window
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Service
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.HeldSafety
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Finality
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.StoreCache
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Compare
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Frame
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.ResultAnc
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Relay
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.High
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Projection.Run
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Arith
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.OperationalReports
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.ProposalJustifiesSigned
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.ConsumeCrossing
public import ConsensusLean.ProtocolBlocks.Lemmas.FinalWindow.WindowAnchorRoute
import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.QuorumFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.FGProjection

public section

/-! # The anchor route to window coverage, under growing faults

The growing form of the trace part of `Obligations/WindowAnchorRoute`; the store-level lemmas
(`Store.coverage_of_anchor_window` and its helpers) are reused unchanged.

* `anchor_window_advance_at`: three anchor steps give `σ[P₀].h + 3 ≤ σ[P₃].h` at every store
  holding the four anchors of a node honest at an observation time after the store's cuts;
* `cacheCoverage_of_anchor_window_upTo_at`: for such a holder of `P₃`, with the four anchors
  below `P₃` in the honest blocks, the block `F` of root `σ[P₃].F` is held and `P₀ ⪯ F` in the
  honest blocks;
* `reader_cache_covers_at`: a reader honest at a read time at or after that holder's cut has
  `P₀` below its finalized cache, once it accepts `P₃` before its read whenever its cache is below
  `P₃`. -/

namespace Consensus.Goldilocks.Obligations.Growing
open AsChainShape Simulation

open AC (ACParams Payload gbar)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}

/-- **The anchor window advance** under growing faults. Three anchor steps `P i → P (i+1)` give
`σ[P₀].h + 3 ≤ σ[P₃].h` at every store holding the four anchors of a node honest at an
observation time `t` after the store's cuts. -/
private theorem anchor_window_advance_at
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {y : Fin sp.n} {k : Nat} {t : Time} (ht : 0 ≤ t)
    (hle : ∀ q < k, tr.time q ≤ t) (hy : y ∈ H t)
    {P : Fin 4 → AC.Blk sp.n (List (FG.Att sp.n))}
    (hmem : ∀ i, P i ∈ (tr.state y k).fg.tree)
    (hstep : ∀ i : Fin 3, AnchorStepAt tr H (P i.castSucc) (P i.succ)) :
    ((tr.state y k).fg.σ (P 0).root).h + 3 ≤ ((tr.state y k).fg.σ (P 3).root).h := by
  have key (i j : Fin 4) (h : AnchorStepAt tr H (P i) (P j)) :
      ((tr.state y k).fg.σ (P i).root).h + 1 ≤ ((tr.state y k).fg.σ (P j).root).h := by
    obtain ⟨z, m, m', hz, hz', hA, hX, hl⟩ := anchorStepAt_iff.mp h
    rwa [Healing.Growing.σ_eq_honest_at hrun hnc ht hle hy (hrun.time_nonneg m)
        (fun _ hq => hrun.time_mono hq.le) hz (hmem i) hA,
      Healing.Growing.σ_eq_honest_at hrun hnc ht hle hy (hrun.time_nonneg m')
        (fun _ hq => hrun.time_mono hq.le) hz' (hmem j) hX]
  have h0 := key 0 1 (hstep 0)
  have h1 := key 1 2 (hstep 1)
  have h2 := key 2 3 (hstep 2)
  omega

/-- **Window coverage from an anchor window** under growing faults. Four anchors `P i` below
`P 3` in the honest blocks, three anchor steps, and `(P 3).slot ≤ (P 0).slot + δt`. For a holder
`y` of `P 3` at cut `k`, honest at an observation time `t` after its earlier cuts, the block `F` of
root `σ[P₃].F` is held by `y` and `P₀ ⪯ F` in the honest blocks. -/
theorem cacheCoverage_of_anchor_window_upTo_at
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {P : Fin 4 → AC.Blk sp.n (List (FG.Att sp.n))}
    (hch : ∀ i, Anc (tr.HonestBlocksAt H) (P i) (P 3))
    (hstep : ∀ i : Fin 3, AnchorStepAt tr H (P i.castSucc) (P i.succ))
    (hsl : (P 3).slot ≤ (P 0).slot + sp.toParams.fg.δt) {y : Fin sp.n} {k : Nat} {t : Time}
    (ht : 0 ≤ t) (hle : ∀ q < k, tr.time q ≤ t) (hy : y ∈ H t)
    (hB₃ : P 3 ∈ (tr.state y k).fg.tree) :
    ∃ F, (tr.state y k).fg.blocks ((tr.state y k).fg.σ (P 3).root).F = some F ∧
      Anc (tr.HonestBlocksAt H) (P 0) F := by
  have hmem : ∀ i, P i ∈ (tr.state y k).fg.tree := fun i =>
    Healing.Growing.mem_of_honest_anc_at hrun hnc ht hle hy (hch i) hB₃
  obtain ⟨F, hF, hAF⟩ := ProtocolBlocks.coverage_of_anchor_window
    (Healing.Growing.fg_reachable_at hrun ht hle hy) hB₃
    (Healing.Growing.store_anc_of_honest_anc_at hrun hnc ht hle hy (hch 0) hB₃)
    (anchor_window_advance_at hrun hnc ht hle hy hmem hstep) hsl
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

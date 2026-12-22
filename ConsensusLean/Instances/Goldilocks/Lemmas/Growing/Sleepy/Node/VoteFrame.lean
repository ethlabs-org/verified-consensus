module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.QuorumFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Frame
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.LiftFrame
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.FrameFrozen
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.SourceLabels
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.FrameWitness
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Handlers
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Trace
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Committee
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.VoteFrozen
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.RowSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.StockFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.HistoricalFrameWitness

public section

/-! # Goldilocks under `Sleepy` with growing faults: the frozen witness at a vote

`vote_frame_at`: at a slot-`(s+1)` vote of a node honest at its cut `i ≤ b`, a block `B` compatible
with every origin within `b` of label at most `s` and extended by a slot-`s` vote of a node honest
at it, is in the viable tree of the voter block tree or at or below `fc_root`. It holds for any
quorum rule under `FaultyFail`: the rows that the frame geometry reads were signed while their
signers were honest (`left_rows`, `cache_rows`), and their sources lie below origins of label at
most `s` (`vote_row_sources_at`). Each witnessing head is relayed from its voter, honest at its
acceptance, to the voter, honest at `i`, before the freeze (`honest_head_frozen_at`). -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Vote Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ΔF : Time} {proposer : Nat → Fin sp.n}

/-- At a slot-`(s+1)` vote of a node honest at its cut `i`, the voter's restarts up to the vote were
at or before `t_s`, and the vote is cast from `t_s + 4Δ` on (`honest_vote_restarts` on the prefix
through `tr.time i`). -/
theorem honest_vote_restarts_at {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {s : Nat} {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ℓ : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1) :
    (∀ c ≤ i, tr.projAC.RestartAt y c → tr.time c ≤ sp.ts s) ∧
      sp.ts s + 4 * sp.Δ ≤ tr.time i :=
  SleepyKernel.honest_vote_restarts_at (goldilocks_ac_projection_from hrun hnc) hy hc hs

/-- A block above `Σ.F` accepted before the freeze is in the slot-`(s+1)` voter block tree. -/
theorem accepted_voter_tree_at {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {s : Nat}
    {y : Fin sp.n} {i : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hy : y ∈ H (tr.time i))
    (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1)
    {B : AC.Blk sp.n (List (FG.Att sp.n))} (hBU : B ∈ tr.HonestBlocksAt H)
    (hacc : AC.AcceptedBefore tr.projAC y B (sp.ts s + 3 * sp.Δ))
    (hFB : Anc (tr.HonestBlocksAt H) ℓ.frame.F B) :
    B ∈ AC.voterBlockTree sp e.readPoint ℓ.frame (s + 1) :=
  SleepyKernel.accepted_voter_tree_at (goldilocks_ac_projection_from hrun hnc)
    hy hc hs hBU hacc hFB

/-- **A head of a slot at most `s`, of a vote of a node honest at it, is in the voter block tree**
of a slot-`(s+1)` vote of a node honest at its cut `i ≤ b`, when it extends the voter's `Σ.F`
(each node honest at its own events: the head's voter at its acceptance, the voter at `i`). -/
theorem honest_head_frozen_at {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {b : Time} (hsync : SleepyServiceBefore tr H ΔF b) {s : Nat}
    {y : Fin sp.n} {i : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hy : y ∈ H (tr.time i))
    (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1) (hib : tr.time i ≤ b)
    {x : Fin sp.n} {k : Nat} {e' : AC.Em sp (List (FG.Att sp.n))} (hv : HVoteAt tr H x k e')
    (hs' : e'.msg.slot ≤ s) {Z : AC.Blk sp.n (List (FG.Att sp.n))}
    (hZ : AC.VoteExtends (tr.HonestBlocksAt H) e'.msg Z)
    (hFZ : Anc (tr.HonestBlocksAt H) ℓ.frame.F Z) :
    ∃ W ∈ AC.voterBlockTree sp e.readPoint ℓ.frame (s + 1), Anc (tr.HonestBlocksAt H) Z W :=
  SleepyKernel.honest_head_frozen_at hrun stock_eventPairing
    (goldilocks_ac_projection_from hrun hnc) (honest_blocks_coherent hrun hnc)
    hsync hy hc hs hib hv hs' hZ hFZ

/-- **S3 at votes under growing faults (the frozen witness)**, for any quorum rule. -/
theorem vote_frame_at {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    {b : Time} (hsync : SleepyServiceBefore tr H ΔF b) (hF : FaultyFail tr H b)
    (hBK : CommitteeBoundsFrom tr H K 0 b) {s : Nat} {y : Fin sp.n} {i : Nat}
    {ℓ : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hy : y ∈ H (tr.time i)) (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1)
    (hib : tr.time i ≤ b) {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hBc : ∀ C j, OriginWithin tr H C j b → j ≤ s → Compatible (tr.HonestBlocksAt H) B C)
    (hw : ∃ x k e', HVoteAt tr H x k e' ∧ e'.msg.slot = s ∧
      AC.VoteExtends (tr.HonestBlocksAt H) e'.msg B) :
    B ∈ ℓ.frame.viableTree (AC.voterBlockTree sp e.readPoint ℓ.frame (s + 1)) ∨
      Anc (tr.HonestBlocksAt H) B ℓ.frame.F := by
  have facts := SleepyKernel.historical_facts hrun hnc hF
  have ht := hrun.time_nonneg i
  have hi : ∀ k < i, tr.time k ≤ tr.time i := fun _ h => hrun.time_mono h.le
  exact SleepyKernel.Historical.vote_frame_of_rows facts hKB hsync hBK hy hc hs hib
    (fun a => ∃ j < i, tr.SignAt a.val j a ∧ a.val ∈ H (tr.time j))
    (facts.cache_rows ht hib hi hy) (SleepyKernel.left_rows hrun hnc hF ht hib hi hy)
    (vote_row_sources_at hrun hnc hF hKB hBK hy hc hs hib) hBc hw

end Consensus.Goldilocks.Compose.Growing

end

module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.HighReports
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ResetFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.LowFinalized
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.LeftEntry
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.HeldRoots
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.HighOriginSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.High
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Compare
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Frame
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.ResultAnc
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Rows
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Window
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Service
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.HeldSafety
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Finality
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.StoreCache
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Relay
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Projection.Run
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Arith
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Records
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Old high origins under growing faults

The origin writer is read at its write. These timing and ancestry facts do not
require that writer to remain honest at the later proposal.
-/

namespace Consensus.Goldilocks.Healing.Growing.ProposalImpl

open AC (ACParams Payload)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {g : Time}
variable {hold : Time}

/-- A historically held block with the genesis root is below every historically held block. -/
theorem genesis_root_anc_at
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr)
    {G B : AC.Blk sp.n (List (FG.Att sp.n))} (hG : G ∈ tr.HonestBlocksAt H)
    (hg : G.root = sp.toParams.genesisRoot) (hB : B ∈ tr.HonestBlocksAt H) :
    Anc (tr.HonestBlocksAt H) G B := by
  obtain ⟨y, k, t, ht, hle, hy, hBt⟩ := hB
  have hr := fg_reachable_at hrun ht hle hy
  have hh := (Store.accepted_tree _ _ _ _ hr).2.2.2 B hBt
  have hsub : (tr.state y k).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun _ h => ⟨y, k, t, ht, hle, hy, h⟩
  have hgen := (Store.accepted_tree _ _ _ _ hr).2.2.1
  have he : G = sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload :=
    (Compose.Growing.honest_blocks_coherent hrun hnc).1 hG (hsub hgen) hg
  rw [he]
  exact hh.mono hsub

variable {ΔF a b : Time}

/-- The finalized cache compares with a high origin at independently honest cuts. -/
theorem finalized_compatible_high_origin_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {z : Fin sp.n} {c : Nat} (hz : z ∈ H (tr.time c)) (hcb : tr.time c ≤ b)
    {x : Fin sp.n} {i j : Nat} {O : AC.Blk sp.n (List (FG.Att sp.n))}
    (ho : HighOrigin tr H g x i j O) (hib : tr.time i ≤ b) :
    Compatible (tr.HonestBlocksAt H) (tr.state z c).fg.F O := by
  have ht := hp.run.time_nonneg c
  have hle : ∀ q < c, tr.time q ≤ tr.time c := fun _ hq => hp.run.time_mono hq.le
  have hr := fg_reachable_at hp.run ht hle hz
  have hU := Compose.Growing.honest_blocks_coherent hp.run hp.noColl
  have hsub : (tr.state z c).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun _ h => ⟨z, c, tr.time c, ht, hle, hz, h⟩
  have hFJ := (Store.cache_invariants _ _ _ _ hr).2.2.1.mono hsub
  by_cases hh : HZ tr H g + 1 ≤ (tr.state z c).fg.hj
  · rcases hp.high_J_source_at ht hle hz hcb hh with ⟨v, r, m, B, hrc, hB, hJB⟩ | hcov
    · exact Compose.Growing.compatible_of_anc_left hU (hFJ.trans hJB)
        (hp.origins_compatible_at hB ((hle r hrc).trans hcb) ho hib)
    · exact (hcov.of_anc hFJ).coveredUpTo.compatible_highOrigin hp.run hp.noColl hib ho
  · exact Or.inl (hp.low_finalized_below_origin_at ht hle hz hcb (by omega) ho hib)

/-- After the reset, finality is below an earlier high origin or a label-bounded healed member. -/
theorem finalized_below_high_origin_or_covered_before_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {y : Fin sp.n} {k : Nat} (hy : y ∈ H (tr.time k))
    (ha : a ≤ tr.time k) (hkb : tr.time k ≤ b) :
    (∃ x r l B, HighOrigin tr H g x r l B ∧ tr.time r ≤ tr.time k ∧ tr.time r ≤ b ∧
      Anc (tr.HonestBlocksAt H) (tr.state y k).fg.F B) ∨
      CoveredBefore tr H g a b (sp.slot (tr.time k)) k (tr.state y k).fg.F := by
  have ht := hp.run.time_nonneg k
  have hle : ∀ q < k, tr.time q ≤ tr.time k := fun _ hq => hp.run.time_mono hq.le
  have hr := fg_reachable_at hp.run ht hle hy
  have hFJ := (Store.cache_invariants _ _ _ _ hr).2.2.1.mono fun X hX =>
    (⟨y, k, tr.time k, ht, hle, hy, hX⟩ : X ∈ tr.HonestBlocksAt H)
  by_cases hh : HZ tr H g + 1 ≤ (tr.state y k).fg.hj
  · rcases hp.high_J_source_at ht hle hy hkb hh with ⟨v, r, l, B, hrk, ho, hJB⟩ | hcov
    · exact Or.inl ⟨v, r, l, B, ho, hle r hrk, (hle r hrk).trans hkb, hFJ.trans hJB⟩
    · exact Or.inr (hcov.of_anc hFJ)
  obtain ⟨v, r, l, B, ho, hra, _⟩ := hp.reset_seed_at
  exact Or.inl ⟨v, r, l, B, ho, hra.trans ha, hra.trans hp.reset_le,
    hp.low_finalized_below_origin_at ht hle hy hkb (by omega) ho (hra.trans hp.reset_le)⟩

/-- The pre-cut finality source, forgetting the writer cut. -/
theorem finalized_below_high_origin_or_covered_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {y : Fin sp.n} {k : Nat} (hy : y ∈ H (tr.time k))
    (ha : a ≤ tr.time k) (hkb : tr.time k ≤ b) :
    (∃ x r l B, HighOrigin tr H g x r l B ∧ tr.time r ≤ tr.time k ∧ tr.time r ≤ b ∧
      Anc (tr.HonestBlocksAt H) (tr.state y k).fg.F B) ∨
      CoveredUpTo tr H g a b (sp.slot (tr.time k)) (tr.state y k).fg.F :=
  (finalized_below_high_origin_or_covered_before_at hp hy ha hkb).imp_right
    CoveredBefore.coveredUpTo

end Consensus.Goldilocks.Healing.Growing.ProposalImpl

end

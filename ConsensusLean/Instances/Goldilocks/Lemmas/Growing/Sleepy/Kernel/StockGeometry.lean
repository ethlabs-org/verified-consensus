module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HeldStoreGeometry
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.LocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Relay
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Invariants
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Client
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Rows
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Records
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Window
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Service
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.HeldSafety
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Finality
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.StoreCache

public section

/-! # Stock held-store geometry from reachability -/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams Payload)

/-- The stock store supplies the same bounded geometry as a selected store. -/
theorem stock_geometry {sp : ACParams} {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
    {tr : GoldilocksTrace sp} {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) (b : Time) : Generic.HeldStoreGeometry b tr H := by
  have reach := @Healing.Growing.fg_reachable_at sp proposer dg H tr ini hrun
  have tree {y i t} (ht : 0 ≤ t) (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t) :=
    Store.accepted_tree _ _ _ _ (reach ht hi hy)
  have hl := hrun.toLocalRun
  refine ⟨fun y i t ht _ hi hy B W ha => ⟨Healing.h_le_of_store_anc (reach ht hi hy) ha,
      Healing.Th_eq_of_anc (reach ht hi hy) ha⟩, fun y i t ht _ hi hy B hb => ?_,
    fun y i t ht _ hi hy => ?_, fun y i t ht _ hi hy => ?_,
    fun y i t ht _ hi hy => ProtocolBlocks.hj_lt_hmax_of_reachable (reach ht hi hy),
    fun y i t ht _ hi hy => ProtocolBlocks.J_self_entry (reach ht hi hy),
    fun y i t ht _ hi hy => Store.entry_state_of_source _ _ _ _ (reach ht hi hy),
    fun y i t ht _ hi hy C hc h h1 hle => Store.entry_at_height _ _ (reach ht hi hy) hc h1 hle,
    fun y i t ht _ hi hy B W ha hw =>
      Goldilocks.Growing.LocalRun.held_anc_at hl hnc ht hi hy ha hw,
    fun y i t z k u ht _ hi hy hu _ hk hz B hb hc =>
      ProtocolBlocks.σ_eq_of_mem (reach ht hi hy) (reach hu hk hz)
        (honest_blocks_coherent hrun hnc).1 (fun _ h => ⟨y, i, t, ht, hi, hy, h⟩)
        (fun _ h => ⟨z, k, u, hu, hk, hz, h⟩) hb hc,
    fun y i t ht _ hi hy k => Goldilocks.Growing.LocalRun.tree_mono_at hl ht hi hy,
    fun y i t ht _ hi hy k hki =>
      Goldilocks.Growing.LocalRun.finalized_mono_on_prefix hl ht hy hki hi,
    fun y i t ht _ hi hy => Store.frame_realization _ _ _ _ (reach ht hi hy),
    fun y i t ht _ hi hy W hw => ProtocolBlocks.pending_justified (reach ht hi hy) hw,
    fun y i t ht _ hi hy k => Goldilocks.Growing.LocalRun.hj_mono_at hl ht hi hy,
    fun y i t ht _ hi hy => Goldilocks.Growing.LocalRun.jmax_at hl ht hi hy,
    fun y i t ht _ hi hy D => Store.J_entry_hj _ _ (reach ht hi hy)⟩
  · obtain ⟨c, _, _, _, hc⟩ := Store.chain_state_of_chain _ _ _ _ (reach ht hi hy) B hb
    obtain ⟨h1, _, h3, h4, h5, _⟩ := FG.chain_invariants _ _ _ hc
    exact ⟨h1, h3, h4, h5⟩
  · refine ⟨(tree ht hi hy).2.2.1, ?_, ?_, ?_, (tree ht hi hy).2.2.2⟩ <;>
      rw [(reach ht hi hy).σ_genesis] <;> rfl
  · have hr := reach ht hi hy
    obtain ⟨-, hcoh, hgt, hgen⟩ := tree ht hi hy
    obtain ⟨hf, hj, hfj, hjc, hm, hmc, B, hb, hbf⟩ := Store.cache_invariants _ _ _ _ hr
    refine ⟨hf, hj, hfj, hjc, hm, hmc, ?_⟩
    by_cases hfg : (tr.state y i).fg.F = sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload
    · refine ⟨_, hgt, ?_, ?_⟩
      · rw [hfg]
        exact congrArg FG.ChainState.F hr.σ_genesis
      · exact (congrArg FG.ChainState.hF hr.σ_genesis) ▸ Nat.zero_le _
    refine ⟨B, hb, hbf, ?_⟩
    rcases ProtocolBlocks.fin_pair_self_entry hr hb with ⟨_, he⟩ | ⟨E, he, her, heh, _⟩
    · exact he ▸ Nat.zero_le _
    obtain rfl : E = (tr.state y i).fg.F := hcoh.1 he hf (her.trans hbf)
    rcases ProtocolBlocks.J_self_entry hr with ⟨hg, _⟩ | ⟨hheight, _⟩
    · exact (hfg ((Anc.antisymm hcoh hfj (hg ▸ hgen _ hf)).trans hg)).elim
    · exact heh ▸ (Healing.h_le_of_store_anc hr hfj).trans_eq hheight

end Consensus.Goldilocks.Compose.Growing.SleepyKernel
end

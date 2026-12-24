module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.HighReports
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
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.LocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SnapshotHeight

public section

/-! # High-origin sources independent of retained-vote induction

Raw heads and the snapshot cutoff use only historical local provenance. They
must remain below the retained-vote assembly in the import graph.
-/

namespace Consensus.Goldilocks.Healing.Growing.ProposalImpl

open AC (ACParams Payload)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {g : Time}
variable {hold : Time}

/-- The label of a fast lock is reached by its write, for any trace with
nonnegative times. -/
theorem ts_le_of_fastLock_atWith (hnn : ∀ i, 0 ≤ tr.time i)
    {x : Fin sp.n} {r l : Nat} {D : AC.Blk sp.n (List (FG.Att sp.n))}
    {CV : Set (AC.Vote sp.n)} (hf : AC.FastLockAt tr.projAC x r l D CV) :
    sp.ts l ≤ tr.time r := by
  rcases hf with ⟨ell, C, ⟨_, _, ht, _⟩, _⟩ | ⟨ell, A, _, hs, _⟩
  · have ht' : tr.time r = sp.ts l + 6 * sp.Δ := ht
    rw [ht']
    linarith [sp.toParams.hΔ]
  · change sp.slot (tr.time r) = l at hs
    exact (AC.ts_le_iff_le_slot sp (hnn r) l).mpr (by omega)

/-- Every fast-lock write is at or after its label's slot start. -/
theorem ts_le_of_fastLock_at
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    {x : Fin sp.n} {r l : Nat} {D : AC.Blk sp.n (List (FG.Att sp.n))}
    {CV : Set (AC.Vote sp.n)} (hf : AC.FastLockAt tr.projAC x r l D CV) :
    sp.ts l ≤ tr.time r :=
  ts_le_of_fastLock_atWith hrun.time_nonneg hf

/-- An origin written strictly before a proposal's slot has a strictly older label. -/
theorem label_lt_of_old_at
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    {x : Fin sp.n} {r l u : Nat} {O : AC.Blk sp.n (List (FG.Att sp.n))}
    (ho : HighOrigin tr H g x r l O) (ht : tr.time r < sp.ts u) : l < u := by
  obtain ⟨_, _, ⟨CV, ell, D, _, hf, _⟩, _⟩ := ho
  exact_mod_cast (AC.ts_lt_iff sp).mp ((ts_le_of_fastLock_at hrun hf).trans_lt ht)

/-- A high origin lies below its raw fast-lock head in the historical universe. -/
theorem highOrigin_raw_head_at
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr)
    {x : Fin sp.n} {r l : Nat} {O : AC.Blk sp.n (List (FG.Att sp.n))}
    (ho : HighOrigin tr H g x r l O) :
    ∃ ell D CV, tr.projAC.CallAt x r ell ∧ AC.FastLockAt tr.projAC x r l D CV ∧
      Anc (tr.HonestBlocksAt H) O D := by
  obtain ⟨hxz, _, ⟨CV, ell, D, hc, hf, rfl⟩, _⟩ := ho
  have hx := hrun.antitone (le_max_right _ _) hxz
  obtain ⟨ell', hc', hD⟩ := Healing.fastLock_mem hf
  obtain rfl : ell = ell' := Option.some.inj (hc.2.symm.trans hc'.2)
  obtain ⟨hok, hsub⟩ := frame_tree_subset_at hrun hnc hx hc
  refine ⟨ell, D, CV, hc, hf, (AC.viableAncestor_anc hok hD).2.mono ?_⟩
  exact fun _ hB => ⟨x, r, tr.time r, hrun.time_nonneg r,
    fun _ hq => hrun.time_mono hq.le, hx, hsub hB⟩

variable {ΔF a b : Time}

/-- A descendant of a high origin is above `H_z`, so an honest node holds it only after `c_z`. -/
theorem cutZ_lt_of_anc_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {x : Fin sp.n} {i j : Nat} {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (ho : HighOrigin tr H g x i j B) {z : Fin sp.n} {k : Nat} (hz : z ∈ H (tr.time k))
    {W : AC.Blk sp.n (List (FG.Att sp.n))} (hW : W ∈ (tr.state z k).fg.tree)
    (hBW : Anc (tr.HonestBlocksAt H) B W) :
    cutZ sp.toParams g < tr.time k := by
  have hrun := hp.run
  have hk0 := hrun.time_nonneg k
  have hle : ∀ q < k, tr.time q ≤ tr.time k := fun _ hq => hrun.time_mono hq.le
  obtain ⟨c, hc, -⟩ := hp.snapshot
  exact cutZ_lt_of_hmax hc hk0 hle hz ((hp.high_of_anc_at ho hk0 hle hz hW hBW).trans
    ((Store.cache_invariants _ _ _ _ (fg_reachable_at hrun hk0 hle hz)).2.2.2.2.1 W hW))

end Consensus.Goldilocks.Healing.Growing.ProposalImpl

end

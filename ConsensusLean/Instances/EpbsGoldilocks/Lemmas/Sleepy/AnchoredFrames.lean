module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedRows
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotViable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.FGLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ChildBinds
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Run
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.StepBits
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Client
import ConsensusLean.ProtocolBlocks.Lemmas.Quorum.Execution
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty

/-! # Anchored frames in a sleepy run

`anchoredFrames_of_sleepy` proves `AnchoredFrames` (Milestones/Statements/Sleepy) for every
sleepy run:

* the finalized and justified blocks of an honest cut are genesis or below a confirmation of an
  honest node before the cut: their certificate has a row that its signer signed while honest,
  before the cut (`certRows_atCut`), and such a row names a block of that kind
  (`attestation_source_at_honest_release`);
* a store block compatible with every confirmation before the cut is finalized or in the viable
  tree: every honest row is compatible with it (`compatible_of_attestation_before_cast`), so its
  line is viable (`ProtocolBlocks.mem_viableTree_of_line`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **The cache blocks of an honest cut are anchored** when the faulty validators are never a
quorum: the finalized or justified block `X` is genesis, or below a confirmation of an honest node
before the cut. -/
theorem cache_anchored (clean : CleanRun r) (hfail : FaultyShort r) {v : V} {i : Nat}
    (hi : HonestCut r v i)
    {X : Beacon (Fintype.card V)}
    (hX : X = (Reads.atCut r v i).node.fg.J ∨ X = (Reads.atCut r v i).node.fg.F) :
    Anchored r i ⟨X.root, .pending⟩ := by
  by_cases hg : X.root = ep.genesisRoot
  · exact Or.inl (congrArg (fun x => (⟨x, .pending⟩ : Node)) hg)
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v i)).1
  obtain ⟨_, _, _, _, _, a, _, ⟨hT, _⟩, hrow⟩ :=
    ((certRows_atCut clean hfail hi).cache_row hr X hX).resolve_left hg
  obtain ⟨j, hj, hsign, hon⟩ := honestRow_iff.1 hrow
  obtain ⟨t, o, hs, ho, hm⟩ := signAt_released hsign
  rcases attestation_source_at_honest_release clean hs ho hm hon with hEl | ⟨c, hc, hEl⟩ <;>
    rw [hT] at hEl
  · -- the exact PENDING genesis node has no incoming refined edge
    obtain ⟨B, _, hpath⟩ := hEl
    rcases hpath.cases_tail with heq | ⟨u, _, D, hD, _, hstatus | ⟨_, C, hC, hCr, hbind⟩⟩
    · exact (hg (congrArg Node.root heq.symm)).elim
    · exact (hstatus.2.2 rfl).elim
    · obtain ⟨w, k, _, _, _, _, _, hC⟩ := hC
      have ht := (Goldilocks.Store.accepted_tree _ _ _ _
        (AC.nodeChain_iff.mp (Family.nodeChain_atCut r w k)).1).2
      have heq := ht.1.1 hC ht.2.1 hCr
      rw [heq] at hbind
      have hnone : none = some D.root := hbind.1
      cases hnone
  · obtain ⟨w, k, p, hk, hkHon, hc⟩ := hc
    exact Or.inr ⟨c, ⟨w, k, p, hk.trans_le hj, hkHon, hc⟩, hEl⟩

/-- **The finalized line at an honest cut of a sleepy run**: a store block compatible with every
confirmation before the cut is finalized or in the viable tree (`anchoredCallFrames_of_sleepy` at
the cut's store). -/
theorem sleepy_cut_viable (sleepy : RunSleepy r) {y : V} {i : Nat}
    (hi : HonestCut r y i) :
    let st := (Reads.atCut r y i).node.fg
    let Φ := st.toFrame
    ∀ B ∈ Φ.tree, (∀ x, EventWithin r i x → CompatibleNodes r ⟨B.root, .pending⟩ x) →
      B ∈ Φ.viableTree Φ.tree := by
  intro st Φ B hB hP
  obtain ⟨hBt, hFB⟩ : B ∈ st.tree ∧ st.Anc st.F B := hB
  have hv := sleepy.clean.1
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y i)).1
  have hHon : st.tree ⊆ HonestBlocks r := store_subset_honestBlocks hv hi.1 hi.2
  have hHeld : st.tree ⊆ FGProjection.RunCuts.HeldBlocks r :=
    fun _ h => honestBlocks_subset_held (hHon h)
  have hcoh := heldBlocks_coherent hv sleepy.clean.2
  have hg := genesis_le_store hv hi hBt
  obtain ⟨_, hFB', W, _, hW, hBW⟩ := ProtocolBlocks.mem_viableTree_of_line hr
    (certRows_atCut sleepy.1 sleepy.fail hi) 0 (Pb := B)
    (fun Y hY row hrow hrowH _ E hE hEr => by
      obtain ⟨j, hj, hsign, hon⟩ := honestRow_iff.1 hrowH
      obtain ⟨t, o, hs, ho, hm⟩ := signAt_released hsign
      have hcmp := rootsComparable_of_nodesComparable hv sleepy.clean.2 ⟨B, hHon hBt, rfl⟩
        ⟨E, hHon hE, hEr⟩ (nodesComparable_iff.mpr
          (compatible_of_attestation_before_cast sleepy.clean hP hg hs ho hm hj hon))
      rcases rootsComparable_iff.mp hcmp B (hHeld hBt) rfl E (hHeld hE) hEr with h | h
      · exact Or.inr (storeAnc_of_held_anc hcoh hr hHeld h hE)
      · exact Or.inl (storeAnc_of_held_anc hcoh hr hHeld h hBt))
    hBt hFB .refl (Goldilocks.Store.entry_input hr B.root).1
  exact ⟨⟨hBt, hFB⟩, hFB', W, ⟨hW.1, hW.2.1⟩, hW, hBW⟩

/-- **Anchored frames in a sleepy run** (the `frames` field of `SleepyLayer1`). -/
theorem anchoredFrames_of_sleepy (sleepy : RunSleepy r) : AnchoredFrames r := by
  intro y i hi
  have hfail := sleepy.fail
  exact ⟨cache_anchored sleepy.1 hfail hi (Or.inr rfl),
    cache_anchored sleepy.1 hfail hi (Or.inl rfl),
    fun _ B hB hP => Or.inr (sleepy_cut_viable sleepy hi B hB hP)⟩

end Consensus.EpbsGoldilocks

end

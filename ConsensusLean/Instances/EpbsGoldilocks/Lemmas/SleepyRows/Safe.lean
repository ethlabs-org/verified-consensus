module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Inputs
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LedgerPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotViable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Retained
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FrameHeaders
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordWriter
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadProtection
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Safety

/-! # Confirmed ledgers of ready readers

Run ancestry between two confirmed tips at honest cuts gives a ledger prefix: both paths
are reconstructed from the same retained headers, and a terminal FULL tip has a binding
envelope because the read stops at or below the output head. Reads from the start on (`ReadFrom`)
are comparable: each is at or below a node confirmed from the start on (`ReadFrom.below`), and these
agree (`SleepyFrom.compatible`). This does for ePBS what the stock `sleepy_safety_reduction` does
for the chain shape, without a simulation; the status-aware ledger and the FULL tip envelope are
ePBS-only. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run}

private theorem getD_cases {o : Option Node} {d : Node} {P : Node → Prop} (hd : P d)
    (hs : ∀ x, o = some x → P x) : P (o.getD d) := by
  cases o with
  | none => exact hd
  | some x => exact hs x rfl

/-- The confirmed tip is at or above the frame's finalized PENDING node, and it is that node
or at or below the output head. -/
theorem confirmed_spec (v : V) (j : Nat) :
    let L := Reads.atCut r v j
    let Φ := Goldilocks.Node.frame L.node
    Extends Φ ⟨Φ.F.root, .pending⟩ (confirmedReadAtCut r v j) ∧
      (confirmedReadAtCut r v j = ⟨Φ.F.root, .pending⟩ ∨
        Extends Φ (confirmedReadAtCut r v j) (headReadAtCut r v j)) := by
  intro L Φ
  change Extends Φ _ (AC.refinedTip (Family.params L) L.node.ac Φ L.time) ∧
    (AC.refinedTip (Family.params L) L.node.ac Φ L.time = _ ∨
      Extends Φ (AC.refinedTip (Family.params L) L.node.ac Φ L.time)
        (AC.outputHead (Family.params L) L.node.ac Φ L.time))
  unfold AC.refinedTip
  dsimp only
  exact getD_cases (P := fun c => Extends Φ _ c ∧ (c = _ ∨ Extends Φ c _)) ⟨.refl, Or.inl rfl⟩
    fun x hd => ⟨(Confirmation.deepest_spec hd).1.1,
      Or.inr (Confirmation.deepest_spec hd).1.2.2⟩

/-- The confirmed tip is named by a block of the frame. -/
theorem confirmed_root (v : V) (j : Nat) :
    ∃ Y ∈ (Goldilocks.Node.frame (Reads.atCut r v j).node).tree,
      Y.root = (confirmedReadAtCut r v j).root := by
  have hF := (Goldilocks.Store.cache_invariants _ _ _ _
    (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v j)).1).1
  exact root_of_extends ⟨_, ⟨hF, .refl⟩, rfl⟩ (confirmed_spec v j).1

/-- **Run ancestry of confirmed tips is a ledger prefix**, between honest cuts. -/
theorem confirmed_prefix_of_runExtends (hclean : CleanRun r) {v w : V} {i k : Nat}
    (hi : HonestCut r v i) (hk : HonestCut r w k)
    (h : RunExtends r (confirmedReadAtCut r v i) (confirmedReadAtCut r w k)) :
    Family.out (Reads.atCut r v i) .confirmed <+: Family.out (Reads.atCut r w k) .confirmed := by
  have hv := hclean.1
  have hinj := honestBlocks_root_inj hclean
  obtain ⟨Y, hY, hYr⟩ := confirmed_root (r := r) w k
  obtain ⟨he, X, hX, hXr⟩ := extends_store_of_run hclean hk
    ⟨eraseBlock Y, storeFrame_tree (r := r) w k ▸ ⟨Y, hY.1, rfl⟩, hYr⟩ h
  obtain ⟨Q, hQ, rfl⟩ := storeFrame_tree (r := r) w k ▸ hX
  -- the shared header of the earlier tip
  obtain ⟨A, hA, hAr⟩ := confirmed_root (r := r) v i
  obtain rfl : eraseBlock Q = A := hinj (store_honest_erased hv hk hQ).1
    (honestBlocks_of_cut hv hi hA.1) (hXr.trans hAr.symm)
  have hxv := (Family.store_header_retained r v i _).mp hA.1
  have hxw := eraseBlock_mem_retained r w k hQ
  have common : ∀ B ∈ (Reads.atCut r v i).node.ac.blocks.map Prod.fst,
      B ∈ (Reads.atCut r w k).node.ac.blocks.map Prod.fst → ∀ p, B.parent = some p →
      ∃ C ∈ (Reads.atCut r v i).node.ac.blocks.map Prod.fst,
        C ∈ (Reads.atCut r w k).node.ac.blocks.map Prod.fst ∧ C.root = p ∧ C.slot < B.slot := by
    intro B hBv hBw p hp
    obtain ⟨P, hP, hPr, hPlt⟩ := retained_parent r v i hBv hp
    obtain ⟨R, hR, hRr, -⟩ := retained_parent r w k hBw hp
    have hP' := store_honest_erased hv hi hP
    have hR' := store_honest_erased hv hk hR
    have hPR : P = R := by
      have := hinj hP'.1 hR'.1
        (show (eraseBlock P).root = (eraseBlock R).root from hPr.trans hRr.symm)
      rwa [hP'.2, hR'.2] at this
    subst hPR
    exact ⟨eraseBlock P, eraseBlock_mem_retained r v i hP, eraseBlock_mem_retained r w k hR,
      (show (eraseBlock P).root = p from hPr), (show (eraseBlock P).slot < B.slot from hPlt)⟩
  rw [out_confirmed_eq _, out_confirmed_eq _]
  exact compare_retained_ledgers r v w i k hxv hxw hXr common (storeFrame_eq (r := r) w k ▸ he)

/-- **Genesis is below every confirmed read at an honest cut.** -/
theorem genesis_le_confirmed (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    (hj : HonestCut r v j) :
    RunExtends r ⟨ep.genesisRoot, .pending⟩ (confirmedReadAtCut r v j) := by
  let Φ := Goldilocks.Node.frame (Reads.atCut r v j).node
  have hF : (Reads.atCut r v j).node.fg.F ∈ (Reads.atCut r v j).node.fg.tree := by
    obtain ⟨hr, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r v j)
    exact (Goldilocks.Store.cache_invariants _ _ _ _ hr).1
  obtain ⟨G, hG, hg⟩ := genesis_le_store hv hj hF
  refine ⟨G, hG, hg.trans (extends_mono (Ψ := ⟨HonestBlocks r, G, ∅⟩) ?_
    (confirmed_spec (r := r) v j).1)⟩
  intro X (hX : X ∈ Φ.tree)
  exact honestBlocks_of_cut hv hj hX.1

/-- **The record at an honest cut is genesis or an earlier confirmation of the validator.** -/
theorem record_slotted (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat} (hy : HonestCut r y i) :
    (Reads.atCut r y i).node.ac.latestConfirmed = ⟨ep.genesisRoot, .pending⟩ ∨
      ∃ j p s, j < i ∧ r.2.point.HonestAt y (evtTime r j) ∧
        SlottedConfirmation r y j p s (Reads.atCut r y i).node.ac.latestConfirmed := by
  rcases Compat.latestConfirmed_writer r hv y i with h | ⟨j, hj, p, e, he, ℓ, hℓ, hw⟩
  · exact Or.inl h
  · have hc : ConfirmedEvent r y j p (Reads.atCut r y i).node.ac.latestConfirmed := by
      refine ⟨e, he, ℓ, hℓ, ?_⟩
      rcases (Compat.recordWrite_iff.mp hw).2 with ⟨U, hU, hs, -⟩ | ⟨q, hq, hk, -, hs, -, -⟩
      · exact Or.inr ⟨U, hU, hs⟩
      · exact Or.inl ⟨q, hq, hk, hs⟩
    obtain ⟨s, hs⟩ := confirmedEvent_iff_exists_slot.mp hc
    exact Or.inr ⟨j, p, s, hj, (honestCut_of_le hv (Nat.succ_le_of_lt hj) hy).2, hs⟩

/-- Every ready read is a read from genesis on. -/
theorem ReadFrom.genesis (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat} (h : ReadyCut r y i) :
    ReadFrom r (.genesis ep) y i :=
  ⟨h, .inl rfl, genesis_le_confirmed hv ⟨h.1, h.2.1⟩, fun _ _ m _ _ _ => Nat.zero_le m⟩

/-- **A read from the start on is at or below a node confirmed from the start on.** -/
theorem ReadFrom.below {st : Start} (sleepy : SleepyFrom r st) {y : V} {i : Nat}
    (h : ReadFrom r st y i) : ∃ c, EventFrom r st i c ∧ RunExtends r
    (confirmedReadAtCut r y i) c := by
  have hv := sleepy.clean.1
  have hF := sleepy.finalized_atCut h.honest
  have hFm := (Goldilocks.Store.cache_invariants _ _ _ _
    (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y i)).1).1
  obtain ⟨-, hf | hr⟩ := confirmedReadAtCut_record_or_floor r y i
  · rwa [hf]
  have hr := runExtends_of_honestCut hv h.honest hr
  rcases record_slotted hv h.honest with hg | ⟨j, p, s, hj, hy, hs⟩
  · obtain ⟨c, hc, hFc⟩ := hF
    rw [hg] at hr
    exact ⟨c, hc, hr.trans ((genesis_le_store hv h.honest hFm).trans hFc)⟩
  · exact ⟨_, eventFrom_iff.mpr (.inr ⟨y, j, p, s, hj, hy, h.record j p s hj hs hr, hs⟩), hr⟩

/-- **Reads from the start on are comparable.** -/
theorem ReadFrom.compatible {st : Start} (sleepy : SleepyFrom r st)
    (svc : ACService r st.gst r.2.horizon) {v w : V} {i k : Nat} (hi : ReadFrom r st v i)
    (hk : ReadFrom r st w k) :
    CompatibleNodes r (confirmedReadAtCut r v i) (confirmedReadAtCut r w k) := by
  obtain ⟨x, hx, hix⟩ := hi.below sleepy
  obtain ⟨z, hz, hkz⟩ := hk.below sleepy
  exact (CompatibleNodes.below sleepy.clean
    (sleepy.compatible_of_le svc hi.honest hz hkz hx).symm hix).symm

end Consensus.EpbsGoldilocks

end

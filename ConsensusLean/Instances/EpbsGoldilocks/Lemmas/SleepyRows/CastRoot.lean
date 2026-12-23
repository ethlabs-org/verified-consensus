module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotViable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedRows
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ChildBinds
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FinalizedCases
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastLocks
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore

/-! # The call-time finalized block of a Sleepy cast is comparable with the proposal

At an honest HEAD cast, the finalized block `F` of the cast's frame (the cast store's, not a cut's)
is comparable with a node compatible with every node confirmed from the start on before the cast.
`F` is below the store's justified block `J` (`cache_invariants`). If `J` is above the start's
height, an attestation signed while honest and released before the cast names it (`J_honest_att`),
so it is comparable with the node (`compatible_of_attestation_before_cast`). Otherwise `F` is at or
below the block of the start (`StartsAt.low`).

That finalized block extends the caster's finalized block at the start of the event
(`castFrame_root_above_cut`): the cast reads the frame of the FG store replayed to its log index
(`acCall_frame_eq_replay`), whose finalized block only moves up within the event
(`finalized_anc_fgBeforeCall`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
  {s₀ : Start}

/-- **The cast frame's root extends the event-start finalized block.** -/
theorem castFrame_root_above_cut (clean : CleanRun r) {v : V} {j : Nat}
    (hjl : j < r.2.events.length) (hvh : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a) :
    RunExtends r ⟨(Reads.atCut r v j).node.fg.F.root, .pending⟩ ⟨q.frame.F.root, .pending⟩ := by
  have hv := clean.1
  obtain ⟨qs, hqs, hall⟩ := Family.tallies_event_frame hv v j
  have hq' : q ∈ qs := by
    simp only [Reads.talliesAt, hqs, List.length_append, Nat.add_sub_cancel, List.take_append,
      List.take_length, Nat.sub_self, List.take_zero, List.append_nil] at hq
    exact List.mem_reverse.mp hq
  obtain ⟨e, he, ℓ, hc, -, hfr⟩ := hall q hq' a ha
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp he
  have hfe := acCall_frame_eq_replay hp hc
  have hplen : p ≤ (eventLog r v j).length := (List.getElem?_eq_some_iff.mp hp).1.le
  have hcut : HonestCut r v (j + 1) := ⟨hjl, hvh⟩
  have hsub : ∀ k ≤ p, (fgBeforeCall r v j k).tree ⊆ HonestBlocks r := fun k _ _ hX =>
    honestBlocks_of_cut hv hcut ((fgBeforeCall_sub_atCut (Nat.lt_succ_self j)).1 hX)
  have hanc := finalized_anc_fgBeforeCall hplen hsub
  have hR := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v j)).1
  have hFj : (Reads.atCut r v j).node.fg.F ∈ HonestBlocks r :=
    hsub 0 (Nat.zero_le _) (by
      simp only [fgBeforeCall, List.take_zero, List.foldl_nil]
      exact (Goldilocks.Store.cache_invariants _ _ _ _ hR).1)
  have h := runExtends_pending_of_anc
    (honestChildBinds_iff.mpr (honestChildBinds_of_run hv clean.2)) hFj hanc .pending
  rw [hfr, hfe]
  exact h

/-- **The call-time finalized block compares with a node compatible with every node confirmed from
the start on**, at its exact status. A justified block
above the start's height is named by an honest attestation, whose entry is below a node confirmed
before the cast. A lower one finalizes at or below the block of the start. -/
theorem cast_root_compatible_with_origin (sleepy : SleepyFrom r s₀) {v : V} {j : Nat}
    (hj : j < r.2.events.length) (hy : r.2.point.HonestAt v (evtTime r j))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a) {x : Node}
    (hP : ∀ c, EventFrom r s₀ j c → CompatibleNodes r x c) :
    CompatibleNodes r x ⟨q.frame.F.root, .pending⟩ := by
  have hv := sleepy.clean.1
  obtain ⟨st, hr, _, hfr, _, hhi, _, _, _⟩ := Family.castStore_in_cut hq ha
  have hsub := hhi.trans (store_subset_honestBlocks hv (Nat.succ_le_of_lt hj) hy)
  obtain ⟨hFm, hJm, hFJ, -⟩ := Goldilocks.Store.cache_invariants _ _ _ st hr
  rw [hfr]
  rcases Nat.lt_or_ge s₀.height st.hj with hh | hh
  swap
  · have hlow := sleepy.start.low (Fintype.card_pos_iff.mpr ⟨v⟩) st
      (HonestCut.honestStore_of_subset hv ⟨hj, hy⟩ hr hhi) hh
    exact CompatibleNodes.below sleepy.clean (hP _ .start) hlow
  have hJ : CompatibleNodes r x ⟨st.J.root, .pending⟩ := by
    obtain ⟨W, -, b, -, hon, hbh, hbJ⟩ := ProtocolBlocks.J_honest_att hr
      (certRows_inEvent sleepy.1 sleepy.fail ⟨hj, hy⟩ hr hhi) hh
    obtain ⟨i, hi, hsign, hhon⟩ := honestRow_iff.1 hon
    obtain ⟨t, o, hs, ho, hm⟩ := signAt_released hsign
    exact hbJ ▸ compatible_of_attestation_before_cast sleepy.clean sleepy.start hP hs ho hm hbh hi
      hhon
  have hCB := honestChildBinds_iff.mpr (honestChildBinds_of_run hv sleepy.clean.2)
  have hline := runExtends_pending_of_anc hCB (hsub hFm) (Goldilocks.Anc.mono hsub hFJ) .pending
  rcases hJ with hxJ | hJx
  · exact run_extends_total sleepy.clean hxJ hline
  · exact Or.inr (runExtends_trans hline hJx)

/-- `cast_root_compatible_with_origin` at a proposal. -/
theorem castRoot_comparable (hrun : SleepyFrom r s₀) {v : V} {j : Nat}
    (hjl : j < r.2.events.length) (hvh : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a) {B₀ : Beacon (Fintype.card V)}
    (hP : ∀ x, EventFrom r s₀ j x → CompatibleNodes r x ⟨B₀.root, .pending⟩) :
    NodesComparable r ⟨q.frame.F.root, .pending⟩ ⟨B₀.root, .pending⟩ :=
  nodesComparable_iff.mpr
    (cast_root_compatible_with_origin hrun hjl hvh hq ha fun c hc => (hP c hc).symm).symm

end Consensus.EpbsGoldilocks

end

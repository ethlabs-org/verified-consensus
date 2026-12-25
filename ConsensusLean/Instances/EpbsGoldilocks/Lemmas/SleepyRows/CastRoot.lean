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
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.LineViability
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

/-! # The call-time finalized block of a Sleepy cast is comparable with the proposal

At an honest HEAD cast, the finalized block `F` of the cast's frame (the cast store's, not a cut's)
is comparable with a node compatible with every node confirmed from the start on before the cast:
`F` is at or below one of these (`SleepyFrom.finalized_from`).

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
the start on**, at its exact status (`SleepyFrom.finalized_from`). -/
theorem cast_root_compatible_with_origin (sleepy : SleepyFrom r s₀) {v : V} {j : Nat}
    (hj : j < r.2.events.length) (hy : r.2.point.HonestAt v (evtTime r j))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a) {x : Node}
    (hP : ∀ c, EventFrom r s₀ j c → CompatibleNodes r x c) :
    CompatibleNodes r x ⟨q.frame.F.root, .pending⟩ := by
  obtain ⟨st, hr, _, hfr, _, hhi, _, _, _⟩ := Family.castStore_in_cut hq ha
  obtain ⟨c, hc, hFc⟩ := sleepy.finalized_from ⟨hj, hy⟩ hr hhi
    (certRows_inEvent sleepy.1 sleepy.fail ⟨hj, hy⟩ hr hhi)
  rw [hfr]
  exact CompatibleNodes.below sleepy.clean (hP c hc) hFc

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

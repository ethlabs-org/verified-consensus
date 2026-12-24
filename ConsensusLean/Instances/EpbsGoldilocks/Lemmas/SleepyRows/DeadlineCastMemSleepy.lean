module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineOlderEvents
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.CastRoot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Adopt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ParentHighRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FrameHeaders
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Read
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotViable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReaderBatch

/-! # The proposal is in a Sleepy deadline cast frame

The Sleepy supplier of `DeadlineCastMem`, as the healthy `proposal_mem_cast_frame` with the pre-stop
service in place of `NetService`. The cast's finalized block is below the proposal
(`deadline_cast_floor_sleepy`): it is comparable with it (`castRoot_comparable`, given the earlier
events compatible, `deadline_events_compatible`), and not strictly above it, since the post-event
finalized block is not past the proposal (`floorNotPast_of_run`). The proposer's acceptance reaches
the caster by the deadline, its last restart being before the slot (`head_cast_restarts`), so the
proposal is in the call store, and above its finalized block it is in the cast frame. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
  {s₀ : Start}

/-- **The proposal is in an honest deadline cast frame of its slot**, in a Sleepy run, when every
event before the cast is compatible with it. -/
theorem deadline_cast_mem_sleepy {i : Nat} {B : Beacon (Fintype.card V)}
    (hB : SleepyProposal r s₀ i B) {y : V} {j : Nat} {q : Tally (Fintype.card V)}
    {h : HeadVote (Fintype.card V)} (hc : DeadlineCast r B y j q h)
    (hP : ∀ x, EventFrom r s₀ j x → CompatibleNodes r x ⟨B.root, .pending⟩) :
    B ∈ q.frame.tree := by
  have hrun := hB.run
  have ⟨hv, hnc⟩ := hrun.clean
  have hpos := proposed_slot_pos hB.proposed
  have hit := proposed_evtTime hB.proposed
  have hBh := honestProposal_mem_honestBlocks hv hnc hB.honest hpos
  -- the cast event and its call store
  obtain ⟨p, e, ℓ, hpe, -, -, hf⟩ := cast_call_store hv hc.tally hc.emits
  obtain ⟨⟨-, hjl, -⟩, hjt, -⟩ := head_cast_sends hv hc.tally hc.emits
  have hjy : r.2.point.HonestAt y (evtTime r j) := hjt ▸ hc.honest
  have hcut : HonestCut r y (j + 1) := ⟨hjl, hjy⟩
  have hsubH := fgBeforeCall_honestBlocks hv (p := p) hjl hjy
  have hreach := reachable_fgBeforeCall (r := r) y j p
  have hFh := hsubH (Goldilocks.Store.cache_invariants _ _ _ _ hreach).1
  -- the cast frame's finalized block is below the proposal
  have hcmp := castRoot_comparable hrun hjl hjy hc.tally hc.emits hP
  rw [show q.frame.F.root = (fgBeforeCall r y j p).F.root by rw [hf]; rfl] at hcmp
  have hFpost := (fgBeforeCall_F_anc (r := r) y p (Nat.lt_succ_self j)).2.mono
    (store_subset_honestBlocks hv hjl hjy)
  have hfloor : Goldilocks.Anc (HonestBlocks r) (fgBeforeCall r y j p).F B := by
    rcases nodesComparable_iff.mp hcmp with h1 | h1
    · exact honest_anc_of_runExtends hv hnc h1 hFh rfl hBh rfl
    · have heq := floorNotPast_iff.mp (floorNotPast_of_run hv hnc B) y (j + 1) hjl hjy (by
          change evtTime r j ≤ 4 * r.1.ΔAC * ((B.slot + 1 : Nat) : Int) + _
          rw [hjt, hc.time]
          change 4 * r.1.ΔAC * (B.slot : Int) + _ ≤ _
          push_cast; linarith [r.1.ΔAC_pos])
        ((honest_anc_of_runExtends hv hnc h1 hBh rfl hFh rfl).trans hFpost)
      rw [← heq]
      exact hFpost
  -- service brings the proposer's acceptance to the caster before the cast call
  have hBst := relayed_mem hv hB.service hB.ready.2.2.1
    (proposal_own_accept hv hnc hB.honest hpos).1 hjy (List.getElem?_eq_some_iff.mp hpe).1
    (hc.due hv (max_le hit.le (hrun.start.gst.trans (slotStart_le hB.after.le)))) hfloor
  rw [hf]
  exact ⟨B, ⟨hBst, ProtocolBlocks.anc_of_anc_universe hreach (honestBlocks_coherent hrun.clean)
    hsubH hfloor hBst⟩, (store_honest_erased hv hcut
      ((fgBeforeCall_tree_bounds (r := r) y j p).2 hBst)).2⟩

variable (ep V) in
/-- **The events before a deadline cast of a held proposal's slot are compatible with it**
(`deadline_events_compatible`'s statement). -/
def DeadlineEventsCompatible : Prop :=
  ∀ {r : (epbsSystem ep V).Run} {st i C y j q h}, SleepyProposal r st i C →
    DeadlineCast r C y j q h → ∀ x, EventFrom r st j x → CompatibleNodes r x ⟨C.root, .pending⟩

theorem deadlineEventsCompatible_iff : DeadlineEventsCompatible ep V ↔
  ∀ {r : (epbsSystem ep V).Run} {st i C y j q h}, SleepyProposal r st i C →
    DeadlineCast r C y j q h →
    ∀ x, EventFrom r st j x → CompatibleNodes r x ⟨C.root, .pending⟩ := Iff.rfl

/-- **The Sleepy supplier of `DeadlineCastMem`, from the earlier events' compatibility.** -/
theorem deadlineCastMem_sleepy_of_compatible (hP : DeadlineEventsCompatible ep V) :
    SleepyDeadlineFamily ep V DeadlineCastMem :=
  sleepyDeadlineFamily_iff.mpr fun hB => deadlineCastMem_iff.mpr fun hc =>
    deadline_cast_mem_sleepy hB hc (deadlineEventsCompatible_iff.mp hP hB hc)

/-- **The earlier events of every Sleepy deadline cast are compatible with its proposal**
(`deadline_events_compatible`). -/
theorem deadlineEventsCompatible_sleepy : DeadlineEventsCompatible ep V :=
  deadlineEventsCompatible_iff.mpr fun hB hc => by
    obtain ⟨⟨-, hjl, -⟩, hjt, -⟩ := head_cast_sends hB.run.clean.1 hc.tally hc.emits
    exact deadline_events_compatible hB hjl (hjt.trans hc.time).le hc.earlier

end Consensus.EpbsGoldilocks

end

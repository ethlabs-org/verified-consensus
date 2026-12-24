module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Adopt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Read
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReaderBatch

/-! # The cast witness of a Sleepy deadline cast

The Sleepy supplier of `DeadlineCastWitness` (`deadlineCastWitness_sleepy`): `castWitness_of_ready`
with the proposal in the cast frame (`DeadlineCastMem`) and the FULL ancestors of the proposal ready
in every input keeping the cut's payload receipts (`deadline_full_line_ready_sleepy`, the Sleepy
analogue of `cast_fullLine_ready_of_floor_at`: the proposal's line is stored by the caster before
the deadline, and accepting its ancestry supplied the samples). -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks Model Family

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
  {s₀ : Start}

/-- **FULL ancestors of the proposal are ready at a Sleepy deadline cast**, in every input that
keeps the cut's envelopes and payload observations. -/
theorem deadline_full_line_ready_sleepy {i : Nat} {B : Beacon (Fintype.card V)}
    (hB : SleepyProposal r s₀ i B) {y : V} {j : Nat} {q : Tally (Fintype.card V)}
    {h : HeadVote (Fintype.card V)} (hc : DeadlineCast r B y j q h) (hMem : B ∈ q.frame.tree) :
    let L := (Reads.atCut r y j).node.ac
    ∀ A : State (Fintype.card V), (∀ x ∈ L.envelopes, x ∈ A.envelopes) →
      (∀ x ∈ L.observations, x ∈ A.observations) →
      ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨B.root, .pending⟩ →
        ReadyPayload C A.holds (fun E => ∃ τ < q.time,
          (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id := by
  have ⟨hv, hnc⟩ := hB.run.clean
  obtain ⟨p, e, ℓ, hp, -, -, hf⟩ := cast_call_store hv hc.tally hc.emits
  obtain ⟨⟨-, hjl, -⟩, hjt, -⟩ := head_cast_sends hv hc.tally hc.emits
  have hjy : r.2.point.HonestAt y (evtTime r j) := hjt ▸ hc.honest
  -- the frame witness puts `B` above the actual call's floor
  have hfloor : Anc (HonestBlocks r) (fgBeforeCall r y j p).F B := by
    rw [hf] at hMem
    obtain ⟨D, ⟨hD, hFD⟩, hDB⟩ := hMem
    have hDe := (store_honest_erased hv ⟨hjl, hjy⟩
      ((fgBeforeCall_tree_bounds (r := r) y j p).2 hD)).2
    exact (hDe.symm.trans hDB) ▸ hFD.mono (fgBeforeCall_honestBlocks hv hjl hjy)
  have hdl := hc.due hv (max_le (proposed_evtTime hB.proposed).le
    (hB.run.start.gst.trans (slotStart_le hB.after.le)))
  obtain ⟨a, haj, hacc, ht⟩ := relayed_accept hv hB.service hB.ready.2.2.1
    (proposal_own_accept hv hnc hB.honest (proposed_slot_pos hB.proposed)).1 hjy
    (List.getElem?_eq_some_iff.mp hp).1 hdl hfloor
  have ht' : r.2.cutTime (a + 1) < q.time := hjt ▸ ht.trans_le hdl
  intro L A hEnv hObs C hC hpath
  obtain ⟨-, -, P, u', τ, hP, hPu, -, hτ, hτle⟩ :=
    full_line_observations hv hjl (Nat.succ_le_of_lt haj) hc.tally (Family.accept_tree hv hacc)
      hEnv hObs hC hpath
  exact ⟨P, ⟨u', hPu⟩, hP, τ, hτle.trans_lt ht', hτ⟩

/-- **The Sleepy supplier of `DeadlineCastWitness`**, from the membership family. -/
theorem deadlineCastWitness_sleepy (mem : SleepyDeadlineFamily ep V DeadlineCastMem) :
    SleepyDeadlineFamily ep V DeadlineCastWitness :=
  sleepyDeadlineFamily_iff.mpr fun hB => ⟨fun hc => by
    have hMem := deadlineCastMem_iff.mp (sleepyDeadlineFamily_iff.mp mem hB) hc
    exact castWitness_of_ready hB.run.1.1 hB.honest hc.tally hc.emits hc.slot hc.time hc.honest hMem
      (deadline_full_line_ready_sleepy hB hc hMem)⟩

end Consensus.EpbsGoldilocks

end

module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedMsgs
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SelectionStableProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogStep

/-! # The regular update at the first call of an awake tick event -/

public section

namespace Consensus.EpbsGoldilocks.CallLog

open Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- The local state of `y` at the start of its tick at `t` at event `j`. -/
private noncomputable abbrev clocked (r : (epbsSystem ep V).Run) (y : V) (j : Nat) (t : Time) :
    Local ep (Model.pubOf r.1) :=
  (Model.protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore j y).st t
    (Model.mempool r.2.inbox y t)

/-- A tick at a public time logs a `.toFG` call. -/
theorem exists_toFG_call (hv : r.2.ExecutionValid) {y : V} {j : Nat} {t : Time}
    (he : r.2.events[j]? = some (.tick y t)) (hpub : r.1.ΔAC ∣ t) :
    ∃ e ∈ eventLog r y j, ∃ ℓ, e.origin = .duty .attest ∧ e.cut = .ac ℓ ∧ ℓ.call = .toFG := by
  have hw := hv.tick_awake y t (List.mem_of_getElem? he)
  obtain ⟨(pre : List Duty), hds, -⟩ := FGProjection.Calls.duties_split (E := r.1) (ep := ep)
    (Fintype.card_pos_iff.mpr ⟨y⟩) t
  let start : EngineNode ep r.1 := ⟨clocked r y j t, (r.2.stateBefore j y).seen⟩
  let mid := (runDutiesLog r.2 y start pre).1.1
  have hmid : mid.st.time = t := by
    obtain ⟨-, -, h⟩ := nodeStepOn_tickPre r ((nodeLift_true _).on fun _ => True).toStep y he hw
      trivial hds trivial
    rw [tickPre_eq] at h
    exact (congrArg (fun x => x.1.st.time) (runDutiesLog_state r.2 y start pre)).trans h
  have hp : (params mid.st).toParams.IsPublic mid.st.time := by
    rw [hmid]
    exact hpub
  let e := acEntry (.duty .attest) mid.st.key mid.st.node mid.st.time .toFG
  have hact : e ∈ (actLog mid.st .attest).2 := by
    classical
    unfold actLog
    rw [ite_eq_right (not_not_intro hp)]
    dsimp only
    split <;> try split
    all_goals exact List.mem_cons_self
  have hsel : r.2.ownKey y ∈ r.2.sel ((Model.protoOf (epbsFamily ep) r.1).role .attest) := by
    change r.2.ownKey y ∈ r.2.sel .fg
    rw [show r.2.sel .fg = Finset.univ from hv.selValid .fg]
    exact Finset.mem_univ _
  have hduty : e ∈ (dutyStepLog r.2 y mid .attest).2 := by
    simp only [dutyStepLog, hsel, ↓reduceIte]
    exact List.mem_append_left _ hact
  refine ⟨e, ?_, _, rfl, rfl, rfl⟩
  simp only [eventLog, he, tickLog, hw, ↓reduceIte]
  refine List.mem_append_left _ ?_
  rw [hds]
  exact mem_foldLog_middle _ _ _ _ _ hduty

end Consensus.EpbsGoldilocks.CallLog

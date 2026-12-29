module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimeStatements
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedMsgs
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.CatchUp

public section

/-! # A ready proposer proposes

A validator that is selected for a positive slot and ready at its start releases a proposal of that
slot. Nothing is asked of the other validators. -/

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

open Blocks
open Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run}

/-- A ready validator selected at a positive slot releases a proposal of that
slot. This uses the readiness window, not Healthy participation. -/
theorem exists_proposed_of_ready {s : Nat} {k : Fin (Fintype.card V)}
    (hs : 0 < s) (hk : k ∈ r.2.sel (.proposer s)) (hv : (epbsSystem ep V).Valid r)
    (hr : ReadyRead ep r (r.2.key k) (slotStart r s)) :
    ∃ i B, Proposed ep r i B ∧ B.proposer = k ∧ B.slot = s := by
  exact ready_proposer_proposes hv hs hk hr

end Consensus.EpbsGoldilocks

end

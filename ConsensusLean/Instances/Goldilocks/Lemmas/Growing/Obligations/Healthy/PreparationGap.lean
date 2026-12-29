module
public import ConsensusLean.Instances.Goldilocks.Milestones.Contract
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.RunCommittee
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.Foundation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.ConfirmationLocks
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolAt
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.DeclaredVoteTransfer
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Opponents
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.MergedOpponents
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.DeclaredVotes
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.HandlerCuts
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Tick
import ConsensusLean.Lemmas.Model.Constant
import ConsensusLean.ProtocolBlocks.Lemmas.Arithmetic.ProposerGap
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Engine.Transport
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Service.Inclusion

public section

/-! # A ready duty produces a proposal

A designated proposer that is ready at the start of its slot, and honest through the duty's hold,
proposes at the start of the slot. -/

namespace Consensus.Goldilocks.Obligations.Growing

open AsChainShape Simulation Blocks Shape

variable (S : Setup) (A : HealthyAssumptions S) (V : Type) [Fintype V] [DecidableEq V]

/-- A ready designated duty produces a proposal at its slot start, by a proposer ready there and
honest through the duty's hold, for a readiness duration `c` that covers the catch-up. -/
theorem duty_proposal_at (run : (Sys (goldilocks S) V).Run)
    (hn : 1 ≤ Fintype.card V)
    (hv : (Sys (goldilocks S) V).Valid run) (hnc : ¬ run.2.HashCollision)
    {c : Time} (hc : Regimes.catchUp (S.params (Model.pubOf run.1) hn) ≤ c)
    {s : Nat} {hold : Time} (hs : 0 < s)
    (hth : (S.params (Model.pubOf run.1) hn).ts s ≤ run.2.horizon)
    (hduty : HonestReadyIn run.2.point run.2.key (fun s => run.2.sel (.proposer s)) s
      c
      ((goldilocks S (Model.pubOf run.1)).skel.grid.slotTime s) hold) :
    ∃ k P, runProposer S run.2 hn s ∈
        honestKeysAt S run.2 ((S.params (Model.pubOf run.1) hn).ts s + hold) ∧
      (simTraceAt S run.2 hn).ProposesAt (runProposer S run.2 hn s) k P ∧
      (simTraceAt S run.2 hn).time k = (S.params (Model.pubOf run.1) hn).ts s ∧
      P.slot = s ∧
      Regimes.Growing.ReadyAt (simTraceAt S run.2 hn) (honestKeysAt S run.2)
        c (runProposer S run.2 hn s)
        ((S.params (Model.pubOf run.1) hn).ts s) := by
  have htime : (goldilocks S (Model.pubOf run.1)).skel.grid.slotTime s =
      (S.params (Model.pubOf run.1) hn).ts s := by
    change (s : Time) * (4 * run.1.ΔAC) = 4 * run.1.ΔAC * s
    ring
  have hmem : runProposer S run.2 hn s ∈ run.2.sel (.proposer s) := by
    rw [runProposer_eq S run.2 hn]
    split
    · exact Finset.min'_mem _ _
    · exact absurd hduty.1 ‹_›
  obtain ⟨hR, hH⟩ := hduty.2 _ hmem
  rw [htime] at hR hH
  have hnode := ready_transport_at S run.2 hn hv hth hR
  rw [show run.2.ownKey (run.2.key (runProposer S run.2 hn s)) =
    runProposer S run.2 hn s from run.2.key.symm_apply_apply _] at hnode
  obtain ⟨k, P, hP, ht⟩ := Regimes.Growing.ready_proposer_proposes_at
    (simTraceAt_goldilocksRun S run.2 hn hv) (noCollRun_simTraceAt S run.2 hn hv hnc) hs
    ⟨hnode.1, fun t ht hts => hnode.2 t (le_trans (max_le_max_left _
      (by linarith)) ht) hts⟩
  refine ⟨k, P, (mem_honestKeysAt_iff S run.2 _ _).2 hH, hP, ht, ?_, hnode⟩
  have h := ht.symm.trans hP.2.2
  rw [(S.params (Model.pubOf run.1) hn).slotTime_eq] at h
  have := (AC.ts_le_iff _).1 h.le
  have := (AC.ts_le_iff _).1 h.ge
  omega

end Consensus.Goldilocks.Obligations.Growing

end

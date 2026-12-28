module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.CorrectnessEdges
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.RunMapReadPoint
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.SleepyWindows
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Layer1
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.GoldilocksLocal
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.GoldilocksReadPoint
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.ReadPoint
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.FinalReads
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.FinalWindowSupply
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.HealedReadAncestry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.LocalRows
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.PreparationPremises
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.RegimeTransport
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.ResetHealBudget
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.RunMapRepresentation
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.RunTransport
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.HealthyFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Layer1Proofs
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.SignGap
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The Goldilocks local claim suppliers

`goldilocks_localClaimSuppliers`: for any local supplier `C` at its data equations
(`GoldilocksLocalData`), the canonical run map of a valid engine run supplies every row of
`LocalClaimSuppliers` at the endpoint contract `K S A`, with `C` carried along the run map's signer
(`goldilocksRunMap_signer`), the outage policy `goldilocksOutagePolicy` and the stored read context
`goldilocksStoredReadContext`. Each field is its proved row. -/

namespace Consensus.Goldilocks.Generic

open AsChainShape Shape Blocks Simulation Obligations SleepyLayer1
open Consensus.Model (pubOf)

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The sleepy suppliers of a valid Goldilocks run**, for every setup, every contract with the
sleepy numbers and any local supplier at its data equations. -/
theorem goldilocks_sleepyClaimSuppliers (S : Setup) {L : Contract ProgressReq}
    (hL : SleepyNumbers S L) {E : Env V}
    (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (hv : rho.ExecutionValid)
    {fgHold : Time} (C : ACCorrectLocal (goldilocksNode (S.params (pubOf E) hn))
      (fun v => v.val) fgHold) {G Rg : Nat}
    (hdata : GoldilocksLocalData (S.params (pubOf E) hn) C (S.sign (pubOf E)) G Rg) :
    SleepyClaimSuppliers (goldilocksRunMap S rho hn hv)
      ((goldilocksRunMap_signer S rho hn hv).symm ▸ C) L
      (goldilocksOutagePolicy S rho hn hv) (goldilocksStoredReadContext S rho hn hv) := by
  have hsg := (goldilocksRunMap_signer S rho hn hv).symm
  have hcast := fun (Q : ∀ s, ACCorrectLocal (goldilocksNode (S.params (pubOf E) hn))
      s fgHold → Prop) (h : Q _ C) => ACCorrectLocal.cast_signer hsg C Q h
  have hΔ : (S.params (pubOf E) hn).Δ = E.ΔAC := rfl
  have hfields := hcast (fun _ C => C.θ = 1 / 2 ∧ C.committeeLook = 5 * E.ΔAC)
    ⟨hdata.θ, hΔ ▸ hdata.committeeLook⟩
  exact
  { run :=
      { run := fun hv' => by
          rw [hcast (fun _ C' => C'.run.Run = C.run.Run) rfl, hdata.healing.1.1,
            goldilocksRunMap_committee, goldilocksRunMap_proposer, goldilocksRunMap_digest,
            goldilocksRunMap_honest, goldilocksRunMap_trace]
          exact (goldilocksRunInterface_run_iff _).1 (goldilocksRunInterface_run_at S rho hn hv')
        no_collision := (goldilocksRunMap_transport S rho hn hv).no_collision }
    regime := goldilocks_regimeTransport S hL rho hn hv C hdata hsg
    reads := goldilocksRunMap_readRepresentation S rho hn hv
    honestReads := goldilocksRunMap_honestReadTransport S rho hn hv
    coherent := goldilocksRunMap_coherent S rho hn hv
    engineRead := goldilocksRunMap_engineReadPoint S rho hn hv
    localRead := hcast (fun _ C => LocalReadPoint C) (goldilocks_localReadPoint C hdata.healing.1)
    sleepyProposal := goldilocksRunMap_proposal_coverage S rho hn hv C hdata
    sleepyRead := goldilocksRunMap_readSafety S rho hn hv C hdata
    sleepyWindows := goldilocks_sleepy_window_supply S E rho hn hv L _
      (hfields.1.trans hL.θ.symm) (by rw [hfields.1]; norm_num) (by rw [hfields.1]; norm_num)
      (by
        rw [hfields.2]
        change _ = (L.params.committeeAhead : Time) * E.ΔAC
        rw [hL.committeeAhead]; norm_num)
    outageRead := hcast (fun _ C => OutageReadPoint C) (goldilocks_outageReadPoint C hdata)
    progress := goldilocks_proposalProgressTransport S rho hn hv
    sleepyWitness := goldilocks_sleepyProposalWitness S hL rho hn hv C hdata hsg
    outage := goldilocks_outageTransport S rho hn hv L
    recovery := goldilocks_outageRecoveryBinding S hL hn _ C hdata hsg
    outageService := goldilocks_outageServiceSupply S L rho hn hv C hdata hsg
    resilience := goldilocksRunMap_resilienceTipTransport S rho hn hv
    storedRead := goldilocksRunMap_storedReadTransport S rho hn hv }

/-- **The suppliers of a valid Goldilocks run**, for any quorum rule and any local supplier at its
data equations. -/
theorem goldilocks_localClaimSuppliers (S : Setup) (A : HealthyAssumptions S) {E : Env V}
    (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (hv : rho.ExecutionValid)
    {fgHold : Time} (C : ACCorrectLocal (goldilocksNode (S.params (pubOf E) hn))
      (fun v => v.val) fgHold)
    (hdata : GoldilocksLocalData (S.params (pubOf E) hn) C (S.sign (pubOf E))
      A.signGap A.releaseGap) :
    LocalClaimSuppliers (goldilocksRunMap S rho hn hv)
      ((goldilocksRunMap_signer S rho hn hv).symm ▸ C) (K S A) (FinalLed S A V ⟨E, rho⟩)
      (goldilocksOutagePolicy S rho hn hv) (goldilocksStoredReadContext S rho hn hv) := by
  have hsg := (goldilocksRunMap_signer S rho hn hv).symm
  have hcast := fun (Q : ∀ s, ACCorrectLocal (goldilocksNode (S.params (pubOf E) hn))
      s fgHold → Prop) (h : Q _ C) => ACCorrectLocal.cast_signer hsg C Q h
  have hθK : (K S A).params.θ = 1 / 2 := by norm_num [Params.standard]
  have hΔ : (S.params (pubOf E) hn).Δ = E.ΔAC := rfl
  have hfields := hcast (fun _ C => C.θ = 1 / 2 ∧ C.look = 5 * E.ΔAC ∧
      C.committeeLook = 5 * E.ΔAC ∧ C.catchUp = 12 * E.ΔAC - 1 ∧ C.hold = E.ΔAC)
    ⟨hdata.θ, hΔ ▸ hdata.look, hΔ ▸ hdata.committeeLook, hΔ ▸ hdata.catchUp,
      hΔ ▸ hdata.hold⟩
  have hfgR : (K S A).params.slowDelay + 6 + A.releaseGap ≤ 4 * S.δt := by
    have h1 := A.fgDelay_val
    have h2 := A.fgSlots_releaseGap_signGap_le
    have h3 := A.two_le_fgSlots
    change (A.fgDelay : Nat) + 6 + A.releaseGap ≤ 4 * S.δt
    omega
  have hgap := releaseGapAt_of_assumptions A (pubOf E) hn
  have hheal : ∀ cap idx, 13 ≤ (K S A).params.heal cap idx := fun cap idx => by
    have h1 := healthyHeal_ge_reset S A cap idx
    change 13 ≤ (healthyHeal S A cap idx : Nat)
    omega
  exact
  { goldilocks_sleepyClaimSuppliers S (sleepyNumbers S A) rho hn hv C hdata with
    outputValidity := goldilocksRunMap_outputValidity S rho hn hv
    chains := by
      rw [show (goldilocksRunMap S rho hn hv).chain =
          fun st B => blocksTo st.fg.blocks (B.slot + 1) B from
        funext₂ (goldilocksRunMap_chain S rho hn hv), goldilocksRunMap_header]
      exact goldilocks_chainRepresentation _
    honestChains := goldilocksRunMap_honestChainReads S rho hn hv
    healthyRead := hcast (fun _ C => HealthyReadPoint C) (goldilocks_healthyReadPoint C hdata)
    deadlines := goldilocks_claimDeadlineFit S A rho hn hv C hdata hsg
    proposalWitness := goldilocks_proposalWitnessRefinement S A rho hn hv C hdata hsg
    deadlinePremises := by
      rw [hdata.fgHold_eq]
      exact goldilocks_deadlinePremisesSupply S rho hn hv (K S A) hgap
        (by norm_num [Params.standard]) hfgR (hheal .final)
    finalWindow := by
      rw [hfields.2.2.2.1, hfields.2.2.2.2]
      exact goldilocks_finalWindowSupply S A rho hn hv
    finalReads := goldilocks_finalReadTransport S rho hn hv _
    preparation := by
      rw [hdata.fgHold_eq]
      exact goldilocks_preparation_premises_supply S rho hn hv (K S A) hgap
        (by norm_num [Params.standard]) hfgR
        (fun cap idx _ => hheal cap idx)
    resetBudget := goldilocks_resetHealBudgetSupply S A rho hn hv C hdata hsg
    healedAncestry := goldilocks_healedReadAncestry S A rho hn hv }

/-- What the stock rule adds: the bounds on the number of faulty validators give the facts about the
rule, and two quorums share a third of the validators. -/
theorem goldilocks_fixedSetSuppliers (S : Setup) [S.Stock] (A : HealthyAssumptions S) {E : Env V}
    (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (hv : rho.ExecutionValid)
    {fgHold : Time} (C : ACCorrectLocal (goldilocksNode (S.params (pubOf E) hn))
      (fun v => v.val) fgHold)
    (hdata : GoldilocksLocalData (S.params (pubOf E) hn) C (S.sign (pubOf E))
      A.signGap A.releaseGap) :
    FixedSetSuppliers (goldilocksRunMap S rho hn hv)
      ((goldilocksRunMap_signer S rho hn hv).symm ▸ C) (K S A) where
  healthy _ := goldilocks_healthyFacts (by norm_num [Params.standard])
  sleepy := goldilocks_sleepyFaultyFail S rho hn hv (K S A) (by norm_num [Params.standard])
  outage := goldilocks_outageFaultyFail S rho hn hv (K S A) (by norm_num [Params.standard])
  accountability := goldilocks_actualReadAccountability _ _
    (ACCorrectLocal.cast_signer (goldilocksRunMap_signer S rho hn hv).symm C
      (fun _ C => ∀ cm proposer dg H tr, C.run.Run cm proposer dg H tr →
        ∃ ini, Growing.GoldilocksRun proposer dg H tr ini)
      fun cm proposer dg H tr h => by
        rw [hdata.healing.1.1] at h
        exact ⟨_, h.1⟩)
  accountableFraction := goldilocks_accountableFractionFit S A hn

end Consensus.Goldilocks.Generic

end

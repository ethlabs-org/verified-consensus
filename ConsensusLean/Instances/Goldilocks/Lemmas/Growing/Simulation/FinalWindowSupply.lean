module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.RunMap
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.ClaimTransports
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Concrete.Final
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Run
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.HealedReadAncestry
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.HealthyFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.SignGap

public section

/-! # Final-window production at the advertised Goldilocks binding -/

namespace Consensus.Goldilocks.Simulation

open AsChainShape Shape Blocks Generic Obligations

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The extracted anchors jointly supply the final production window and its evidence. -/
theorem goldilocks_finalWindowSupply (S : Setup) (A : HealthyAssumptions S) {E : Env V}
    (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (hv : rho.ExecutionValid) :
    FinalWindowSupply (goldilocksRunMap S rho hn hv) (K S A) (FinalLed S A V ⟨E, rho⟩)
      (12 * E.ΔAC - 1) E.ΔAC := by
  classical
  intro hv' hc idx gst t hhealthy hp hm hb hr
  let Q : Growing.FinalQueryAt S A V :=
    { run := ⟨E, rho⟩, hn := hn, index := idx, gst := gst, query := t,
      valid := hv', noCollision := hc, led := hp,
      healthy := healthyFacts_iff.1 hhealthy,
      mature := hm, bounded := hb, reader := hr }
  obtain ⟨W, hslack, hrunW, hsteps⟩ := Growing.final_window_extract_at S A V Q
  have hrun := simTraceAt_goldilocksRun S rho hn hv'
  have h0 := W.timely.first
  have htime (i : Nat) (hi : i ∈ W.leaders) :
      Q.trace.time (W.cut i) = Q.params.ts (W.block i).slot := by
    rw [(W.proposals i hi).2.2, Q.params.slotTime_eq]
    rfl
  have hhold (i : Nat) (hi : i ∈ W.leaders) : (W.block i).proposer ∈ Q.keys
      (Q.trace.time (W.cut i) + E.ΔAC) := by
    obtain ⟨p, dg, g, a, b, _, _, hP, _, _⟩ := W.anchorRun_iff.mp hrunW
    obtain ⟨hh, _, _, _, _, _, _, _, _, _, hs, hpr, _⟩ := hP i hi
    rw [htime i hi, hs, hpr]
    exact hh
  have hready (i : Nat) (hi : i ∈ W.leaders) : ReadyCut Q.trace Q.keys (12 * E.ΔAC - 1)
      (W.block i).proposer (W.cut i) := by
    refine ⟨(W.ready i hi).1, fun τ hlo hhi => (W.ready i hi).2 τ ?_ hhi⟩
    have hdur := Growing.final_catchUp_le_cDur_at S A V Q
    apply le_trans (max_le_max_left 0 ?_) hlo
    change Q.trace.time (W.cut i) - _ - 1 ≤ Q.trace.time (W.cut i) - _ - 1
    change 12 * E.ΔAC - 1 ≤ _ at hdur
    linarith
  let W' : FinalProductionWindow (goldilocksRunMap S rho hn hv) (12 * E.ΔAC - 1) E.ΔAC t
      (t + ((K S A).params.latency .final idx : Time) * E.ΔAC) :=
    { start := W.start, leaders := W.leaders, gap := A.finalSlots, gap_two := A.two_le_finalSlots,
      timely := W.timely, last := W.last, last_mem := W.last_mem, le_last := W.le_last,
      block := W.block, cut := W.cut, slots := W.slots,
      proposals := by simpa only [goldilocksRunMap_trace] using W.proposals,
      ready := by simpa only [goldilocksRunMap_trace, goldilocksRunMap_honest] using hready,
      honest_hold := by simpa only [goldilocksRunMap_trace, goldilocksRunMap_honest] using hhold,
      fresh := by simpa only [goldilocksRunMap_trace] using W.fresh,
      bounded := by simpa only [goldilocksRunMap_trace] using W.bounded,
      publication := by simpa only [goldilocksRunMap_trace] using hslack }
  have hroot : (W.block 0).root ≠ Q.params.genesisRoot := by
    exact (Compose.accept_facts (hrun.upTo (hrun.time_nonneg (W.cut 0))).toLocalRun
      (W.ready 0 h0).1 ((RunTrace.upTo_acceptAt _).mpr ⟨le_rfl, W.accepted 0 h0⟩)).2.2.2
  have hengine : rho.point.Ready ((Sys (goldilocks S) V).cDur (K S A) ⟨E, rho⟩)
      (rho.key (W.block 0).proposer) (Q.trace.time (W.cut 0)) := by
    refine ⟨?_, fun τ hlo hhi => ?_⟩
    · have hh := (W.ready 0 h0).1
      rw [mem_honestKeysAt_iff S rho] at hh
      rw [min_eq_left ((W.bounded 0 h0).trans Q.bounded)] at hh
      simpa only [EnvPoint.HonestAt, Model.Run.point] using hh
    · have hh := (W.ready 0 h0).2 τ hlo hhi
      exact ((simTraceAt_awake_bounds S rho hn _ τ).mp hh).1
  refine ⟨W', hroot, ?_, ?_⟩
  · simpa only [goldilocksRunMap_validator, goldilocksRunMap_trace] using hengine
  · simp only [FinalHeightSupply, goldilocksRunMap_trace, goldilocksRunMap_honest]
    exact ⟨W.accepted, W.chain,
      fun i hi j hj h => Growing.anchorStepAt_iff.mp (W.anchorSteps_iff.mp hsteps i hi j hj h)⟩

end Consensus.Goldilocks.Simulation

end

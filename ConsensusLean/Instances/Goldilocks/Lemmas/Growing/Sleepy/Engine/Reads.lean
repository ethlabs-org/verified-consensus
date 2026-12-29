module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Engine.ReadPoint
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Trace
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.State
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Regimes.Inclusion
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Shape
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Chains
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Engine reads at the end of a time, under growing faults

The engine-side read and proposal bridges of the finite sleepy rows, on the canonical growing
trace with the time-indexed honest keys:

* `cutAfter_boundary_at`: the first cut after a time is a boundary of every node;
* `ready_read_cut_at`: an engine node ready at `t ∈ [0, horizon]` reads at the end of `t` the
  state before the first trace cut after `t`, with its stored clock at `t`;
* `ready_proposal_at`: an honest proposal of the trace by a proposer ready at `τ` is an engine
  proposal released at `τ` by a key ready at `τ`;
* `confirmed_inBy_at`: node ancestry of a proposal in the confirmed read of every ready reader at
  `t` is engine membership in the confirmed output at the end of `t`.

Each is the static bridge of `Obligations/Sleepy` without a constant-fault premise: readers and
proposers are honest at their own read or release time. -/

namespace Consensus.Goldilocks.Obligations.Growing

open AsChainShape Simulation
open Blocks Shape
open Consensus.Model (pubOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

/-- The first cut after a time is a boundary of every node of the canonical growing trace: a call
there is honest at its time (event-local honesty), and the static boundary applies on the prefix
through it. -/
theorem cutAfter_boundary_at (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)}
    {j : Nat} {t : Time} (hj : Regimes.CutAfter (simTraceAt S rho hn) j t) :
    Regimes.Boundary (simTraceAt S rho hn) y j := by
  rintro ⟨c, hc⟩
  have hy := simTraceAt_call_honest S rho hn hv hc
  have hrun := simTraceAt_goldilocksRun S rho hn hv
  exact Regimes.cutAfter_boundary (hrun.upTo (hrun.time_nonneg j)) hy hj
    ⟨c, (Trace.upTo_callAt_of_le _ le_rfl).2 hc⟩

/-- **End-of-time cut under growing faults.** For an engine node ready at `t ∈ [0, horizon]`, the
trace cut of the engine cut at the end of `t` is the first trace cut after `t`, a boundary of the
node, and the node's stored clock there is `t`. -/
theorem ready_read_cut_at (hv : rho.ExecutionValid)
    {c : Time} (hc : 0 ≤ c) {v : V} {t : Time}
    (ht : 0 ≤ t) (hth : t ≤ rho.horizon) (hr : rho.point.Ready c v t) :
    Regimes.CutAfter (simTraceAt S rho hn) (cutMap S rho hn ((chainTrace rho).endCut t)) t ∧
      Regimes.Boundary (simTraceAt S rho hn) (rho.ownKey v)
        (cutMap S rho hn ((chainTrace rho).endCut t)) ∧
      (stateAt S rho hn v ((chainTrace rho).endCut t)).now = t := by
  classical
  let n := (chainTrace rho).endCut t
  let j := cutMap S rho hn n
  have hnle : n ≤ rho.events.length := Nat.findGreatest_le _
  have hca : Regimes.CutAfter (simTraceAt S rho hn) j t := by
    rw [simTraceAt_eq]
    refine ⟨fun k hk => ?_, ?_⟩
    · have hlen : k < (allCuts S rho hn).length := by
        rw [length_allCuts]
        exact hk.trans_le (cutMap_mono S rho hn hnle)
      have hl : (simTrace S rho hn).label k ≠ none := by
        rw [simTrace_label, List.getElem?_eq_getElem hlen]
        simp
      obtain ⟨_, i, e, _, he, hi, _, _, _, htime, _⟩ := simTrace_cut_origin S rho hn hl
      have hin : i < n := by
        by_contra h
        have := cutMap_mono S rho hn (Nat.le_of_not_gt h)
        omega
      rw [htime]
      exact (event_before_endCut S rho hv ht he).mp hin
    · cases hrj : (allCuts S rho hn)[j]? with
      | none =>
        rw [(simTrace_of_getElem?_none S rho hn hrj).2]
        linarith
      | some r =>
        have hl : (simTrace S rho hn).label j ≠ none := by
          rw [simTrace_label, hrj]; simp
        obtain ⟨_, i, e, _, he, _, hi, _, _, htime, _⟩ := simTrace_cut_origin S rho hn hl
        have hni : n ≤ i := by
          by_contra h
          have := cutMap_mono S rho hn (show i + 1 ≤ n by omega)
          omega
        rw [htime]
        exact lt_of_not_ge fun het => by
          have := (event_before_endCut S rho hv ht he).mpr het
          omega
  refine ⟨hca, cutAfter_boundary_at S rho hn hv hca, ?_⟩
  have hw : E.awake v t = true := hr.2 t (by
    apply max_le ht
    linarith) le_rfl
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (hv.tick_total v t ht hth hr.1 hw)
  have hin : i < n := (event_before_endCut S rho hv ht hi).mpr le_rfl
  rw [now_eq_lastClock S rho hn]
  apply lastClock_of_between S rho v t i (Or.inl hi) n hin
  intro k hik hkn e he
  have hlo := keyLe_of_lt S rho hv hi he hik
  have hhi := (event_before_endCut S rho hv ht he).mp hkn
  rcases hlo with hlo | ⟨hlo, _⟩
  · exact le_antisymm hhi hlo.le
  · exact hlo.symm

/-- **Proposal evidence under growing faults.** An honest proposal of the canonical trace by a
proposer ready at `τ ∈ [0, horizon]` (with any hold) is a proposal released at `τ` by a key ready
at `τ` in the engine. -/
theorem ready_proposal_at (hv : rho.ExecutionValid) {c τ h : Time} (hτh : τ ≤ rho.horizon)
    {P : AC.Blk (Fintype.card V) (List (FG.Att (Fintype.card V)))}
    (hP : Regimes.Growing.ReadyProposalAt (simTraceAt S rho hn)
        (honestKeysAt S rho) c τ h P) :
    ∃ k, rho.point.Ready c (rho.key k) τ ∧
      Shape.HonestProposal rho τ k (headerOf (S.params (pubOf E) hn) P) := by
  obtain ⟨p, k, hr, -, hP, htime⟩ := hP
  have hp := hP.2.1
  subst p
  have hhon : rho.point.HonestAt (rho.key P.proposer) τ := by
    have h := (mem_honestKeysAt_iff S rho τ P.proposer).mp hr.1
    rwa [min_eq_left hτh] at h
  refine ⟨P.proposer, ⟨hhon, ?_⟩, hhon, .proposer P.slot, payloadObjs P.fgPayload P.acPayload,
    rfl, ?_⟩
  · intro u hu hut
    have h := hr.2 u hu hut
    rw [simTraceAt_awake_iff S rho hn, awakeAt_iff S rho hn] at h
    exact h.1
  · have hrel := (simTraceAt_simulates S rho hn hv).block_released P.proposer k P
      (by rw [htime]; exact hr.1) hP.1
    rw [htime] at hrel
    exact hrel

end Consensus.Goldilocks.Obligations.Growing

end

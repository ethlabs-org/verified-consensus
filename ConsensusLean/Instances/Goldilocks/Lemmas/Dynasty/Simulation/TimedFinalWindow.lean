module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedFinalDelivery
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalAnchors
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Dynasty.FinalProgress

open Shape Goldilocks.AsChainShape Blocks
open Consensus.Goldilocks.Dynasty.Simulation

variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V}

/-- The actual final query supplies every timed-delivery premise for native
admission of an accepted ready anchor. Only the ancestry condition used by
cache adoption remains; no carrier, clock or honest-prefix supplier is needed. -/
theorem final_anchor_admitted (Q : FinalQueryAt S A V cfg)
    {B : Blk Q.params} {k : Nat}
    (ha : Q.trace.AcceptAt B.proposer k B)
    (hh : Regimes.Growing.ReadyAt Q.trace Q.keys Q.duration B.proposer (Q.trace.time k))
    (hb : Q.trace.time k + Q.params.Δ ≤ Q.deadline)
    (hFB : Anc (Q.trace.HonestBlocksAt (fun u => {z | Q.run.2.key z ∉ Q.run.2.faultyAt u}))
      ((nativeTrace S cfg.epochOf
        Q.run.2 Q.hn).state Q.readerKey Q.readerCut).fg.F B) :
    ∃ j < Q.readerCut,
      (nativeTrace S cfg.epochOf
        Q.run.2 Q.hn).CallAt Q.readerKey j (.fg (.block B true)) := by
  have hnet : Q.run.2.log.PSync Q.run.2.point Q.gst :=
    (Model.sysOf_delivers_iff _ _ _ _).mp Q.healthy.1
  have hx : Q.run.2.key B.proposer ∉ Q.run.2.faultyAt (Q.trace.time k) := by
    have hhor : Q.trace.time k ≤ Q.run.2.horizon := by
      have haw := projectedTrace_awake_of_call S
        cfg.epochOf Q.run.2 Q.hn Q.valid ⟨_, ha⟩
      exact ((nativeTrace_awake_iff S _ Q.run.2 Q.hn _ _).mp
        ((projectedTrace_awake S _ Q.run.2 Q.hn _ _).mp haw)).2.2
    have hmem := hh.1
    rw [Q.mem_keys] at hmem
    rwa [min_eq_left hhor] at hmem
  have hq := final_query_after_ready Q.toHealthyQueryAt
  change max (max Q.gst 0 + 19 * Q.run.1.ΔAC + 1) 0 ≤ Q.query at hq
  have hΔ := Q.run.1.ΔAC_pos
  have hq' := (le_max_left (max Q.gst 0 + 19 * Q.run.1.ΔAC + 1) 0).trans hq
  have hd : Q.query ≤ Q.deadline := by
    have h := Q.reserve
    have hn : 0 ≤ (((goldilocksContract A (contract_coefficients S A)).params.latency
      .final Q.index : Nat) : Time) := Int.natCast_nonneg _
    exact le_trans (le_add_of_nonneg_right (mul_nonneg hn hΔ.le)) h
  have hr : Q.run.2.point.Ready Q.duration (Q.run.2.key Q.readerKey) Q.deadline := by
    simpa only [HealthyQueryAt.readerKey, Equiv.apply_symm_apply] using Q.ready
  apply accepted_ready_reader_accepts_at_boundary S cfg.epochOf
    Q.run.2 Q.hn Q.valid Q.noCollision hnet Q.cut_bound Q.deadline_bounded hx ha
    (by change Q.run.1.ΔAC ≤ 19 * Q.run.1.ΔAC + 1; linarith) hb
    (by change max 0 Q.gst + Q.run.1.ΔAC ≤ Q.deadline
        rw [max_comm 0 Q.gst]; linarith) hr
  exact hFB

/-- The actual final reader's entire native prefix is bounded by its deadline;
its stored cache and output therefore need no external honest-prefix supplier. -/
theorem final_reader_prefix (Q : FinalQueryAt S A V cfg) :
    (∀ q < Q.readerCut, Q.trace.time q ≤ Q.deadline) ∧
      Q.run.2.key Q.readerKey ∉ Q.run.2.faultyAt Q.deadline := by
  refine ⟨?_, ?_⟩
  · exact fun q hq => projectedTrace_prefix_before_boundary S
      cfg.epochOf Q.run.2 Q.hn Q.valid Q.cut_bound hq
  · change Q.run.2.key (Q.run.2.key.symm Q.reader) ∉
      Q.run.2.faultyAt (Q.run.2.cutTime Q.cut)
    rw [Equiv.apply_symm_apply]
    exact Q.ready.1

end Consensus.Goldilocks.Dynasty.FinalProgress

end

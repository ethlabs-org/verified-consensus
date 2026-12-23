module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.FinalWindowDefs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Network.PSync
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.HealedC4
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.HSSharedOfQuery
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The carrier of the last anchor is processed by the deadline, under growing faults

`carrier_processed_of_honest_at`, the premise `hcarrier` of
`final_window_extract_of_gap_delayed_at`: every node ready at the deadline processes an honest
proposal of a slot `s` by the deadline, when `query < t_s` and `t_s + Δ ≤ deadline`. The proposer
accepts its block at `t_s`, and the reset service delivers it to the node's tick at the public time
`t_s + Δ`. -/

namespace Consensus.Goldilocks.Obligations.Growing
open AsChainShape Simulation Obligations
open Blocks Shape

variable (S : Setup) (A : ContractAssumptions S) (V : Type) [Fintype V] [DecidableEq V]

/-- **The carrier of an honest proposal is processed by the deadline**, under growing faults. -/
theorem carrier_processed_of_honest_at (Q : FinalQueryAt S A V) :
    ∀ s P, Healing.Growing.HonestProposalRun Q.trace Q.keys
      (runProposer S Q.run.2 Q.hn) s P → Q.query < Q.params.ts s →
      Q.params.ts s + Q.params.Δ ≤ Q.deadline →
      ∀ y, Regimes.Growing.ReadyAt Q.trace Q.keys
        ((Sys (goldilocks S) V).cDur (K S A) Q.run) y Q.deadline →
      ∃ j, Q.trace.BlockCallAt y j P ∧ Q.trace.time j ≤ Q.deadline := by
  intro s P hP hq hD y hy
  have hrun := simTraceAt_goldilocksRun S Q.run.2 Q.hn Q.valid
  have hs := FinalQueryAt.hsSharedUpTo_at Q
  obtain ⟨k, hk⟩ := proposesAt_of_honestProposalRun_at hrun hP
  have hmem := proposer_mem_of_proposesAt_at hrun hP hk
  obtain ⟨hacc, -, -⟩ := accept_of_proposesAt_at hrun hs.noColl hmem hk
  have htk : Q.trace.time k = Q.params.ts s := by
    rw [hk.2.2, honestProposalRun_slot_at hP, Q.params.slotTime_eq]; rfl
  have hΔ : 0 < Q.params.Δ := Q.params.toParams.hΔ
  have hg : AC.gbar Q.gst ≤ Q.query :=
    (le_add_of_nonneg_right (mul_nonneg (Int.natCast_nonneg _) hΔ.le)).trans Q.mature
  have hg0 := AC.gbar_nonneg Q.gst
  have hb := hD.trans Q.bounded
  have hyt : y ∈ Q.keys (Q.params.ts s + Q.params.Δ) := hrun.antitone hD hy.1
  obtain ⟨j, _, _, hne, hcs, -⟩ := hrun.tick_of_awake y (Q.params.ts s + Q.params.Δ) hyt
    (by linarith) ⟨4 * (s : Int) + 1, by simp only [AC.ACParams.ts]; ring⟩
    (hs.awake y _ hyt (by linarith) hb)
  obtain ⟨hn, hj, -, -, hl⟩ := hcs 0 (List.length_pos_of_ne_nil hne)
  simp only [Nat.add_zero] at hn hj hl
  have hmax : max (Q.trace.time k) Q.gst = Q.params.ts s := by
    rw [htk]; exact max_eq_left (by linarith [AC.le_gbar Q.gst])
  obtain ⟨i, hij, -, hc, -⟩ := hs.sync.block _ k P hmem (Or.inl hacc) y j (hj ▸ hyt) ⟨_, hn, hl⟩ (by
    rw [hmax, hj]
    refine (Compose.deadline_le_of_restarts (a := Q.params.ts s)
      (fun r hr hrest => ?_) _ _).trans_eq (by rw [max_self])
    have hrt := (hrun.time_mono hr).trans hj.le
    linarith [hs.noRestart y r (hrun.antitone hrt hyt) hrest (hrt.trans hb)])
  exact ⟨i, hc, ((hrun.time_mono hij).trans hj.le).trans hD⟩

end Consensus.Goldilocks.Obligations.Growing

end

module
public import ConsensusLeanTest.Outage.Attack.Holder
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Concrete.Endpoint
public import ConsensusLean.Lemmas.Shape.Trace
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Endpoint.Outputs
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Chains
import all ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.RunMap
import all ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.SleepyWindows
import all ConsensusLean.Instances.Goldilocks.Lemmas.Generic.ClaimReductionEdges
import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.OutageSupply
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # On a run in an outage, an awake honest node votes for the block of a stable transaction

`votes_keep_stable`, for every run of Goldilocks in its outage regime. -/

namespace Consensus.Goldilocks.Attack

open AsChainShape Obligations Obligations.Growing Generic Simulation Compose.Growing
open Blocks Shape
open Consensus.Model (pubOf)

variable {S : Setup} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

theorem votes_keep_stable [S.Stock] (A : ContractAssumptions S)
    (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision) {T b₀ b₁ : Time}
    (hout : (Sys (goldilocks S) V).Outage (shapeProgress (goldilocks S) V).toExternal (K S A)
      T b₀ b₁ ⟨E, rho⟩) (hh : b₀ ≤ rho.horizon) {u w : V}
    (hu : rho.point.Ready ((Sys (goldilocks S) V).cDur (K S A) ⟨E, rho⟩) u T)
    (hw : ∀ t, rho.point.HonestAt w t ∧ E.awake w t = true) {x : Tx}
    (hx : x ∈ ((Model.sysOf schema (compiled (goldilocks S)) V).trace ⟨E, rho⟩).readAt
      .confirmed u T) :
    ∃ X ∈ ((simTraceAt S rho hn).state (rho.ownKey u)
        (cutMap S rho hn ((chainTrace rho).endCut T))).fg.tree,
      X.root ≠ (S.params (pubOf E) hn).genesisRoot ∧ x ∈ decodeTxs X.input ∧
      ∀ k e, HVoteAt (simTraceAt S rho hn) (honestKeysAt S rho) (rho.ownKey w) k e →
        b₀ ≤ (simTraceAt S rho hn).time k → (simTraceAt S rho hn).time k < b₁ →
        AC.VoteExtends ((simTraceAt S rho hn).HonestBlocksAt (honestKeysAt S rho)) e.msg X := by
  obtain ⟨_, C, hC, h⟩ := localSuppliers S A rho hn hv
  have hfail := (goldilocks_fixedSetSuppliers S A rho hn hv C hC).outage hv T b₀ b₁ hout
  have votes : HolderVotes ((goldilocksRunMap_signer S rho hn hv).symm ▸ C) :=
    ACCorrectLocal.cast_signer (goldilocksRunMap_signer S rho hn hv).symm C
      (fun _ C => HolderVotes C) (holder_votes C hC)
  have hrun := h.run.run hv
  obtain ⟨hsvc, hgst⟩ := h.outageService hv hc T b₀ b₁ hout
  obtain ⟨hpop, hcom⟩ := h.outage.participation_local h.recovery hv hout
  obtain ⟨htimes, -⟩ := hout
  change 0 ≤ T ∧ T + ((K S A).params.lag : Time) * E.ΔAC ≤ b₀ ∧ b₀ ≤ b₁ ∧
    b₁ ≤ b₀ + ((K S A).params.budget : Time) * E.ΔAC at htimes
  obtain ⟨hT0, hlag, hb01, hbud⟩ := htimes
  have hcDur : 0 ≤ (Sys (goldilocks S) V).cDur (K S A) ⟨E, rho⟩ :=
    mul_nonneg (Int.natCast_nonneg _) E.ΔAC_pos.le
  have hTh : T ≤ rho.horizon := by
    have := mul_nonneg (Int.natCast_nonneg (K S A).params.lag) E.ΔAC_pos.le
    linarith
  obtain ⟨-, -, hpu, -⟩ := h.storedRead.end_read hv _ hcDur u T hT0 hTh hu
  have hi : (chainTrace rho).endCut T ≤ rho.events.length := Nat.findGreatest_le _
  have hhu := honest_endCut hT0 hu
  -- the block of the transaction
  rw [show ((Model.sysOf schema (compiled (goldilocks S)) V).trace ⟨E, rho⟩).readAt .confirmed u T =
    ledgerOf ((chainTrace rho).readAt .confirmed u T) by
      rw [ledgerTrace, Consensus.Trace.map_eq]; rfl] at hx
  obtain ⟨hd, hhd, hx⟩ := List.mem_flatMap.1 (List.mem_eraseDups.1 hx)
  rw [end_read_output_eq h.storedRead hv (h.reads.confirmed_tip .confirmed rfl) hcDur hT0 hTh hu]
    at hhd
  obtain ⟨X, hX, rfl⟩ := List.mem_map.1 hhd
  have hr := h.honestReads.reachable hv u _ hi hhu
  have htip := h.localRead.held _ _ _ _ _ hrun _ _ _ _ hpu.1
  rw [goldilocksRunMap_chain] at hX
  obtain ⟨hXt, hXa⟩ := mem_blocksTo hr htip hX
  have hsub : ((goldilocksRunMap S rho hn hv).trace.state
      ((goldilocksRunMap S rho hn hv).validator.symm u)
      ((goldilocksRunMap S rho hn hv).cut ((chainTrace rho).endCut T))).fg.tree ⊆
        (simTraceAt S rho hn).HonestBlocksAt (honestKeysAt S rho) := fun Z hZ =>
    let hr := h.engineRead.honest hv u _ hi hhu
    ⟨_, _, _, hr.2.2.1, hr.2.1.1, hr.1, hZ⟩
  have hval : (goldilocksRunMap S rho hn hv).validator (rho.ownKey w) = w :=
    rho.key.apply_symm_apply w
  have hwf : ∀ t, rho.ownKey w ∉
      (rho.faultyAt (min t rho.horizon)).preimage (goldilocksRunMap S rho hn hv).validator
        (goldilocksRunMap S rho hn hv).validator.injective.injOn := fun t hf =>
    (hw (min t rho.horizon)).1 (hval ▸ Finset.mem_preimage.1 hf)
  have hwH : ∀ t, rho.ownKey w ∈ (goldilocksRunMap S rho hn hv).honest t ∧ (0 ≤ t →
      t ≤ (goldilocksOutagePolicy S rho hn hv).point.horizon →
      (goldilocksOutagePolicy S rho hn hv).point.env.awake (rho.ownKey w) t = true) := fun t =>
    ⟨((goldilocksOutagePolicy S rho hn hv).binding.2.1 _ _).2 (hwf t),
    fun h0 h1 => decide_eq_true ⟨by rw [hval]; exact (hw t).2, h0, h1⟩⟩
  refine ⟨X, hXt, blocksTo_nonroot _ _ _ _ hX, hx, fun k e he hk hk1 => ?_⟩
  exact voteExtends_of_anc (votes hrun (h.run.no_collision hv hc)
    (goldilocksOutagePolicy S rho hn hv).binding hT0 (by rw [h.recovery.lag]; exact hlag) hb01
    (by rw [h.recovery.budget]; exact hbud) hh hsvc hgst hpop hcom hfail hpu.1 hwH he hk hk1)
    (hXa.mono hsub)

/-- An awake honest node has a cut at a time, by which it has made every call up to then. -/
theorem cut_after (A : ContractAssumptions S) (rho : Model.Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ Fintype.card V) (hv : rho.ExecutionValid) {w : V}
    (hw : ∀ t, rho.point.HonestAt w t ∧ E.awake w t = true) {t : Time} (h0 : 0 ≤ t)
    (ht : t ≤ rho.horizon) :
    ∃ i ≤ rho.events.length, rho.cutTime i ≤ t ∧
      ∀ k, (simTraceAt S rho hn).time k ≤ t → k < cutMap S rho hn i := by
  obtain ⟨_, C, hC, h⟩ := localSuppliers S A rho hn hv
  obtain ⟨-, hs, -⟩ := h.storedRead.end_read hv 0 le_rfl w t h0 ht ⟨(hw t).1, fun u _ _ => (hw u).2⟩
  refine ⟨(chainTrace rho).endCut t, Nat.findGreatest_le _,
    Nat.findGreatest_spec (P := fun i => rho.cutTime i ≤ t) (Nat.zero_le _) h0, fun k hk => ?_⟩
  by_contra hlt
  exact absurd (hs.trans_le (((simTraceAt_goldilocksRun S rho hn hv).time_mono
    (not_lt.1 hlt)).trans hk)) (lt_irrefl _)

end Consensus.Goldilocks.Attack
end

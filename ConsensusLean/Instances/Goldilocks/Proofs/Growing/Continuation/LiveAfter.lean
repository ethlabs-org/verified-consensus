module
public import ConsensusLean.Instances.Goldilocks.Milestones.Contract
public import ConsensusLean.Milestones.Continuation
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.Family
public import ConsensusLean.Instances.Goldilocks.Statements.Correct
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.TraceDefs
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Continuation.Live
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Continuation.Query
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Engine.Members
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Continuation.ConvictedRun
import ConsensusLean.Lemmas.Model.Handover
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Network.PSync
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Network.Transport
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Engine.Transport
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.NonfinalSuppliers
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ContractDefs
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.HSSharedRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.SignGap
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.NoColl
import ConsensusLean.Proofs.Behaviour.Main
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.StockFacts
import ConsensusLean.ProtocolBlocks.Lemmas.Arithmetic.ReadyDuration

public section

/-! # Continued liveness after the hand-over time

`continued_live_after_handover`: on a valid run that hands over at `T ≥ heal` with progress on
`[ready, horizon]`, the `TxLive` conclusion of `continuedLive` for every deadline after `T`, or the
run has a hash collision. Deadlines up to `T` are the healthy prefix's
(`continued_live_upTo_handover`).

Each query `q ≥ heal` with deadline `> T` is a confirmed query. Its proposal liveness
(`continued_proposal_live_at`) takes the seed and the read start `t₁` of the seeded invariant of
the hand-over query bounded at `T` (`handover_invariant_at`: `t_{r+k} ≤ t₁`, `t₁ + 8Δ + 1 ≤ heal ≤
q`), the reset service from partial synchrony (`acResetService_of_psync_at`), the slot counts from
`r` from the sleepy budget from `ready` (`sleepy_bounds_at`), the committee counts of the run's
committees `voteK` from `r` from the committee budget from `ready`
(`Handover.committeeSleepyOn_from_ready`, `committee_bounds_at`), conviction below a third on held
chains (`chainConvictedBelow_at`), all restricted to the deadline, and `ready ≤ t_r ≤ t₁ ≤ q` from
the seed's timing. The payload bridge for the deadlines after `T` (`proposalLive_txLive_above`)
gives the transaction reads. -/

namespace Consensus.Goldilocks

open AsChainShape Simulation
open Blocks Shape

/-- **Transactions get in by every deadline after the hand-over time**, on the compiled shape: the
part of `continuedLive` for the deadlines `t'` with `T < t'`. -/
theorem handover_live_after (S : Setup) [S.Stock] (A : ContractAssumptions S) {V : Type} [Fintype V]
    [DecidableEq V] {E : Env V} {rho : Model.Run (compiled (goldilocks S)) E}
    (hv : rho.ExecutionValid) (hx : ¬ rho.HashCollision) {gst T : Time}
    (hh : Handover (shapeLeaders S) (goldilocksAdvert A) rho gst T)
    {cap : Capability} (hcap : cap = .available ∨ cap = .stable) {g : schema.Id}
    (hg : schema.output cap = some g) {i : (goldilocksAdvert A).Idx}
    (hhT : healFrom (goldilocksAdvert A) rho cap i gst ≤ T)
    (hp : LedOn (shapeLeaders S) (goldilocksAdvert A) rho cap i
      (readyFrom (goldilocksAdvert A) rho gst) rho.horizon) :
    ∀ x t t', rho.point.SubmittedToSome x t →
      max t (healFrom (goldilocksAdvert A) rho cap i gst) + E.ΔAC +
        delays rho ((goldilocksAdvert A).params.latency cap i) ≤ t' → T < t' → t' ≤ rho.horizon →
      ∀ v, rho.point.Ready (delays rho (goldilocksAdvert A).params.catchUp) v t' →
        x ∈ (reads rho).readAt g v t' := by
  let Sy := Model.sysOf schema (compiled (goldilocks S)) V
  let K := goldilocksContract A (contract_coefficients S A)
  replace hv : Sy.Valid ⟨E, rho⟩ := hv
  replace hx : ¬ Sy.Excuse ⟨E, rho⟩ := hx
  replace hp : Sy.prog (shapeProgress (goldilocks S) V) K cap i (Sy.ready K gst ⟨E, rho⟩)
      rho.horizon ⟨E, rho⟩ := by
    rw [← shapeLeaders_progress]; exact hp
  have hg' : g = Out.confirmed := by
    rcases hcap with rfl | rfl <;> exact Option.some.inj hg.symm
  subst hg'
  have hsync : (Sy.log ⟨E, rho⟩).PSync (Sy.pt ⟨E, rho⟩) gst :=
    (Model.sysOf_delivers_iff _ _ _).2 hh.sync
  intro x t t' hsub hdt hTt hth v hv'
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hTh : T ≤ rho.horizon := hTt.le.trans hth
  have hΔ : (1 : Time) ≤ E.ΔAC := E.ΔAC_pos
  have hcD : Sy.cDur K ⟨E, rho⟩ = 19 * E.ΔAC := by
    simp only [Sy, K, System.cDur, Params.standard, Obligations.contract_coefficients_catchUp]
    change ((contract_catchUp S A : Nat) : Time) * E.ΔAC = _
    rw [Obligations.contract_catchUp_val]
    norm_num
  -- the seed, its read start `t₁` and the seeded invariant of the query bounded at `T`
  obtain ⟨h0, hb, hp'⟩ := Obligations.Growing.handover_query_at hn hv hx hcap hh hTh hhT
    ((shapeProgress (goldilocks S) V).mono
      le_rfl (hhT.trans hTh) hp)
  obtain ⟨r', σ, hseed, t₁, -, hdt₁, hlate, hinv⟩ :=
    Obligations.Growing.handover_invariant_at
      (Obligations.Growing.handoverQuery S A V hn hv hx hcap i hh hTh) h0 hb hp'
  have hnc := noCollRun_simTraceAt S rho hn (show rho.ExecutionValid from hv) hx
  -- the reset service through the horizon, from partial synchrony
  have hsvc := Obligations.Growing.acResetService_of_psync_at S rho hn hv hnc hh.sync
  -- the slot counts from `r'` through the horizon, from the sleepy budget from `ready`
  let sp := (S : Setup).params (Model.pubOf E) hn
  obtain ⟨hσT, hrσ, hgr⟩ : sp.ts σ + 8 * sp.Δ ≤ T ∧ r' + sp.k ≤ σ + 1 ∧
      max gst 0 + 20 * sp.Δ ≤ sp.ts r' := hseed.timing
  have hready : Sy.ready K gst ⟨E, rho⟩ = max gst 0 + 19 * E.ΔAC + 1 := by
    change max gst 0 + Sy.cDur K ⟨E, rho⟩ + 1 = _
    rw [hcD]
  have hlate' : t₁ + 8 * sp.Δ + 1 ≤ Sy.heal K cap i gst ⟨E, rho⟩ := hlate
  have hrk : sp.ts r' ≤ sp.ts (r' + sp.k : Nat) := Compose.ts_le_ts (sp := sp) (by omega)
  have hrT : sp.ts r' + sp.Δ ≤ T := by
    have h1 := Compose.ts_le_ts (sp := sp) (show r' ≤ σ by have := sp.two_le_k; omega)
    have : 0 ≤ sp.Δ := sp.toParams.hΔ.le
    linarith
  have hσr : Sy.ready K gst ⟨E, rho⟩ ≤ sp.ts r' + sp.Δ := by
    rw [hready]
    linarith
  have hhalf : rho.point.SleepyOn (1 / 2) (Regimes.catchUp sp)
      (5 * sp.Δ) (Sy.ready K gst ⟨E, rho⟩) rho.horizon := by
    have hs := hh.sleepyOn_from_ready hTh (by change (1 / 2 : ℚ) ≤ 1; norm_num)
    intro t ht htb
    refine ProtocolBlocks.half_ready_of_duration V _ ?_ (hs t ht htb)
    change 18 * E.ΔAC ≤ Sy.cDur K ⟨E, rho⟩
    rw [hcD]
    linarith
  have hB :=
    Obligations.Growing.sleepy_bounds_at S rho hn hv le_rfl hhalf hσr
      (le_max_of_le_left ((hσr.trans hrT).trans hTh))
  -- the committee counts from `r'` through the horizon, from the committee budget from `ready`
  have hKB : Compose.Growing.CommitteeBoundsFrom (simTraceAt S rho hn) (honestKeysAt S rho)
      (Obligations.Growing.voteK S rho) r' rho.horizon := by
    have hθ : (K.params.θ : ℚ) = 1 / 2 := rfl
    have hW : Sy.committeeAheadDur K ⟨E, rho⟩ = 5 * E.ΔAC := by
      change ((5 : Nat) : Time) * E.ΔAC = _
      norm_num
    refine Obligations.Growing.committee_bounds_at S rho hn hv
      (simTraceAt_goldilocksRun S rho hn hv)
      (fun _ ht _ => Obligations.Growing.mem_voteK_iff_selected S rho hn hv ht)
      (Obligations.Growing.voteK_nonempty S rho hn hv) hθ.ge
      (by change 8 * E.ΔAC ≤ Sy.cDur K ⟨E, rho⟩ + 1; rw [hcD]; linarith)
      hW.ge le_rfl (selected_eq (shapeLeaders_observes S) rho ▸
        hh.committeeSleepyOn_from_ready hθ.le (by change 5 ≤ 6; decide)) hσr
      (le_max_of_le_left ((hσr.trans hrT).trans hTh))
  -- the certificate facts: fewer than half faulty, and conviction below a third on held chains
  have hfail := Compose.Growing.SleepyKernel.faultyFail_of_two
    (simTraceAt_goldilocksRun S rho hn hv) hB.two
  have hagree := (Obligations.Growing.chainConvictedBelow_at S rho hn hv hh.convicted
    rho.horizon).certsAgree (simTraceAt_goldilocksRun S rho hn hv)
  -- the payload bridge for the deadlines after `T`
  change _ ∈ (Sy.trace ⟨E, rho⟩).readAt _ v t'
  rw [show Sy.trace ⟨E, rho⟩ = _ from ledgerTrace rho, Trace.map_eq]
  refine proposalLive_txLive_above (b := T + 1) hv (c₀ := contract_catchUp S A)
    (by rw [Obligations.contract_catchUp_val]; norm_num) (psync_of_sys hsync)
    (gst_le_heal K rho cap i gst) ?_ x t t' hsub hdt hTt hth v hv'
  intro q hq hTq hqh hrq
  let Q : Obligations.Growing.ConfirmedQueryAt S K V :=
    ⟨⟨E, rho⟩, hn, cap, hcap, i, gst, q, hv,
      hx, hqh, hrq⟩
  have hqb : Q.deadline ≤ rho.horizon := hqh
  have hsvc' : Healing.Growing.ACResetService Q.trace Q.keys gst := hsvc
  have hTQ : T ≤ Q.deadline := by
    change T ≤ q + (K.params.latency cap i : Time) * E.ΔAC
    exact (le_add_of_nonneg_right (by norm_num : (0 : Time) ≤ 1)).trans hTq
  exact Obligations.Growing.continued_proposal_live_at S A V Q hseed hTQ hsvc'
    (hfail.mono hqb) (hagree.mono hqb) (hB.mono hqb) (hKB.mono hqb)
    (hinv Q.deadline hTQ hsvc' (hfail.mono hqb) (hagree.mono hqb) (hKB.mono hqb)) hp
    (by change Sy.ready K gst ⟨E, rho⟩ ≤ q; rw [hready]; linarith) hdt₁
    (by change t₁ + 8 * sp.Δ ≤ q; linarith)

end Consensus.Goldilocks

end

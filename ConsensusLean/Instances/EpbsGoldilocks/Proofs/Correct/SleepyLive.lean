module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.StockStatements
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Inclusion
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Lemmas.Blocks.Facts
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadReceipt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Liveness
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Read
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Genesis
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant

/-! # Sleepy transaction liveness

The single-slot recurrence is applied after the transaction's ingress delay
(`nonfinal_proposal_window`).
The beacon input, unlike its builder payload, is read even at PENDING or EMPTY. -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Blocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run}

/-- **Transactions reach the confirmed output from `t₀` on**, in a run that is sleepy from a start
at or before `t₀`, with synchrony by then and honest leaders recurring from then on. -/
theorem txLive_of_start (hr : SleepyReadInputs ep V) {s₀ : Start} (sleepy : SleepyFrom r s₀)
    (hsvc : ACService r s₀.gst r.2.horizon) {g a₀ t₀ : Time}
    (hsync : ((epbsSystem ep V).log r).PSync ((epbsSystem ep V).pt r) g) (h0 : 0 ≤ t₀) (hg : g ≤ t₀)
    (hs₀ : 4 * r.1.ΔAC * s₀.slot ≤ t₀) (ha₀ : a₀ ≤ t₀)
    {cap : Capability} (hcap : cap = .available ∨ cap = .stable) {i : ℕ+}
    (hprog : (system ep V).prog (progress ep V) (epbsContract ep) cap i a₀ r.2.horizon r) :
    ((epbsSystem ep V).trace r).TxLive ((epbsSystem ep V).cDur (epbsContract ep) r) .confirmed t₀
      ((epbsSystem ep V).lat (epbsContract ep) cap i r) := by
  obtain ⟨hv, hexc⟩ := sleepy.clean
  intro x t u ⟨w, τ, hτ, hτt, hsub⟩ hu huh v hready
  have hΔ := r.1.ΔAC_pos
  have hle := le_max_right t t₀
  obtain ⟨j, B, hB, hpos, hts, hrd, hdl, hBin⟩ := nonfinal_proposal_window r hcap i hv hprog
    ((max_le (ha₀.trans hle) (h0.trans hle)).trans (le_add_of_nonneg_right hΔ.le)) hu huh
  have hte : evtTime r j = 4 * r.1.ΔAC * B.slot := proposed_time hB.1
  have hσ : s₀.slot < B.slot := by
    by_contra! h
    have h1 : 4 * r.1.ΔAC * (B.slot : Int) ≤ 4 * r.1.ΔAC * s₀.slot := slotStart_le (E := r.1) h
    linarith
  have hvu : ReadyRead ep r v u := ⟨by linarith, huh, hready⟩
  have hinc := heldProposalCoverage hr sleepy hsvc hB.1 hσ hrd (hte ▸ hB.2) hdl hvu
  obtain ⟨status, hon⟩ := onChain_of_runExtends ⟨hv, hexc⟩ hB.1 hvu hinc
  exact mem_readAt_of_onChain hpos hon (hBin ▸ tx_mem_mempool_of_ready hsync
    ⟨w, τ, hτ, hτt.trans (le_max_left t t₀), hsub⟩ (hg.trans hle) hts hrd)

/-- **Transactions reach the confirmed output of a sleepy run**, for any quorum rule. -/
theorem txLive_of_runSleepy (h : SleepyRowInputs ep V) (hr : SleepyReadInputs ep V)
    (hrun : RunSleepy r) {cap : Capability} (hcap : cap = .available ∨ cap = .stable) {i : ℕ+}
    (hprog : (system ep V).prog (progress ep V) (epbsContract ep) cap i 0 r.2.horizon r) :
    ((epbsSystem ep V).trace r).TxLive ((epbsSystem ep V).cDur (epbsContract ep) r) .confirmed 0
      ((epbsSystem ep V).lat (epbsContract ep) cap i r) :=
  txLive_of_start hr hrun.fromGenesis (h.service r hrun.clean.1 hrun.clean.2 hrun.sleepy)
    hrun.sleepy.1 le_rfl le_rfl (by simp) le_rfl hcap hprog

/-- **Sleepy transaction liveness** (`sleepyLive`), from the inputs of the other lanes. -/
theorem sleepyLive_of [ep.Stock] (h : SleepyRowInputs ep V) (hr : SleepyReadInputs ep V) :
    SleepyLive ep V := by
  intro cap g hcap hg i r hv ⟨hsl, hprog⟩
  have hgc : g = .confirmed := by
    rcases hcap with rfl | rfl <;> exact (Option.some.inj hg).symm
  subst hgc
  by_cases hexc : (epbsSystem ep V).Excuse r
  · exact Or.inr hexc
  · exact Or.inl (txLive_of_runSleepy h hr (runSleepy_of_sleepy ⟨hv, hexc⟩ hsl) hcap hprog)

end Consensus.EpbsGoldilocks.Correct

end

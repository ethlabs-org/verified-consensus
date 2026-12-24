module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.RunCommittee
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.FinalWindowDefs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.HSSharedOfQuery
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.Boundaries
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingLeaves
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.FinalDutyProposal
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.RunTransport
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Supply.Fields
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.FinalQueryTiming
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.BoundariesCover
import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingEdges
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.Preparation
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.HealingCut
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Arithmetic.HealingGrid

public section

/-! # The reset premises of a healthy query and the placement of a final one

Under growing faults, each node is honest at its own cut and the fault bound is per time:

* `reset_premises_of_proposal_gap_at`: from the shared HS premises of a healthy query at a
  forwarding delay `ΔF` and a vote latency `d`, and its honest-proposer gaps, a reset `a` with its
  finite premises through the bound;
* `final_reset_premises_of_shared_within_at`: for a final query with the pattern `[0, c, 2c, 3c]`,
  `2 ≤ c` and `3c ≤ δ_t`, that reset through the horizon and the placement of the window.

The reset bound, the horizon of the gap and the placement are the static
`final_reset_bounds_within`, the duties of the gap the static `final_query_duty`. -/

namespace Consensus.Goldilocks.Obligations.Growing
open AsChainShape Simulation Obligations
open Blocks Shape
open AC (gbar)

variable (S : Setup) (A : ContractAssumptions S) (V : Type) [Fintype V] [DecidableEq V]

/-- **The reset premises of a healthy query from its proposal gaps**: from the shared HS premises
through the bound at a forwarding delay `ΔF` and the contract's release hold, a vote latency `d`, a
signing calendar of gap `Gs`, and the honest-proposer gap of the index in every slot window up to
`B = ready + R·Δ + 5(d + Gs·Δ)`, a reset `a ≤ B` with its finite premises through the bound.

The reset is the healing supplier's real-time reset `Generic.exists_reset_within` at the
canonical supplier `goldilocks_ac_healing`, on the honest sets truncated after the bound; the
snapshot is the static `snapshot_of_awake` on the prefix through the bound. The drain of the reset
ends before the deep quarantine (`DeepAdmits` of the index), as `hbudget` pays the waits. -/
theorem reset_premises_of_proposal_gap_at
    (Q : HealthyPreparationQueryAt S A V) {ΔF d : Time} {Gs : Nat}
    (hs : Healing.Growing.HSSharedUpTo Q.trace Q.keys (digestOf S Q.run.2) Q.gst ΔF Q.bound
      ((A.releaseGap : Time) * Q.params.Δ))
    (hd0 : 0 ≤ d) (hlat : Generic.VoteLatencyAt Q.trace Q.keys d)
    (htimeout : 6 * Q.params.Δ + (d + (Gs : Time) * Q.params.Δ) + ΔF ≤
      4 * Q.params.Δ * (S.δt : Time))
    {sign : Fin Q.params.n → Time → Bool}
    (hcal : Q.trace.SignCalendarAt (runProposer S Q.run.2 Q.hn) (digestOf S Q.run.2) Q.keys sign)
    (hgap : SignGapAt Q.params.toParams sign Gs 0)
    (hδG : 3 + (Gs + 3) / 4 ≤ Q.params.toParams.fg.δt)
    (hbudget : 5 * d + 1 + (5 * (Gs : Time) + 8) * Q.params.Δ ≤
      (4 * (S.δt : Time) + 4 * ((Q.index : Nat) : Time) + 5 * (A.signGap : Time)) * Q.params.Δ)
    (hBb : Q.ready + (healthyResetCoeff S Q.index : Time) * Q.params.Δ +
      5 * (d + (Gs : Time) * Q.params.Δ) ≤ Q.bound)
    (hgp : ∀ s₀ N : Nat, Q.ready + 4 * Q.params.Δ ≤ Q.params.ts s₀ →
      Q.params.ts N + 2 * Q.params.Δ < Q.ready +
        (healthyResetCoeff S Q.index : Time) * Q.params.Δ + 5 * (d + (Gs : Time) * Q.params.Δ) →
      Generic.ProposalGap Q.trace Q.keys (runProposer S Q.run.2 Q.hn) Q.index s₀ N)
    (hcover : ∀ a T, Healing.Growing.ResetPremisesUpTo Q.trace Q.keys
        (runProposer S Q.run.2 Q.hn) (digestOf S Q.run.2) Q.gst ΔF a T
        (runCommittee S Q.run.2 Q.hn) (K S A).params.βK ((A.releaseGap : Time) * Q.params.Δ) →
      Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst T →
      Healing.drainTime Q.params a + 4 * Q.params.Δ ≤ T → T ≤ Q.bound →
      Healing.Growing.HighSourceCover Q.trace Q.keys Q.gst a Q.bound) :
    ∃ a, 0 ≤ a ∧ a ≤ Q.ready + (healthyResetCoeff S Q.index : Time) * Q.params.Δ +
        5 * (d + (Gs : Time) * Q.params.Δ) ∧
      Healing.Growing.ResetPremisesUpTo Q.trace Q.keys (runProposer S Q.run.2 Q.hn)
        (digestOf S Q.run.2) Q.gst ΔF a Q.bound (runCommittee S Q.run.2 Q.hn) (K S A).params.βK
        ((A.releaseGap : Time) * Q.params.Δ) := by
  classical
  have hΔ : 0 < Q.params.Δ := Q.params.toParams.hΔ
  have hrun := simTraceAt_goldilocksRun S Q.run.2 Q.hn Q.valid
  have hstart := simIni_eq_runStart S Q.run.2 Q.hn Q.valid ▸ hrun
  have hcf := committeeFaultsUpTo_of_healthyOn S Q.run.2 Q.hn Q.valid Q.healthy.committee
  have hfacts := runCommittee_facts S Q.run.2 Q.hn Q.valid
  have hpos := S.committeeSize_pos (Model.pubOf Q.run.1) Q.hn
  have hβ : (K S A).params.βK ≤ 1 / 2 := by rw [goldilocksContract_params_eq]; exact le_rfl
  have hready : Q.ready = AC.gbar Q.gst + 19 * Q.params.Δ + 1 := by
    change max Q.gst 0 + (((contract_coefficients S A).catchUp : Nat) : Time) * Q.params.Δ + 1 = _
    rw [contract_coefficients_catchUp, contract_catchUp_val]; rfl
  have hg0 := AC.gbar_nonneg Q.gst
  have hr0 : 0 ≤ Q.ready := by linarith
  have hcz := cutZ_fit_of_catchUp A V (contract_coefficients S A)
    (by rw [contract_coefficients_catchUp]; exact contract_catchUp_ge_sleepy S A) Q.run Q.hn Q.gst
  change Healing.cutZ Q.params.toParams Q.gst + Q.params.Δ + 1 ≤ max Q.ready 0 + 4 * Q.params.Δ
    at hcz
  rw [max_eq_left hr0] at hcz
  have hGD : (0 : Time) ≤ (Gs : Time) * Q.params.Δ := by positivity
  have hLD : (0 : Time) ≤ (healthyDrainLen S Q.index : Time) * Q.params.Δ := by positivity
  have hδD : (0 : Time) ≤ ((S.δt : Time) + ((Q.index : Nat) : Time)) * Q.params.Δ := by positivity
  have hRD : (healthyResetCoeff S Q.index : Time) * Q.params.Δ =
      16 * ((healthyDrainLen S Q.index : Time) * Q.params.Δ) +
        24 * (((S.δt : Time) + ((Q.index : Nat) : Time)) * Q.params.Δ) + 40 * Q.params.Δ := by
    rw [healthyResetCoeff_val]; push_cast; ring
  have hH : (Q.keys Q.bound).Nonempty := honestKeys_nonempty_of_committee hcf hβ
    (show AC.gbar Q.gst ≤ Q.bound by linarith)
    (by rw [runCommittee_card S Q.run.2 Q.hn Q.valid]; exact hpos)
  have hcatch := healthy_repair_catch_at S A V Q (by linarith)
  obtain ⟨j, hj, hjt⟩ := Healing.snapshot_of_awake
    (hrun.upTo (show 0 ≤ Q.bound by linarith)).toLocalRun
    (fun y hy t ht htb => ⟨hs.awake y t (hrun.antitone htb hy) ht htb, htb⟩) hH (by linarith)
  -- the reset of the healing supplier, under latency `d`
  have hgrid : ∀ s : Nat, Q.params.toParams.slotTime s = (s : Time) * (4 * Q.params.Δ) :=
    fun s => by rw [Q.params.slotTime_eq]; ring
  obtain ⟨R, O, hRd, hW, -, hG, -⟩ := Generic.goldilocks_ac_healing (sp := Q.params)
    (sign := sign) (G := Gs) (Rg := A.releaseGap) hδG
  have hRun : R.Run (runCommittee S Q.run.2 Q.hn) (runProposer S Q.run.2 Q.hn)
      (digestOf S Q.run.2) Q.keys Q.trace := by
    rw [hRd.1]
    exact ⟨hstart, hpos, runCommittee_ncard S Q.run.2 Q.hn Q.valid, hfacts, hcal, hgap⟩
  have hPr := Generic.premises_truncH (b := Q.bound)
    (sg := fun v : (goldilocksNode Q.params).Msg => v.val)
    (proposer := runProposer S Q.run.2 Q.hn) hcf hs.noColl
    ⟨hs.sync.deltaF, hs.sync.message, hs.sync.block, hs.sync.relay, hs.sync.signedRow,
      hs.sync.hold_le⟩ hs.awake
    ⟨Q.healthy.faulty, Q.healthy.pass, Q.healthy.agree, Q.healthy.entry⟩
    hrun.time_mono hcatch (fun y k hy hr hk => hs.noRestart y k hy hr hk)
    ((ProtocolBlocks.timeout_grid_equation _ hgrid).mpr hs.timeoutDelay)
    (ProtocolBlocks.slotLen_of_grid hgrid)
    ⟨j, hj, hjt⟩ hH
  -- the supplier's four-attempt bound is within the reset coefficient
  have hB4 : Q.ready + (16 * (healthyDrainLen S Q.index : Time) +
      24 * ((Q.params.toParams.δt + (Q.index : Nat) - 1 : Nat) : Time) + 52) * Q.params.Δ +
      4 * (d + (Gs : Time) * Q.params.Δ) ≤
      Q.ready + (healthyResetCoeff S Q.index : Time) * Q.params.Δ +
        5 * (d + (Gs : Time) * Q.params.Δ) := by
    have hρ : ((Q.params.toParams.δt + (Q.index : Nat) - 1 : Nat) : Time) =
        (S.δt : Time) + ((Q.index : Nat) : Time) - 1 := by
      have := Q.index.1.pos
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    rw [hρ, hRD]
    linarith
  obtain ⟨a, ha, hab⟩ := Generic.exists_reset_within O (Gp := (Q.index : Nat))
    (L := healthyDrainLen S Q.index) hβ hgrid hRun hPr hlat hd0 (by rw [hG]; exact htimeout)
    Q.index.1.pos (by rw [hW, healthyDrainLen_val]; change 2 * S.k + _ ≤ 2 * S.k + _ + 1; omega)
    (by linarith) hcz
    (fun s₀ N hs₀ hN => by
      rw [Q.params.slotTime_eq] at hs₀
      rw [hG, Q.params.slotTime_eq] at hN
      exact hgp s₀ N hs₀ (hN.trans_le hB4))
    (by rw [hG]; exact hB4.trans hBb)
  rw [hG] at hab
  replace hab := hab.trans hB4
  have ha0 : 0 ≤ a := by
    obtain ⟨⟨_, k, _, _, _, _, hka⟩, _⟩ := ha
    exact hka ▸ hrun.time_nonneg k
  refine ⟨a, ha0, hab, Healing.Growing.resetPremisesUpTo_of_reset_cover_at hstart hs.noColl hs.sync
    hs.awake hs.faulty hs.agree ha ha0 (hab.trans hBb) ⟨j, hj, hjt⟩ hcatch
    (Healing.Growing.noRestartUpTo_iff.mpr hs.noRestart) hs.timeoutDelay hH (hfacts hs.noColl) hβ
    hpos hcf (fun D hD => ?_) (hcover a)⟩
  have hadm := mul_le_mul_of_nonneg_right (Nat.cast_le (α := Time).2 (Q.index.2 D hD)) hΔ.le
  rw [healMargin_val] at hadm
  have hsa := (AC.ts_le_iff_le_slot Q.params ha0 _).2 le_rfl
  have hdr : Healing.drainTime Q.params a = Q.params.ts (Q.params.slot a : Int) +
      8 * ((S.k : Time) * Q.params.Δ) + 20 * Q.params.Δ := by
    rw [Healing.drainTime_eq, show Q.params.k = S.k from rfl]
    simp only [AC.ACParams.ts]; push_cast; ring
  push_cast at hadm
  linarith [ProtocolBlocks.lt_cutZ Q.params Q.gst]

/-- **The reset premises and the placement of a final query, at a forwarding delay `ΔF` and a
gap `c`**, under growing faults. -/
theorem final_reset_premises_of_shared_within_at
    (Q : FinalQueryAt S A V)
    {c : Nat} (hc2 : 2 ≤ c)
    (h3c : 3 * c ≤ S.δt) (hpat : (finalWindow A).offsets = [0, c, 2 * c, 3 * c]) {ΔF : Time}
    (hs : Healing.Growing.HSSharedUpTo Q.trace Q.keys
      (digestOf S Q.run.2) Q.gst ΔF
      Q.run.2.horizon ((A.releaseGap : Time) * Q.params.Δ))
    {d : Time} {L : Nat} (hd0 : 0 ≤ d) (hdL : d ≤ (L : Time) * Q.run.1.ΔAC)
    {Gs : Nat} (hGsA : Gs ≤ A.signGap)
    (hmature : (Sys (goldilocks S) V).heal (K S A) .final Q.index Q.gst Q.run +
      5 * (L : Time) * Q.run.1.ΔAC ≤ Q.query)
    (hlat : Generic.VoteLatencyAt Q.trace Q.keys d)
    (htimeout : 6 * Q.params.Δ + (d + (Gs : Time) * Q.params.Δ) + ΔF ≤
      4 * Q.params.Δ * (S.δt : Time))
    {sign : Fin Q.params.n → Time → Bool}
    (hcal : Q.trace.SignCalendarAt (runProposer S Q.run.2 Q.hn) (digestOf S Q.run.2) Q.keys sign)
    (hgap : SignGapAt Q.params.toParams sign Gs 0)
    (hδG : 3 + (Gs + 3) / 4 ≤ Q.params.toParams.fg.δt)
    (hd5 : 5 * d + 1 ≤ 20 * Q.params.Δ)
    (hcover : ∀ a T, Healing.Growing.ResetPremisesUpTo Q.trace Q.keys
        (runProposer S Q.run.2 Q.hn) (digestOf S Q.run.2) Q.gst ΔF a T
        (runCommittee S Q.run.2 Q.hn) (K S A).params.βK ((A.releaseGap : Time) * Q.params.Δ) →
      Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst T →
      Healing.drainTime Q.params a + 4 * Q.params.Δ ≤ T → T ≤ Q.run.2.horizon →
      Healing.Growing.HighSourceCover Q.trace Q.keys Q.gst a Q.run.2.horizon) :
    ∃ ΔR a : Time,
      Healing.Growing.ResetPremisesUpTo Q.trace Q.keys
        (runProposer S Q.run.2 Q.hn)
        (digestOf S Q.run.2) Q.gst ΔR a Q.run.2.horizon
        (runCommittee S Q.run.2 Q.hn) (K S A).params.βK ((A.releaseGap : Time) * Q.params.Δ) ∧
      max (max ((Sys (goldilocks S) V).ready (K S A) Q.gst Q.run) 0)
          ((finalGridAt
            S A V Q).slotTime
            (finalSeedMinAt
            S A V Q a) - 1) +
          ((((Q.index : Nat) + S.δt : Nat) : Time)) *
          (finalGridAt S A V
          Q).slotLen ≤
        Q.query + (finalGridAt
            S A V Q).slotLen := by
  have hD : 0 < Q.params.Δ := Q.params.toParams.hΔ
  have hGD : (0 : Time) ≤ (Gs : Time) * Q.params.Δ := by positivity
  have hG : (Gs : Time) * Q.params.Δ ≤ (A.signGap : Time) * Q.params.Δ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hGsA) hD.le
  obtain ⟨hr0, -, -, -, hBh, hgapN, hplace⟩ :=
    final_reset_bounds_within S A V Q.run Q.hn Q.index Q.gst Q.query (d := d + Gs * Q.params.Δ)
      (L := L + Gs) (by linarith)
      (by change _ ≤ _ * Q.params.Δ at hdL; change _ ≤ _ * Q.params.Δ; push_cast; linarith)
      (by change _ + _ * Q.params.Δ ≤ _ at hmature; change _ + _ * Q.params.Δ ≤ _ + _ * Q.params.Δ
          push_cast; linarith) Q.bounded hc2 h3c
  obtain ⟨a, ha0, hab, h⟩ := reset_premises_of_proposal_gap_at S A V Q.toPreparation hs hd0 hlat
    htimeout hcal hgap hδG
    (by
      have hδ6 : (6 : Time) ≤ S.δt := by exact_mod_cast A.six_le_δt
      have hX1 : (1 : Time) ≤ (Q.index.1 : Nat) := by exact_mod_cast Q.index.1.pos
      linarith [mul_le_mul_of_nonneg_right hδ6 hD.le, mul_le_mul_of_nonneg_right hX1 hD.le])
    hBh
    (fun s₀ N hs₀ hN x₀ hx₀ hxN => by
      obtain ⟨x, hxl, hxr, hx0, hxh, hx⟩ := final_query_duty S A V Q.run Q.hn Q.index Q.gst
        Q.progress hpat (by rw [max_eq_left hr0]; exact hs₀) (hgapN N hN) x₀ hx₀ hxN
      obtain ⟨k, P, hP, hk, -, -, hPs, -⟩ := final_duty_proposal_run_at S A V Q hx0 hxh hx
      exact ⟨x, hxl, hxr, by rw [Q.params.slotTime_eq]; exact hP.1, k, P, hk, hPs⟩)
    hcover
  exact ⟨ΔF, a, h, hplace a ha0 hab⟩

end Consensus.Goldilocks.Obligations.Growing

end

module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.RunCommittee
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.WindowSeed
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.AnchorStepsGap
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.HSSharedOfQuery
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.FinalDutyProposal
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.FinalQueryTiming
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Assembly of the route-A final window, under growing faults

The route-A final window on the canonical growing trace:

* `final_latency_gap_at`: the final latency budget covers a window of the pattern's span and one
  node delay;
* `final_window_extract_of_gap_delayed_at`: from the shared HS premises at `ΔF`, the delivery and
  signing-gap bounds, the latency budget, the finite reset premises through the horizon, duty to
  proposal (`hpropose`), the two-query placement (`hplace`) and the carrier of the last anchor
  (`hcarrier`): a final window with its slack `t(last cut) + Δ ≤ deadline`, its anchor run and its
  anchor steps.

The slots of the window and their time glue are the static `final_window_slots`; readiness of the
anchor proposers is that of their duties (`final_duty_proposal_run_at`). -/

namespace Consensus.Goldilocks.Obligations.Growing
open AsChainShape Simulation Obligations

open Blocks Shape
open AC (gbar)

variable (S : Setup) (A : HealthyAssumptions S) (V : Type) [Fintype V] [DecidableEq V]
variable {hold : Time}

/-- **The final latency budget**: `healthyLatency .final = 4(X + L) + 1` engine delays cover the
window of span `L` and one node delay. -/
theorem final_latency_gap_at (Q : FinalQueryAt S A V) :
    Q.query + 4 * ((Q.index : Nat) + A.span) * Q.params.Δ + Q.params.Δ ≤ Q.deadline := by
  have hd : (1 : Time) ≤ Q.run.1.ΔAC := Q.run.1.ΔAC_pos
  have hi : (1 : Time) ≤ ((Q.index : Nat) : Time) := by exact_mod_cast Q.index.1.pos
  change _ ≤ Q.query + ((K S A).params.latency .final Q.index : Time) * Q.run.1.ΔAC
  rw [show (K S A).params.latency .final Q.index = healthyLatency S A .final Q.index from
    congrFun (congrFun (healthyCoefficients_latency S A) .final) Q.index,
    healthyLatency_final]
  change _ + 4 * _ * Q.run.1.ΔAC + Q.run.1.ΔAC ≤ _
  push_cast
  linarith only [hd, hi]

/-- Final-window extraction with calendar-delayed reports. The gap is paid once, at the report
deadline; report-to-row supply has delay zero. -/
theorem final_window_extract_of_gap_delayed_at
    (Q : FinalQueryAt S A V)
    {G : Nat} {a ΔF hold : Time}
    (hs : Healing.Growing.HSSharedUpTo Q.trace Q.keys
      (digestOf S Q.run.2) Q.gst ΔF Q.run.2.horizon hold)
    (hhold : 0 ≤ hold)
    (hdel : 6 * Q.params.Δ + G * Q.params.Δ + ΔF ≤ 4 * Q.params.Δ * (A.finalSlots : Time))
    (hrelay : 7 * Q.params.Δ + G * Q.params.Δ ≤ 4 * Q.params.Δ * (A.finalSlots : Time))
    (hlat : Q.query + 4 * ((Q.index : Nat) + A.span) * Q.params.Δ + Q.params.Δ ≤ Q.deadline)
    (hreset : Healing.Growing.ResetPremisesUpTo Q.trace Q.keys
      (runProposer S Q.run.2 Q.hn) (digestOf S Q.run.2) Q.gst a Q.run.2.horizon)
    {sign : Fin Q.params.n → Time → Bool}
    (hcal : RunTrace.SignCalendarAt Q.trace (runProposer S Q.run.2 Q.hn)
      (digestOf S Q.run.2) Q.keys sign)
    (hgap : ∀ s : Nat, Healing.drainTime Q.params a ≤ Q.params.ts s →
      Q.params.ts s ≤ Q.run.2.horizon →
      SignGapAt Q.params.toParams sign G (Q.params.ts s + 6 * Q.params.Δ))
    (hpropose : ∀ s : Nat, 0 < s → Q.params.ts s ≤ Q.run.2.horizon →
      HonestReadyIn Q.run.2.point Q.run.2.key (fun s => Q.run.2.sel (.proposer s)) s
        ((Sys (goldilocks S) V).cDur (K S A) Q.run)
        ((finalGridAt S A V Q).slotTime s) Q.run.2.point.env.ΔAC →
      ∃ P, Healing.Growing.HonestProposalRun Q.trace Q.keys
        (runProposer S Q.run.2 Q.hn) s P)
    (hplace : max (max ((Sys (goldilocks S) V).ready (K S A) Q.gst Q.run) 0)
        ((finalGridAt S A V Q).slotTime (finalSeedMinAt S A V Q a) - 1) +
        ((((Q.index : Nat) + S.δt : Nat) : Time)) * (finalGridAt S A V Q).slotLen ≤
      Q.query + (finalGridAt S A V Q).slotLen)
    (hcarrier : ∀ s P, Healing.Growing.HonestProposalRun Q.trace Q.keys
      (runProposer S Q.run.2 Q.hn) s P → Q.query < Q.params.ts s →
      Q.params.ts s + Q.params.Δ ≤ Q.deadline →
      ∀ y, Regimes.Growing.ReadyAt Q.trace Q.keys
        ((Sys (goldilocks S) V).cDur (K S A) Q.run) y Q.deadline →
      ∃ j, Q.trace.BlockCallAt y j P ∧ Q.trace.time j ≤ Q.deadline) :
    ∃ W : FinalWindowDataAt S A V Q,
      Q.trace.time (W.cut W.last) + Q.params.Δ ≤ Q.deadline ∧ W.AnchorRun ∧ W.AnchorSteps := by
  classical
  have hΔ : (0 : Time) < Q.params.Δ := Q.params.toParams.hΔ
  obtain ⟨u, s₀, O, hO, hu0, hus', hdu, hanc, huh, hb₀, hb3, hRu, hR, hgu, hgSu, hgS₀, hs₀q, -,
    h3D⟩ := final_window_slots S A V Q.run Q.hn Q.index Q.gst Q.query Q.led Q.bounded hlat
      hplace
  obtain ⟨Ps, hPs⟩ := hpropose u hu0 huh hdu
  have hex : ∀ i, ∃ P, i ∈ O → Healing.Growing.HonestProposalRun Q.trace Q.keys
      (runProposer S Q.run.2 Q.hn) (s₀ + i) P := fun i => by
    by_cases hi : i ∈ O
    · obtain ⟨-, h1, h2, h3⟩ := hanc i hi
      exact (hpropose _ h1 h2 h3).imp fun _ h _ => h
    · exact ⟨Ps, fun h => absurd h hi⟩
  choose P hP using hex
  have h0 := hO.first
  -- the last leader of the window
  classical
  have hl : Nat.findGreatest (· ∈ O) A.span ∈ O :=
    Nat.findGreatest_spec (P := (· ∈ O)) (Nat.zero_le _) h0
  have hlO : ∀ i ∈ O, i ≤ Nat.findGreatest (· ∈ O) A.span := fun i hi =>
    Nat.le_findGreatest (hanc i hi).1.1 hi
  generalize Nat.findGreatest (· ∈ O) A.span = l at hl hlO
  have hlL := (hanc l hl).1.1
  have hc2 := A.two_le_finalSlots
  have hcδ : A.finalSlots ≤ Q.params.toParams.fg.δt := A.finalSlots_lt_δt.le
  have hbudget : 4 * Q.params.Δ * (A.finalSlots : Time) ≤
      4 * Q.params.Δ * Q.params.toParams.fg.δt :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hcδ) (by linarith)
  have hh₀ := seed_height_held_delayed_at hreset Q.healthy.pass hcal hs hhold
    (hc2.trans hcδ) (hgap u hRu huh)
    (hdel.trans hbudget) (hrelay.trans hbudget) hPs hu0 hRu hgu (hP 0 h0) hus' hb₀ hgSu
  have hmono {m n : Nat} (h : m ≤ n) : Q.params.ts m ≤ Q.params.ts n :=
    (AC.ts_le_iff Q.params).2 (by exact_mod_cast h)
  have hready : ∀ i ∈ O, Regimes.Growing.ReadyAt Q.trace Q.keys
      ((Sys (goldilocks S) V).cDur (K S A) Q.run)
      (P i).proposer (Q.params.toParams.slotTime (s₀ + i)) := by
    intro i hi
    obtain ⟨-, h1, h2, h3⟩ := hanc i hi
    obtain ⟨-, -, -, -, -, -, -, hnode⟩ := final_duty_proposal_run_at S A V Q h1 h2 h3
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hpr, -⟩ := hP i hi
    rw [hpr, Q.params.slotTime_eq]
    exact hnode
  have hts : Q.params.ts (s₀ + l : Nat) ≤ Q.params.ts (s₀ + A.span : Nat) := hmono (by omega)
  have hs₀l : Q.query < Q.params.ts (s₀ + l : Nat) :=
    hs₀q.trans_le (hmono (Nat.le_add_right _ _))
  obtain ⟨W, hWs, hWO, hWl, hWb⟩ := finalWindow_data_of_honest_anchors_at Q hreset s₀ hO
    (fun i hi => (hanc i hi).1) hl hlO hP hR hb3 (by rw [Q.params.slotTime_eq]; exact hs₀q)
    (by rw [Q.params.slotTime_eq, show Q.deadline = Q.query +
          ((K S A).params.latency .final Q.index : Time) * Q.run.1.ΔAC from rfl]
        simp only [AC.ACParams.ts] at h3D; push_cast at h3D ⊢
        linarith only [h3D, hΔ])
    hready (hcarrier _ _ (hP _ hl) hs₀l ((add_le_add_left hts _).trans h3D))
  subst hWs hWO hWl hWb
  have hsteps := anchorSteps_gap_delayed_at hreset Q.healthy.pass hcal hs hhold hc2 hdel hrelay
    (fun s hlo hhi => hgap s (hR.trans (hmono hlo)) ((hmono hhi).trans hb3))
    (fun i hi => (hanc i hi).1.1) hP (fun i hi => W.chain 0 h0 i hi (Nat.zero_le i)) hR hb3 hgS₀ hh₀
  refine ⟨W, ?_, W.anchorRun_iff.mpr
    ⟨runProposer S Q.run.2 Q.hn, digestOf S Q.run.2, Q.gst, a, Q.run.2.horizon,
      hreset, hreset.catchUp, hP, hR, hb3⟩, W.anchorSteps_iff.mpr hsteps⟩
  rw [(W.proposals _ hl).2.2, W.slots _ hl, Q.params.slotTime_eq]
  exact (add_le_add_left hts _).trans h3D

end Consensus.Goldilocks.Obligations.Growing

end

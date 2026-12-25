module
public import ConsensusLean.Spec.Problem.Activity
public import ConsensusLean.Lemmas.Problem.DerivedFacts
public import ConsensusLean.Lemmas.Problem.Facts.Atoms
public import ConsensusLean.Lemmas.Problem.Facts.Transfer
public import ConsensusLean.Lemmas.Problem.Facts.Network
public import ConsensusLean.Lemmas.Problem.Facts.Properties
public import ConsensusLean.Lemmas.Problem.Facts.Regimes
public import ConsensusLean.Lemmas.Problem.Facts.CorrectProtocol
@[expose] public section

-- One row per line, by design.
set_option linter.style.longLine false

/-! # Gaps that an early review found in the older definition, and what closes them

The definition is `CorrectProtocol` (`docs/system-level-definition.md`), which is no longer
certified. One row per gap that a theorem or test closes; `M4` and the like are the numbers in the
names of the theorems below. The tests are in `Problem/` and `Shape/`.

* M1, weak continuation: a healthy run is healthy to the horizon (`m1_healthy_awake_to_horizon`).
* M3, final progress: `Pattern.range`.
* M4, partial synchrony: `Behaviour.healedSafe` and `Behaviour.healthyLive` are mandatory, for every
  output (`m4_psync_live_mandated`).
* M5, final safety under asynchrony: `CorrectProtocol.final_agree` (`m5_final_agree`).
* M7 and M27, a late GST and a small delay: `Realizable.healthy` holds at every `Δ > 1` and every GST
  (`regimes_realizable`); test `healed_witness_late`.
* M8, a trivial outage: `OutageActive` in `Realizable.outage`; tests `outage_async_log`,
  `outage_witness_late`, `outage_control`.
* M9, few awake validators: test `sleepy_with_sleeper`; `Realizable.sleepyStress`,
  `notReadyAtMost_one_not_realizable`, `notReadyAtMost_below_not_realizable`.
* M10, thresholds: `Params.Admissible`; tests `admissibility_rejections`, `standard_admissible`,
  `outage_times_teeth`, `healthy_needs_full_participation`.
* M11, waking at the GST: `HealthyOn` counts every honest validator as awake from `max g 0`; test
  `healthy_wake_at_gst`.
* M21, faults in recovery: `m21_healthy_faults_below`, `m21_final_safe_healthy`; test
  `faulty_third_not_healthy`.
* M24, which readers are safe: ready ones for available and stable, every honest one for final
  (`m24_sleepy_ready_safe`, `m24_final_accountable`).
* M25, ready and awake: test `healthy_rotating_sleeper`.
* M26, slow messages: they are owed only in the healthy regime, within `slowDelay` delays; test
  `slow_and_ordinary_bounds`.
* M28, where recovery starts: `m28_heal_anchor`, `m28_ready_anchor`.
* M29, faulty proposers: `ProgressFits` and `ProgressTolerant`; tests `allProposers_unfit`,
  `allProposers_no_witness`, `recurrence_has_teeth`, `recur_single_one_not_tolerant`,
  `recur_single_one_bad_slots`.
* M30, safety and liveness windows: `m30_prog_to_heal`.
* M35, after an outage: partial synchrony with GST `b₁` (`m35_outage_psync`); test
  `prefix_sync_then_async`.
* M37, the model: `System.Adequate` with `sysOf_adequate`; `sysOf_log_faithful`,
  `Run.held_iff_served`; test `silent_run_valid`.
* M38, no global excuse: test `local_accountability_teeth`.
* A useless system: tests `false_progress_not_correct`, `empty_valid_not_correct`,
  `excuse_true_not_correct`, `no_admissible_not_correct`, `censoring_progress_rejected`. -/

namespace Consensus.Shape.Tests.Gaps
open Consensus

section Generic

variable {V : Type} [Fintype V] [DecidableEq V] {Prog : Type} {S : System V}
  {X : Progress S Prog} {K : Contract Prog}

/- M1: the healed regime requires every honest validator awake to the horizon
("stay in recovery"); a run that leaves it is outside the regime. -/
theorem m1_healthy_awake_to_horizon (r : S.Run) (g : Time) (h : S.Healthy X.toExternal K g r) :
    (S.pt r).HealthyOn K.params.β g (S.pt r).horizon := h.2.1

/- M4: partially synchronous safety and liveness are mandated: they are
fields of the fixed behaviour table (liveness for every provided output). -/
theorem m4_psync_live_mandated (h : CorrectProtocol S X K) (cap : Capability) (g : S.schema.Id)
    (hg : S.schema.output cap = some g) (i : K.Idx) (gst : Time) :
    S.Holds (fun r => S.Healthy X.toExternal K gst r ∧
        S.prog X K cap i (S.ready K gst r) (S.pt r).horizon r)
      (fun r => (S.trace r).TxLive (S.cDur K r) g (S.heal K cap i gst r) (S.lat K cap i r)) :=
  h.behaviour.healthyLive cap g hg i gst

/- M5: final agreement below `α` faults, under any network (no regime). -/
theorem m5_final_agree (h : CorrectProtocol S X K) {g : S.schema.Id} (hg : S.schema.output .final = some g) (r : S.Run)
    (hv : S.Valid r) (hb : (S.pt r).FaultsBelow K.params.α) :
    (S.trace r).Agree g 0 ∨ S.Excuse r :=
  h.final_agree hg r hv hb

/- M21: the healthy regime bounds the faults below `β ≤ α`, so final
safety holds there. -/
theorem m21_healthy_faults_below (r : S.Run) (g : Time) (h : S.Healthy X.toExternal K g r) :
    (S.pt r).FaultsBelow K.params.β := h.2.1.faultsBelow

theorem m21_final_safe_healthy (h : CorrectProtocol S X K) {g : S.schema.Id} (hg : S.schema.output .final = some g) (r : S.Run)
    (hv : S.Valid r) {gst : Time} (hH : S.Healthy X.toExternal K gst r) :
    (S.trace r).Safe g 0 ∨ S.Excuse r :=
  h.final_safe_healthy hg r hv hH

/- M24: available/stable safety is for ready readers (`ReadySafe`), final
accountability for every honest reader, unconditionally. -/
theorem m24_sleepy_ready_safe (h : CorrectProtocol S X K) (cap : Capability) (g : S.schema.Id)
    (hc : cap = .available ∨ cap = .stable) (hg : S.schema.output cap = some g) :
    S.Holds (S.Sleepy X.toExternal K) (fun r => (S.trace r).ReadySafe (S.cDur K r) g 0) :=
  h.behaviour.sleepySafe cap g hc hg

theorem m24_final_accountable (h : CorrectProtocol S X K) {g : S.schema.Id} (hg : S.schema.output .final = some g) :
    S.Holds (fun _ => True) (fun r => S.AccountablySafe r K.params.α g 0) :=
  h.behaviour.finalAccountable g hg

/- M28: heal points are anchored at `max g 0` (catch-up inside `heal`);
progress windows start at `ready = max g 0 + c + 1`. -/
omit [Fintype V] [DecidableEq V] in
theorem m28_heal_anchor (r : S.Run) (cap : Capability) (i : K.Idx) (g : Time) :
    S.heal K cap i g r = max g 0 + (K.params.heal cap i : Time) * (S.pt r).env.ΔAC := rfl

omit [Fintype V] [DecidableEq V] in
theorem m28_ready_anchor (r : S.Run) (g : Time) : S.ready K g r = max g 0 + S.cDur K r + 1 := rfl

/- M30: one regime for safety and liveness; liveness's progress window
`[ready, horizon]` gives safety's `[ready, heal]` whenever `heal ≤ horizon`. -/
omit [Fintype V] [DecidableEq V] in
theorem m30_prog_to_heal (r : S.Run) (cap : Capability) (i : K.Idx) (g : Time)
    (hh : S.heal K cap i g r ≤ (S.pt r).horizon)
    (h : S.prog X K cap i (S.ready K g r) (S.pt r).horizon r) :
    S.prog X K cap i (S.ready K g r) (S.heal K cap i g r) r :=
  X.mono le_rfl hh h

/- M35 (override 4): a run after an outage is partially synchronous with
GST `b₁`; nothing in the definition prevents taking GST = `b₁`. -/
theorem m35_outage_psync (r : S.Run) {T b₀ b₁ : Time}
    (h : S.Outage X.toExternal K T b₀ b₁ r) :
    (S.log r).PSync (S.pt r) b₁ := h.2.1.2

end Generic

end Consensus.Shape.Tests.Gaps

end

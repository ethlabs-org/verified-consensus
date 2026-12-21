module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.NativeAdoption
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.HistoricalFrontier
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ReadyPropagation
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Joined
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeRenewalUpdate
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedDriven
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ScheduledOwnProposal
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.HistoricalRead
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroProposer
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTraceFrames
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Regimes.Outputs
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Native finite sleepy inclusion and growth

A proposal of slot `s` by a proposer honest through `t_s + Δ` is in the confirmed read,
after all events at `t`, of every node ready at `t ∈ [t_s + 6Δ, horizon]` with catch-up
`c ≥ 10Δ`. The reader runs the update of the latest slot `m ≥ s` with `t_m + 6Δ ≤ t`; the
certificate `native_update_adopts_proposal` adopts the proposal there, using an honest
awake joined slot-`s` updater from the committee count; the read then retains it.

Growth (`native_grow_sleepy_at`): a ready selected proposer in the window after `t` constructs
an actual proposal, which every ready read at `t + (4k + 6)Δ` includes, no ready read at `t`
includes (its slot is after `t`), and ready reads at the two times are compatible. -/

namespace Consensus.Goldilocks.Dynasty

open Shape Goldilocks.AsChainShape Compose.Growing

set_option backward.isDefEq.respectTransparency false in
/-- A native node honest, awake and joined at `t_s + 6Δ` runs the update of slot `s`. -/
private theorem native_update_of_awake_joined {V : Type} [Fintype V] [DecidableEq V]
    {E : Env V} (S : Setup) (epochOf : Nat → Nat)
    (rho : Model.Run (dynastyFamily S epochOf) E)
    (hn : 1 ≤ Fintype.card V) (hv : rho.ExecutionValid) {y : Fin (Fintype.card V)} {s : Nat}
    (hy : rho.key y ∉ rho.faultyAt
      ((S.params (Model.pubOf E) hn).ts s + 6 * (S.params (Model.pubOf E) hn).Δ))
    (hw : (projectedTrace S epochOf rho hn).awake y
      ((S.params (Model.pubOf E) hn).ts s + 6 * (S.params (Model.pubOf E) hn).Δ))
    (hj : (projectedTrace S epochOf rho hn).JoinedAt y
      ((S.params (Model.pubOf E) hn).ts s + 6 * (S.params (Model.pubOf E) hn).Δ)) :
    ∃ k l, AC.UpdateAt (projectedTrace S epochOf rho hn).projAC y k s l := by
  let sp := S.params (Model.pubOf E) hn
  have hp : sp.toParams.IsPublic (sp.ts s + 6 * sp.Δ) := by
    refine ⟨4 * (s : Int) + 6, ?_⟩
    simp only [AC.ACParams.ts]
    ring
  have ha : (Simulation.nativeACTrace S epochOf rho hn).awake y (sp.ts s + 6 * sp.Δ) :=
    (Simulation.nativeACTrace_awake_iff S epochOf rho hn y _).mpr
      ((projectedTrace_awake S epochOf rho hn y _).mp hw)
  obtain ⟨k, l, hc, hl,
      htime⟩ := Simulation.nativeACTrace_tick_of_awake S epochOf rho hn hv hy hp ha
  have hnr : ¬ (Simulation.nativeACTrace S epochOf rho hn).RestartAt y k := by
    rintro ⟨l', hc', hr'⟩
    cases Option.some.inj (hc.2.symm.trans hc'.2)
    rw [hl] at hr'
    cases hr'
  have hjs := (nativeACTrace_joined_state S epochOf rho hn hv hc hnr).mp
    (htime ▸ (projectedTrace_joined_iff S epochOf rho hn hv y _).mp hj)
  rw [projectedTrace_projAC]
  exact ⟨k, l, hc, hl, htime, hjs⟩

set_option backward.isDefEq.respectTransparency false in
/-- The native committee count at `t_s + 6Δ` supplies an honest update of slot `s`. -/
private theorem native_slot_updater {V : Type} [Fintype V] [DecidableEq V]
    {E : Env V} (S : Setup) (epochOf : Nat → Nat)
    (rho : Model.Run (dynastyFamily S epochOf) E)
    (hn : 1 ≤ Fintype.card V) (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {θ : ℚ} {c W : Time} (hθ : 1 / 2 ≤ θ)
    (hc : 8 * (S.params (Model.pubOf E) hn).Δ ≤ c + 1)
    (hW : 5 * (S.params (Model.pubOf E) hn).Δ ≤ W)
    (hsl : rho.point.CommitteeSleepyOn
      (fun t => (rho.sel (S.vote.voteRole ((S.params (Model.pubOf E) hn).slot t))).map
        rho.key.toEmbedding) θ 0 c W 0 rho.horizon)
    {s : Nat}
    (hsb : (S.params (Model.pubOf E) hn).ts s + 6 * (S.params (Model.pubOf E) hn).Δ ≤
      rho.horizon) :
    ∃ x k l, rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k) ∧
      AC.UpdateAt (projectedTrace S epochOf rho hn).projAC x k s l := by
  let sp := S.params (Model.pubOf E) hn
  have hΔ := sp.toParams.hΔ
  have ht0 : 0 ≤ sp.ts s + 6 * sp.Δ := add_nonneg (ts_natCast_nonneg _) (by linarith)
  obtain ⟨y, hy⟩ := native_voteK_nonempty S epochOf rho hn hv (sp.slot (sp.ts s + 6 * sp.Δ))
  have hcnt := native_committee_count S epochOf rho hn hv hcol hθ hc hW le_rfl hsl ht0 ht0 hsb
    ⟨rho.key y, (native_voteK_selection S epochOf rho hn _ y).mp hy⟩
  obtain ⟨x, -, hxh, hxw, hxj⟩ := Set.nonempty_of_ncard_ne_zero (Nat.zero_lt_of_lt hcnt).ne'
  have hx : rho.key x ∉ rho.faultyAt (sp.ts s + 6 * sp.Δ) := fun hf =>
    hxh (rho.faultyAt_mono (le_min (by linarith) hsb) hf)
  obtain ⟨k, l, hu⟩ := native_update_of_awake_joined S epochOf rho hn hv hx hxw hxj
  exact ⟨x, k, l, hu.2.2.1 ▸ hx, hu⟩

set_option backward.isDefEq.respectTransparency false in
/-- **Native finite inclusion under the sleepy regime.** A proposal of slot `s > 0` by
the slot's proposer, honest through `t_s + Δ`, is an ancestor of the read after all events
at `t` of every node ready at `t ∈ [t_s + 6Δ, horizon]` with catch-up `c ≥ 10Δ`, which the
contract's catch-up `contract_catchUp · ΔAC` meets. Only the original pair budget, genesis
synchrony and committee participation are assumed. -/
theorem native_include_sleepy_at {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (epochOf : Nat → Nat)
    (run : (dynastySys S epochOf V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
    (hcol : ¬ run.2.HashCollision) (ahead : Time) (hahead : 0 ≤ ahead)
    (hb : Valset.PairBudget _ (AsChainShape.interface S epochOf) ahead run)
    (hnet : run.2.log.PSync run.2.point 0)
    {θ : ℚ} {c W : Time} (hθ : 1 / 2 ≤ θ)
    (hc : 10 * (S.params (Model.pubOf run.1) hn).Δ ≤ c)
    (hW : 5 * (S.params (Model.pubOf run.1) hn).Δ ≤ W)
    (hsl : run.2.point.CommitteeSleepyOn
      (fun t => (run.2.sel (S.vote.voteRole
        ((S.params (Model.pubOf run.1) hn).slot t))).map run.2.key.toEmbedding)
      θ 0 c W 0 run.2.horizon)
    {B : Blk (S.params (Model.pubOf run.1) hn)} {s : Nat} (hs0 : 0 < s) (hBs : B.slot = s)
    {p : Fin (Fintype.card V)} {q a : Nat}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf run.2.hash S.genesisRoot)
      (projectedTrace S epochOf run.2 hn) p q a B)
    (hta : (projectedTrace S epochOf run.2 hn).time a =
      (S.params (Model.pubOf run.1) hn).ts s)
    (hp : run.2.key p ∉ run.2.faultyAt
      ((S.params (Model.pubOf run.1) hn).ts s + (S.params (Model.pubOf run.1) hn).Δ))
    (hpp : p = NodeAsChainShape.CanonicalTrace.runProposer run.2 hn s)
    {y : Fin (Fintype.card V)} {j : Nat} {t : Time}
    (hmargin : (S.params (Model.pubOf run.1) hn).ts s +
      6 * (S.params (Model.pubOf run.1) hn).Δ ≤ t)
    (htb : t ≤ run.2.horizon) (hready : run.2.point.Ready c (run.2.key y) t)
    (hj : Regimes.CutAfter (projectedTrace S epochOf run.2 hn) j t) :
    let tr := projectedTrace S epochOf run.2 hn
    Anc (tr.HonestBlocksAt (fun u => {x | run.2.key x ∉ run.2.faultyAt u})) B
      (Regimes.readAfter tr y j t) := by
  let policy := epochOf
  let tr := projectedTrace S policy run.2 hn
  let sp := S.params (Model.pubOf run.1) hn
  have hΔ := sp.toParams.hΔ
  have hc8 : 8 * sp.Δ ≤ c + 1 := by linarith
  have hinv := sleepy_invariant_of_native_pair_regime S epochOf run hn hv hcol ahead hahead hb hnet
    hθ hc8 hW hsl
  have hKB := native_committeeFacts S policy run.2 hn hv hcol
  have hBK := native_sleepy_committee_bounds S policy run.2 hn hv hcol hθ hc8 hW hsl
  -- the latest update before `t`: of slot `m = slot(t − 6Δ) ≥ s`, at `t_m + 6Δ ≤ t`
  have ht0 : 0 ≤ t - 6 * sp.Δ := by linarith [ts_natCast_nonneg (sp := sp) s]
  set m := sp.slot (t - 6 * sp.Δ)
  have hms : s ≤ m := by
    have := (AC.ts_le_iff_le_slot sp ht0 (s : Int)).1 (by linarith)
    omega
  have hm₁ : sp.ts m ≤ t - 6 * sp.Δ := (AC.ts_le_iff_le_slot sp ht0 (m : Int)).2 le_rfl
  have hm₂ : t - 6 * sp.Δ < sp.ts m + 4 * sp.Δ := by
    by_contra hh
    have := (AC.ts_le_iff_le_slot sp ht0 ((m : Int) + 1)).1 (by
      simp only [AC.ACParams.ts] at hh ⊢; linarith)
    omega
  have hyu : run.2.key y ∉ run.2.faultyAt (sp.ts m + 6 * sp.Δ) := fun hf =>
    hready.1 (run.2.faultyAt_mono (by linarith) hf)
  obtain ⟨k, ℓ, hu⟩ := Simulation.projectedTrace_update_of_awake S policy run.2 hn hv hcol
    hyu le_rfl (fun u hlu hut => (projectedTrace_awake S policy run.2 hn y u).mpr
      ((Simulation.nativeTrace_awake_iff S policy run.2 hn y u).mpr
        ⟨hready.2 u (max_le ((ts_natCast_nonneg _).trans hlu) (by linarith)) (by linarith),
          (ts_natCast_nonneg _).trans hlu, by linarith⟩))
  have hk : tr.time k = sp.ts m + 6 * sp.Δ := hu.2.2.1
  have hyk : run.2.key y ∉ run.2.faultyAt (tr.time k) := hk ▸ hyu
  have hkb : tr.time k ≤ run.2.horizon := by rw [hk]; linarith
  have hwit := native_slot_updater S policy run.2 hn hv hcol hθ hc8 hW hsl (s := s) (by
    have := (AC.ts_le_iff sp).2 (show (s : Int) ≤ m by exact_mod_cast hms)
    linarith)
  obtain ⟨E, hE, hEr, hBE⟩ := native_update_adopts_proposal S epochOf run hn hv hcol ahead hahead hb
    hnet hinv hKB hBK hs0 hBs ho hta hp hpp hwit hms hyk hu hkb
  have hkj : k + 1 ≤ j := by
    by_contra hh
    have := (Simulation.projectedTrace_localRun S policy run.2 hn hv hcol).time_mono
      (show j ≤ k by omega)
    have := hj.2
    change tr.time j ≤ tr.time k at *
    linarith
  exact native_ready_read_extends_of_adoption S epochOf run hn hv hcol ahead hahead hb hnet hinv hBK
    hkj (by linarith [ts_natCast_nonneg (sp := sp) s]) htb hc8 hready ⟨hj.1, hj.2.le⟩ hE hEr hBE

set_option backward.isDefEq.respectTransparency false in
/-- A ready selected proposer of slot `s > 0` constructs, accepts and releases an
actual proposal at `t_s`, and is the slot's canonical proposer. -/
theorem native_ready_proposal {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (S : Setup) (epochOf : Nat → Nat)
    (rho : Model.Run (dynastyFamily S epochOf) E)
    (hn : 1 ≤ Fintype.card V) (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {y : Fin (Fintype.card V)} {s : Nat} {c : Time} (hs0 : 0 < s)
    (hysel : y ∈ rho.sel (.proposer s))
    (hc : 4 * (S.params (Model.pubOf E) hn).Δ ≤ c + 1)
    (hready : rho.point.Ready c (rho.key y) ((S.params (Model.pubOf E) hn).ts s))
    (htsb : (S.params (Model.pubOf E) hn).ts s ≤ rho.horizon) :
    ∃ (B : Blk (S.params (Model.pubOf E) hn)) (q : Nat),
      Compose.OwnProposalAt (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
        (projectedTrace S epochOf rho hn) y q (q + 1) B ∧ B.slot = s ∧ B.proposer = y ∧
      (projectedTrace S epochOf rho hn).time (q + 1) = (S.params (Model.pubOf E) hn).ts s ∧
      y = NodeAsChainShape.CanonicalTrace.runProposer rho hn s ∧
      rho.releases (rho.key y) (blockObj (S.params (Model.pubOf E) hn) B)
        ((S.params (Model.pubOf E) hn).ts s) := by
  let sp := S.params (Model.pubOf E) hn
  have hts0 : 0 ≤ sp.ts s := ts_natCast_nonneg _
  have hc0 : sp.ts s - c - 1 ≤ sp.ts s := by linarith [sp.toParams.hΔ]
  have hkey : rho.ownKey (rho.key y) = y := rho.key.symm_apply_apply y
  obtain ⟨i, he⟩ := List.mem_iff_getElem?.mp (hv.tick_total (rho.key y) (sp.ts s) hts0 htsb
    hready.1 (hready.2 _ (max_le hts0 hc0) le_rfl))
  obtain ⟨B, q, ho, hBs, hBp, hτ, -,
      hrel⟩ := ready_scheduled_ownProposalAt_released S epochOf rho hn
    hv hcol (c := c) hs0 he (by rw [hkey]; exact hysel) hready.1 hc (fun u hu hut => by
      rw [hkey, Simulation.nativeACTrace_awake_iff, Simulation.nativeTrace_awake_iff]
      exact ⟨hready.2 u hu hut, (le_max_left 0 _).trans hu, hut.trans htsb⟩)
  rw [hkey] at ho hBp
  have hpp : y = NodeAsChainShape.CanonicalTrace.runProposer rho hn s := by
    have hcard := hv.selValid (.proposer s)
    change (rho.sel (.proposer s)).card = min 1 (Fintype.card V) at hcard
    rw [min_eq_left hn] at hcard
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
    rw [NodeAsChainShape.CanonicalTrace.runProposer_eq, hp]
    rw [hp, Finset.mem_singleton] at hysel
    simpa using hysel
  exact ⟨B, q, ho, hBs, hBp, hτ, hpp, hrel⟩

end Consensus.Goldilocks.Dynasty

end

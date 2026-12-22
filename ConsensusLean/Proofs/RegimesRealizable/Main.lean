module
public import ConsensusLean.Proofs.RegimesRealizable.Growth
public import ConsensusLean.Proofs.RegimesRealizable.Placement
public import ConsensusLean.Proofs.RegimesRealizable.Awake
public import ConsensusLean.Lemmas.Model.OneRun
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Shape
open Blocks
open Consensus.Model (pubOf)

variable {O : OutputSchema} {Info : Type} [DecidableEq Info] [Countable Info]

variable (F : ChainShapeFamily O Info) (K : Contract ProgressReq) (V : Type) [Fintype V]
  [DecidableEq V]

omit [DecidableEq V] in
theorem three_le (ha : K.params.Admissible) (hn : K.params.Room (Fintype.card V)) :
    3 ≤ Fintype.card V := by
  have hnonneg := mul_nonneg ha.θ_range.1 (Nat.cast_nonneg (α := ℚ) (Fintype.card V))
  have htwo : (2 : ℚ) < Fintype.card V := by linarith only [hn.1, hnonneg]
  have : 2 < Fintype.card V := by exact_mod_cast htwo
  omega

variable (ha : K.params.Admissible) (hn : K.params.Room (Fintype.card V))
include ha hn

/-- The sleepy witness is quiet. -/
theorem quiet_sleepy (hf : ProgressFits K F) (cap : Capability) (i : K.Idx) (Δ : Time)
    (hΔ1 : 1 < Δ) : ∃ r, Quiet r.2 ∧ (Sys F V).WitnessAt Δ r ∧
      (Sys F V).SleepyLive (shapeProgress F V) K cap i r ∧ ProgressActive F K cap i 0 r.2 := by
  let key : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  have hn3 := three_le K V ha hn
  obtain ⟨rho, -, hq, hw, hs, hp, hpa, ht⟩ := sleepy_witness key hn3
    (zero_lt_one.trans hΔ1) _ ha hn hΔ1 hf cap i le_rfl
  exact ⟨⟨_, rho⟩, hq,
    ⟨hw, by change rho.point.env.ΔAC = Δ; rw [Model.Run.point, realPoint_env_eq]⟩,
    ⟨hs, hp, ht⟩, hpa⟩

/-- The healthy witness is quiet. -/
theorem quiet_healthy (hf : ProgressFits K F) (cap : Capability) (i : K.Idx) (Δ g : Time)
    (hΔ1 : 1 < Δ) :
    ∃ r, Quiet r.2 ∧ (Sys F V).WitnessAt Δ r ∧
      (Sys F V).HealthyLive (shapeProgress F V) K cap i g r ∧
      SafeActive ((Sys F V).cDur K r) ((Sys F V).heal K cap i g r) ((Sys F V).pt r) ∧
      ProgressActive F K cap i ((Sys F V).ready K g r) r.2 := by
  let key : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  have hn3 := three_le K V ha hn
  have hΔ : 0 < Δ := zero_lt_one.trans hΔ1
  have hL := progLen_nonneg F K cap i (⟨Δ, hΔ, allAwake⟩ : Env V)
  have hlat : 0 ≤ (K.params.latency cap i : Time) * Δ := mul_nonneg (by positivity) hΔ.le
  have hheal : 0 ≤ (max g 0 + (K.params.heal cap i : Time) * Δ) :=
    add_nonneg (le_max_right _ _) (mul_nonneg (by positivity) hΔ.le)
  have hrdy : 0 ≤ (max g 0 + (K.params.catchUp : Time) * Δ + 1) := by
    have hg := le_max_right g 0
    have : (0 : Time) ≤ (K.params.catchUp : Time) * Δ := mul_nonneg (by positivity) hΔ.le
    linarith only [hg, this]
  obtain ⟨rho, -, hq, hw, he, hs, hp, hpa, ht, hsa⟩ := healthy_witness key hn3 hΔ
    ((max g 0 + (K.params.heal cap i : Time) * Δ) +
      (max g 0 + (K.params.catchUp : Time) * Δ + 1) + (K.params.latency cap i : Time) * Δ +
      progLen F K cap i (⟨Δ, hΔ, allAwake⟩ : Env V) + Δ + 2) ha hn hΔ1 hf cap i g
    (by linarith only [hheal, hrdy, hlat, hL, hΔ]) (by linarith only [hheal, hrdy, hlat, hL, hΔ])
    (by linarith only [hheal, hrdy, hlat, hL, hΔ])
  exact ⟨⟨_, rho⟩, hq,
    ⟨hw, by change rho.point.env.ΔAC = Δ; rw [Model.Run.point, realPoint_env_eq]⟩,
    ⟨he, hs, hp, ht⟩, hsa, hpa⟩

/-- The sleepy witness with few awake is quiet. -/
theorem quiet_stress (hf : ProgressFits K F) (ht : ProgressTolerant O K) (cap : Capability)
    (ho : (O.output cap).isSome) (k : Nat) (hk : 2 ≤ k)
    (hθk : K.params.θ * ((k : ℚ) + 1) < (k : ℚ)) :
    ∃ i, ∀ Δ : Time, 1 < Δ → ∃ r, Quiet r.2 ∧ (Sys F V).WitnessAt Δ r ∧
      (Sys F V).SleepyLive (shapeProgress F V) K cap i r ∧
      ((Sys F V).pt r).AwakeAtMost k ∧ ProgressActive F K cap i 0 r.2 := by
  let key : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  have hn3 := three_le K V ha hn
  obtain ⟨i, hi⟩ := ht cap ho (Fintype.card V)
  let m := min k (Fintype.card V - 1)
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hmn : m < Fintype.card V := by dsimp [m]; omega
  have hmk : m ≤ k := min_le_left _ _
  have hmargin : K.params.θ * ((m : ℚ) + 1) < m := by
    by_cases h : k ≤ Fintype.card V - 1
    · simpa only [m, min_eq_left h] using hθk
    · have he : m + 1 = Fintype.card V := by dsimp [m]; omega
      have heq : (m : ℚ) + 1 = Fintype.card V := by exact_mod_cast he
      rw [heq]
      linarith only [hn.1, heq]
  refine ⟨i, fun Δ hΔ1 => ?_⟩
  obtain ⟨rho, -, hq, hw, hs, hp, hpa, hl, hb⟩ :=
    sleepyStress_witness key hn3 (zero_lt_one.trans hΔ1) _ ha
      m hm hmn hmargin hΔ1
      hf cap i hi le_rfl
  exact ⟨⟨_, rho⟩, hq,
    ⟨hw, by change rho.point.env.ΔAC = Δ; rw [Model.Run.point, realPoint_env_eq]⟩,
    ⟨hs, hp, hl⟩,
    fun t ht hH => (hb t ht hH).trans hmk, hpa⟩

/-- The outage witness is quiet. -/
theorem quiet_outage (Δ : Time) (k : Nat) (hΔ1 : 1 < Δ) :
    ∃ r T b₀ b₁, Quiet r.2 ∧ (Sys F V).WitnessAt Δ r ∧
      (Sys F V).Outage (shapeProgress F V).toExternal K T b₀ b₁ r ∧
      OutageActive ((Sys F V).cDur K r) ((K.params.recovery : Time) * Δ) T b₀ b₁
        ((Sys F V).pt r) ∧ (k : Time) * Δ ≤ T := by
  let key : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  have hn3 := three_le K V ha hn
  have hΔ : 0 < Δ := zero_lt_one.trans hΔ1
  have hl : (0 : Time) ≤ (K.params.lag : Time) * Δ := mul_nonneg (by positivity) hΔ.le
  have hk : (0 : Time) ≤ (k : Time) * Δ := mul_nonneg (by positivity) hΔ.le
  have hbud : (1 : Time) ≤ (K.params.budget : Time) := by exact_mod_cast ha.budget_pos
  have hT : OutageTimes K.params Δ ((k : Time) * Δ)
      ((k : Time) * Δ + (K.params.lag : Time) * Δ + Δ)
      ((k : Time) * Δ + (K.params.lag : Time) * Δ + Δ + Δ) :=
    ⟨hk, by linarith only [hΔ], by linarith only [hΔ],
      by linarith only [hk, hl, hΔ, le_mul_of_one_le_left hΔ.le hbud]⟩
  obtain ⟨rho, -, hq, hw, ho, hoa⟩ := outage_witness (F := F) key hn3 hΔ _ ha hn hΔ1 hT
    (by linarith only [hl, hΔ]) le_rfl le_rfl
  exact ⟨⟨_, rho⟩, _, _, _, hq,
    ⟨hw, by change rho.point.env.ΔAC = Δ; rw [Model.Run.point, realPoint_env_eq]⟩,
    ho, hoa, le_rfl⟩

/-- The healthy witness with a faulty proposer in every progress window is quiet. -/
theorem quiet_badProposer (hf : ProgressFits K F) (ht : ProgressTolerant O K) (cap : Capability)
    (ho : (O.output cap).isSome) (Δ g : Time) (hΔ1 : 1 < Δ) :
    ∃ i r, Quiet r.2 ∧ (Sys F V).WitnessAt Δ r ∧
      (Sys F V).HealthyLive (shapeProgress F V) K cap i g r ∧
      ProgressActive F K cap i ((Sys F V).ready K g r) r.2 ∧ BadProposerEvery F K cap i r.2 := by
  let key : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  have hn3 := three_le K V ha hn
  have hΔ : 0 < Δ := zero_lt_one.trans hΔ1
  obtain ⟨i, hi⟩ := ht cap ho (Fintype.card V)
  have hL := progLen_nonneg F K cap i (⟨Δ, hΔ, allAwake⟩ : Env V)
  have hlat : 0 ≤ (K.params.latency cap i : Time) * Δ := mul_nonneg (by positivity) hΔ.le
  have hheal : 0 ≤ (max g 0 + (K.params.heal cap i : Time) * Δ) :=
    add_nonneg (le_max_right _ _) (mul_nonneg (by positivity) hΔ.le)
  have hrdy : 0 ≤ (max g 0 + (K.params.catchUp : Time) * Δ + 1) := by
    have hg := le_max_right g 0
    have : (0 : Time) ≤ (K.params.catchUp : Time) * Δ := mul_nonneg (by positivity) hΔ.le
    linarith only [hg, this]
  obtain ⟨key', z, hz, hk1, hgood⟩ :=
    exists_witness_key key hn3 (extremalCommittee F (⟨Δ, hΔ, allAwake⟩ : Env V))
  obtain ⟨sel, hsel, hduty, hprog, hbad⟩ := bad_selection (tx := 0) key hn3 hΔ
    ((max g 0 + (K.params.heal cap i : Time) * Δ) +
      (max g 0 + (K.params.catchUp : Time) * Δ + 1) + (K.params.latency cap i : Time) * Δ +
      progLen F K cap i (⟨Δ, hΔ, allAwake⟩ : Env V) + Δ + 2) allAwake
      (fun _ => allAwake_apply _ _) key' z hz hk1
      hf cap i hi
  obtain ⟨rho, hpt, hk, hs, hrel, hc, hw, he, hs', hp, hpa, ht', -⟩ :=
    healthy_witness_sel_at (tx := 0) key hn3 hΔ _ ha hn hΔ1 cap i g key' sel hsel
      _ (selected_of_duty F _ key' sel hduty)
      ((by rw [realPoint_env]; exact hgood :
        _ ∨ _).imp_right (beta_margin_of_large ha.β_range.2 hn.2.2 _)) hprog
      (by linarith only [hheal, hrdy, hlat, hL, hΔ])
      (by linarith only [hheal, hrdy, hlat, hL, hΔ])
      (by linarith only [hheal, hrdy, hlat, hL, hΔ])
  exact ⟨i, ⟨_, rho⟩, quiet_of_realPoint hpt hrel hc,
    ⟨hw, by change rho.point.env.ΔAC = Δ; rw [Model.Run.point, realPoint_env]⟩,
    ⟨he, hs', hp, ht'⟩, hpa,
    hbad rho hs hk (congrArg EnvPoint.faultyAt hpt)⟩

omit ha hn

/-- Generic realizability, with active progress windows and fault growth. -/
theorem regimes_realizable (F : ChainShapeFamily O Info) (K : Contract ProgressReq)
    (ha : K.params.Admissible) (hf : ProgressFits K F) (ht : ProgressTolerant O K)
    (V : Type) [Fintype V] [DecidableEq V]
    (hn : K.params.Room (Fintype.card V)) : RealizableActive F K V := by
  have hn3 := three_le K V ha hn
  let key : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  refine ⟨fun cap i Δ hΔ1 => ?_, fun cap i Δ g hΔ1 _ => ?_,
    fun cap _ ho k hk hθk => ?_, fun Δ k hΔ1 => ?_,
    fun cap ho Δ g hΔ1 _ => ?_, ?_, ?_, ?_⟩
  · exact (quiet_sleepy F K V ha hn hf cap i Δ hΔ1).imp fun _ h => h.2
  · exact (quiet_healthy F K V ha hn hf cap i Δ g hΔ1).imp fun _ h => h.2
  · exact (quiet_stress F K V ha hn hf ht cap ho k hk hθk).imp fun _ h Δ h₁ =>
      (h Δ h₁).imp fun _ h => h.2
  · obtain ⟨r, T, b₀, b₁, -, h⟩ := quiet_outage F K V ha hn Δ k hΔ1
    exact ⟨r, T, b₀, b₁, h⟩
  · obtain ⟨i, r, -, h⟩ := quiet_badProposer F K V ha hn hf ht cap ho Δ g hΔ1
    exact ⟨i, r, h⟩
  · intro cap i Δ hΔ
    obtain ⟨r, -, hv, hnexc, hAC, he, hs, hcs, -, -, hp, hl, hgrowth, hpa⟩ :=
      growing_live_witness F K key hn3 ha hn hf cap i Δ 0 0 0 hΔ
    exact ⟨r, hv, hnexc, hAC,
      ⟨⟨he.psync le_rfl (by rwa [hAC]), hs, hcs⟩, hp, hl⟩, hgrowth, hpa⟩
  · intro cap i Δ g hΔ hg
    obtain ⟨r, -, hv, hnexc, hAC, he, -, -, hh, hch, hp, hl, hgrowth, hpa⟩ :=
      growing_live_witness F K key hn3 ha hn hf cap i Δ g
        (max g 0 + (K.params.heal cap i : Time) * Δ)
        (max g 0 + (K.params.catchUp : Time) * Δ + 1) hΔ
    exact ⟨r, hv, hnexc, hAC,
      ⟨he, ⟨he.psync le_rfl (by rwa [hAC]), hh, he.slowWithin le_rfl (by rwa [hAC]), hch⟩,
        by simpa only [System.ready, System.cDur, hAC] using hp,
        by simpa only [System.heal, hAC] using hl⟩,
      by simpa only [System.heal, hAC] using hgrowth,
      by simpa only [System.ready, System.cDur, hAC] using hpa⟩
  · intro Δ k hΔ
    obtain ⟨r, T, b₀, b₁, u, κ, -, h⟩ := growing_outage_witness F K key hn3 ha hn Δ k hΔ
    exact ⟨r, T, b₀, b₁, u, κ, h⟩

/-! ## The regimes occur on quiet runs

A protocol whose blocks can change its validator set gets its examples from here: on a quiet run
nothing changes, and one validator at most is faulty. -/

section Occurs
open Model

/-- If quiet clean runs in the regimes of a fixed validator set are in the regimes `R`, then `R`
occurs. -/
theorem occurs_of_quiet (F : ChainShapeFamily O Info) {L : Leaders (compiled F)} (hL : L.Observes)
    {K : Advert} (ha : K.params.Admissible) (hf : ProgressFits K.contract F)
    (ht : ProgressTolerant O K.contract) (V : Type) [Fintype V] [DecidableEq V]
    (hP : L.progress V = shapeProgress F V) (hn : K.params.Room (Fintype.card V))
    {R : Regimes (compiled F)}
    (healthy : ∀ {E : Env V} (rho : Model.Run (compiled F) E) g, Quiet rho → rho.ExecutionValid →
      ¬ rho.HashCollision → Healthy L K rho g → R.healthy rho g)
    (sleepy : ∀ {E : Env V} (rho : Model.Run (compiled F) E), Quiet rho → rho.ExecutionValid →
      ¬ rho.HashCollision → Sleepy L K rho → R.sleepy rho)
    (outage : ∀ {E : Env V} (rho : Model.Run (compiled F) E) T b₀ b₁, Quiet rho →
      rho.ExecutionValid → ¬ rho.HashCollision → Outage L K rho T b₀ b₁ → R.outage rho T b₀ b₁) :
    Occurs L K R V where
  sleepy cap i Δ h₁ := by
    obtain ⟨⟨E, rho⟩, q, ⟨⟨hv, hc, hst⟩, hA⟩, ⟨hs, hp, hl⟩, -⟩ :=
      quiet_sleepy F K.contract V ha hn hf cap i Δ h₁
    rw [← hP] at hs hp
    exact ⟨E, rho, ⟨hA, hv.toStructuralValid, hv.unforged, hc⟩,
      hst, ⟨sleepy rho q hv hc ((sleepy_iff hL rho).1 hs), hp⟩, hl⟩
  sleepyGrowth cap i Δ h₁ := by
    obtain ⟨⟨E, rho⟩, q, hv, hc, hA, he, hs, hcs, -, -, hp, -, hg, -⟩ :=
      growing_live_witness F K.contract (Fintype.equivFin V).symm (three_le K.contract V ha hn) ha
        hn hf cap i Δ 0 0 0 h₁
    rw [← hP] at hcs hp
    exact ⟨E, rho, ⟨hA, hv.toStructuralValid, hv.unforged, hc⟩,
      ⟨sleepy rho q hv hc ((sleepy_iff hL rho).1
      ⟨he.psync le_rfl (by rwa [hA]), hs, hcs⟩), hp⟩, hg⟩
  fewAwake cap _ ho k hk hθ := by
    obtain ⟨i, hi⟩ := quiet_stress F K.contract V ha hn hf ht cap ho k hk hθ
    refine ⟨i, fun Δ h₁ => ?_⟩
    obtain ⟨⟨E, rho⟩, q, ⟨⟨hv, hc, hst⟩, hA⟩, ⟨hs, hp, hl⟩, hw, -⟩ := hi Δ h₁
    rw [← hP] at hs hp
    exact ⟨E, rho, ⟨hA, hv.toStructuralValid, hv.unforged, hc⟩,
      hst, ⟨sleepy rho q hv hc ((sleepy_iff hL rho).1 hs), hp⟩, hl,
      hw⟩
  healthy cap i Δ g h₁ _ := by
    obtain ⟨⟨E, rho⟩, q, ⟨⟨hv, hc, hst⟩, hA⟩, ⟨he, hs, hp, hl⟩, hg, -⟩ :=
      quiet_healthy F K.contract V ha hn hf cap i Δ g h₁
    rw [← hP] at hs hp
    exact ⟨E, rho, ⟨hA, hv.toStructuralValid, hv.unforged, hc⟩,
      hst, ⟨(sysOf_eagerFrom_iff rho g).1 he,
      healthy rho g q hv hc ((healthy_iff hL rho g).1 hs), hp⟩, hl, hg⟩
  healthyGrowth cap i Δ g h₁ _ := by
    obtain ⟨⟨E, rho⟩, q, hv, hc, hA, he, -, -, hs, hcs, hp, -, hg, -⟩ :=
      growing_live_witness F K.contract (Fintype.equivFin V).symm (three_le K.contract V ha hn) ha
        hn hf cap i Δ g (max g 0 + (K.params.heal cap i : Time) * Δ)
        (max g 0 + (K.params.catchUp : Time) * Δ + 1) h₁
    subst hA
    rw [← hP] at hcs hp
    exact ⟨E, rho, ⟨rfl, hv.toStructuralValid, hv.unforged, hc⟩, ⟨(sysOf_eagerFrom_iff rho g).1 he,
      healthy rho g q hv hc ((healthy_iff hL rho g).1 ⟨he.psync le_rfl h₁, hs,
        he.slowWithin le_rfl h₁, hcs⟩),
      hp⟩, hg⟩
  outage Δ k h₁ := by
    obtain ⟨⟨E, rho⟩, T, b₀, b₁, q, ⟨⟨hv, hc, hst⟩, hA⟩, ho, hact, hk⟩ :=
      quiet_outage F K.contract V ha hn Δ k h₁
    subst hA
    rw [← hP] at ho
    exact ⟨E, rho, T, b₀, b₁, ⟨rfl, hv.toStructuralValid, hv.unforged, hc⟩, hst,
      outage rho T b₀ b₁ q hv hc ((outage_iff hL rho _ _ _).1 ho), hk, hact⟩
  outageGrowth Δ k h₁ := by
    obtain ⟨⟨E, rho⟩, T, b₀, b₁, u, κ, q, hv, hc, hA, ho, hact, hk, hu, hκ, huf, w, t, h3, h4,
      h5, h6⟩ := growing_outage_witness F K.contract (Fintype.equivFin V).symm
        (three_le K.contract V ha hn) ha hn Δ k h₁
    subst hA
    rw [← hP] at ho
    exact ⟨E, rho, T, b₀, b₁, u, κ, ⟨rfl, hv.toStructuralValid, hv.unforged, hc⟩,
      outage rho T b₀ b₁ q hv hc ((outage_iff hL rho _ _ _).1 ho), hk, hact, hu, hκ, huf, w, t, h3,
      h5, h4, h6⟩

end Occurs

end Consensus.Shape
end

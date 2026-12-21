module
public import ConsensusLean.Spec.Correct
public import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Adequate
import ConsensusLean.Lemmas.Model.SysLog

public section

/-! # One-run correctness and the system-level definition

`Correct` (`Spec/Correct`) states correctness on single runs of the execution model;
`CorrectProtocol` (`Spec/Problem/CorrectProtocol`) states it on an abstract system with a progress
reader. For leaders that observe the family's own participation role (`Leaders.Observes`) the two
property tables are equivalent (`runCorrect_iff_behaviour`), and the system-level witnesses give the
one-run ones (`occurs_of_realizable`). The proofs work on the system-level definition. -/

namespace Consensus

open Model Blocks

variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V} {L : Leaders F} {K : Advert}

/-- The committee the leaders name is the one the protocol declares. -/
abbrev Model.Leaders.Observes (L : Leaders F) : Prop :=
  ∀ pub t, L.committee pub t = (F pub).participationRole t

/-- The system-level contract with the same numbers and leader patterns. -/
abbrev Advert.contract (K : Advert) : Contract ProgressReq :=
  ⟨K.Idx, K.idx_nonempty, K.params, fun c i => .recur (K.progress c i)⟩

/-- The observed committee is the selected population of the system's external data. -/
theorem selected_eq (hL : L.Observes) (rho : Run F E) :
    (sysExternal O F V).selected E (rho.key, rho.sel) = committee L rho := by
  funext t
  unfold committee
  rw [hL]
  rfl

theorem sleepy_iff (hL : L.Observes) (rho : Run F E) :
    (sysOf O F V).Sleepy (L.progress V).toExternal K.contract ⟨E, rho⟩ ↔ Sleepy L K rho := by
  unfold Sleepy
  rw [← selected_eq hL rho]
  exact and_congr (sysOf_delivers_iff rho _ _ _) Iff.rfl

theorem healthy_iff (hL : L.Observes) (rho : Run F E) (g : Time) :
    (sysOf O F V).Healthy (L.progress V).toExternal K.contract g ⟨E, rho⟩ ↔
      Healthy L K rho g := by
  unfold Healthy
  rw [← selected_eq hL rho]
  exact and_congr (sysOf_delivers_iff rho _ _ _) Iff.rfl

theorem outage_iff (hL : L.Observes) (rho : Run F E) (T b₀ b₁ : Time) :
    (sysOf O F V).Outage (L.progress V).toExternal K.contract T b₀ b₁ ⟨E, rho⟩ ↔
      Outage L K rho T b₀ b₁ := by
  unfold Outage
  rw [← selected_eq hL rho]
  exact and_congr Iff.rfl (and_congr
    (and_congr (sysOf_delivers_iff rho _ _ _) (sysOf_delivers_iff rho _ _ _)) Iff.rfl)

private theorem untag (rho : Run F E) (v : V) (i : Nat) :
    {o' | (⟨E, o'⟩ : (sysOf O F V).Obs) ∈ (sysOf O F V).view ⟨E, rho⟩ v i} = rho.ViewIdx v i := by
  ext o; constructor
  · rintro ⟨o', h, he⟩; cases he; exact h
  · intro h; exact ⟨o, h, rfl⟩

private theorem untag_evidence (rho : Run F E) (d : Time) :
    {o' | (⟨E, o'⟩ : (sysOf O F V).Obs) ∈ (sysOf O F V).honestEvidenceBy ⟨E, rho⟩ d} =
      evidenceBy rho d := by
  ext o; constructor
  · rintro ⟨v, i, h1, h2, h3, o', h, he⟩; cases he; exact ⟨v, i, h1, h2, h3, h⟩
  · rintro ⟨v, i, h1, h2, h3, h⟩; exact ⟨v, i, h1, h2, h3, o, h, rfl⟩

omit [DecidableEq V] in
private theorem slash_iff (rho : Run F E) {A B : Set (protoOf F E).Object} (e : A = B) (x : V) :
    rho.Slashable A x ↔ rho.Slashable B x := e ▸ Iff.rfl

private theorem convicted_eq (rho : Run F E) (u v : V) (i j : Nat) :
    convicted ((sysOf O F V).convicts ⟨E, rho⟩)
      ((sysOf O F V).view ⟨E, rho⟩ u i ∪ (sysOf O F V).view ⟨E, rho⟩ v j) =
    convicted rho.Slashable (rho.ViewIdx u i ∪ rho.ViewIdx v j) := by
  have e : {o' | (⟨E, o'⟩ : (sysOf O F V).Obs) ∈ (sysOf O F V).view ⟨E, rho⟩ u i ∪
      (sysOf O F V).view ⟨E, rho⟩ v j} = rho.ViewIdx u i ∪ rho.ViewIdx v j := by
    rw [← untag rho u i, ← untag rho v j]; rfl
  ext x; simp only [convicted, Finset.mem_filter]
  exact and_congr Iff.rfl (slash_iff rho e x)

private theorem nonfinal {cap : Capability} (h : cap ≠ .final) :
    cap = .available ∨ cap = .stable := by
  cases cap <;> simp_all

/-- The system-level table gives the one-run table on every valid run. -/
theorem runCorrect_of_behaviour (hL : L.Observes)
    (h : Behaviour (sysOf O F V) (L.progress V) K.contract) (rho : Run F E)
    (hv : rho.ExecutionValid) :
    RunCorrect L K rho where
  nonFraming v d hd hs := h.nonFraming ⟨E, rho⟩ hv v d hd
    ((slash_iff rho (untag_evidence rho d) v).2 hs)
  nested c₁ c₂ g₁ g₂ hc h₁ h₂ := h.nested c₁ c₂ g₁ g₂ hc h₁ h₂ ⟨E, rho⟩ hv
  finalMonotone g hg := h.finalMonotone g hg ⟨E, rho⟩ hv
  finalAccountable g hg := by
    refine (h.finalAccountable g hg ⟨E, rho⟩ hv trivial).imp_left fun ha u v i j a b c d => ?_
    refine (ha u v i j a b c d).imp_right fun hc => ?_
    exact (convicted_eq rho u v i j) ▸ hc
  healthyLive cap g hg i gst hH hP := h.healthyLive cap g hg i gst ⟨E, rho⟩ hv
    ⟨(healthy_iff hL rho gst).2 hH, hP⟩
  sleepySafe cap g hc hg hS := h.sleepySafe cap g (nonfinal hc) hg ⟨E, rho⟩ hv
    ((sleepy_iff hL rho).2 hS)
  sleepyLive cap g hc hg i hS hP := h.sleepyLive cap g (nonfinal hc) hg i ⟨E, rho⟩ hv
    ⟨(sleepy_iff hL rho).2 hS, hP⟩
  healedSafe cap g hc hg i gst hH hP := h.healedSafe cap g (nonfinal hc) hg i gst ⟨E, rho⟩ hv
    ⟨(healthy_iff hL rho gst).2 hH, hP⟩
  persists g hg T b₀ b₁ hO := h.persists g hg T b₀ b₁ ⟨E, rho⟩ hv ((outage_iff hL rho _ _ _).2 hO)

/-- The one-run table on every valid run gives the system-level table: the system's laws hold for
every family (`sysOf_laws`). -/
theorem behaviour_of_runCorrect (hL : L.Observes) (ha : K.params.Admissible)
    (hs : O.Serves)
    (h : ∀ (E : Env V) (rho : Run F E), rho.ExecutionValid → RunCorrect L K rho) :
    Behaviour (sysOf O F V) (L.progress V) K.contract where
  laws := sysOf_laws O F V
  admissible := ha
  serves := hs
  nonFraming := fun ⟨E, rho⟩ hv v d hd hc => (h E rho hv).nonFraming v d hd
    ((slash_iff rho (untag_evidence rho d) v).1 hc)
  nested c₁ c₂ g₁ g₂ hc h₁ h₂ := fun ⟨E, rho⟩ hv => (h E rho hv).nested c₁ c₂ g₁ g₂ hc h₁ h₂
  finalMonotone g hg := fun ⟨E, rho⟩ hv => (h E rho hv).finalMonotone g hg
  finalAccountable g hg := by
    rintro ⟨E, rho⟩ hv -
    refine ((h E rho hv).finalAccountable g hg).imp_left fun ha u v i j a b c d => ?_
    refine (ha u v i j a b c d).imp_right fun hc => ?_
    exact (convicted_eq rho u v i j).symm ▸ hc
  healthyLive cap g hg i gst := fun ⟨E, rho⟩ hv ⟨hH, hP⟩ => (h E rho hv).healthyLive cap g hg i gst
    ((healthy_iff hL rho gst).1 hH) hP
  sleepySafe cap g hc hg := fun ⟨E, rho⟩ hv hS => (h E rho hv).sleepySafe cap g
    (by rcases hc with rfl | rfl <;> decide) hg ((sleepy_iff hL rho).1 hS)
  sleepyLive cap g hc hg i := fun ⟨E, rho⟩ hv ⟨hS, hP⟩ => (h E rho hv).sleepyLive cap g
    (by rcases hc with rfl | rfl <;> decide) hg i ((sleepy_iff hL rho).1 hS)
    hP
  healedSafe cap g hc hg i gst := fun ⟨E, rho⟩ hv ⟨hH, hP⟩ => (h E rho hv).healedSafe cap g
    (by rcases hc with rfl | rfl <;> decide) hg i gst ((healthy_iff hL rho gst).1 hH)
    hP
  persists g hg T b₀ b₁ := fun ⟨E, rho⟩ hv hO => (h E rho hv).persists g hg T b₀ b₁
    ((outage_iff hL rho _ _ _).1 hO)

/-- **The two definitions of behaviour agree**: the one-run table on every valid run, with the two
checks on the numbers and the outputs, is the system-level table. -/
theorem runCorrect_iff_behaviour (hL : L.Observes) :
    (K.params.Admissible ∧ O.Serves ∧
      ∀ (E : Env V) (rho : Run F E), rho.ExecutionValid → RunCorrect L K rho) ↔
      Behaviour (sysOf O F V) (L.progress V) K.contract :=
  ⟨fun h => behaviour_of_runCorrect hL h.1 h.2.1 h.2.2,
    fun h => ⟨h.admissible, h.serves, fun _ rho hv => runCorrect_of_behaviour hL h rho hv⟩⟩

/-- One-run correctness from system-level correctness on every finite validator type. -/
theorem Correct.of_system (hL : L.Observes)
    (h : ∀ (V : Type) [Fintype V] [DecidableEq V],
      CorrectProtocol (sysOf O F V) (L.progress V) K.contract) : Correct L K where
  admissible := (h Empty).behaviour.admissible
  serves := (h Empty).behaviour.serves
  runs V _ _ _ rho hv := runCorrect_of_behaviour hL (h V).behaviour rho hv

/-- System-level correctness from one-run correctness and the system-level witnesses: adequacy
holds for every family (`sysOf_adequate`). -/
theorem Correct.system (hL : L.Observes) (h : Correct L K) (V : Type) [Fintype V] [DecidableEq V]
    (hr : K.params.Room (Fintype.card V) → Realizable (sysOf O F V) (L.progress V) K.contract) :
    CorrectProtocol (sysOf O F V) (L.progress V) K.contract :=
  ⟨behaviour_of_runCorrect hL h.admissible h.serves fun _ rho hv => h.runs V _ rho hv,
    sysOf_adequate _ rfl, hr⟩

/-- On a run that respects the schedule and sleep rules, a correct protocol meets the property
table, or a binding failed. -/
theorem Correct.with_excuses (h : Correct L K) {rho : Run F E} (hs : rho.StructuralValid) :
    RunCorrect L K rho ∨ rho.BindingFailure := by
  by_cases hb : rho.BindingFailure
  · exact .inr hb
  · simp only [Run.BindingFailure, not_or, not_not] at hb
    exact .inl (h.runs V E rho
      (rho.executionValid_iff_structuralValid.2 ⟨hs, hb.1, hb.2.1, hb.2.2⟩))

/-- The system-level witnesses give the one-run ones. -/
theorem occurs_of_realizable (hL : L.Observes)
    (h : Realizable (sysOf O F V) (L.progress V) K.contract) : Occurs L K (regimes L K) V where
  sleepy cap i Δ ΔF h₁ h₂ := by
    obtain ⟨⟨E, rho⟩, hv, hc, ha, hf, ⟨hs, hp, -⟩, hg⟩ := h.sleepyGrowth cap i Δ ΔF h₁ h₂
    exact ⟨E, rho, ⟨ha, hf, hv, hc⟩, (sleepy_iff hL rho).1 hs, hp, hg⟩
  healthy cap i Δ ΔF g h₁ h₂ h₃ h₄ := by
    obtain ⟨⟨E, rho⟩, hv, hc, ha, hf, ⟨-, hs, hp, -⟩, hg⟩ :=
      h.healthyGrowth cap i Δ ΔF g h₁ h₂ h₃ h₄
    exact ⟨E, rho, ⟨ha, hf, hv, hc⟩, (healthy_iff hL rho g).1 hs, hp, hg⟩
  healed cap i Δ ΔF g h₁ h₂ h₃ h₄ := by
    obtain ⟨⟨E, rho⟩, ⟨⟨hv, hc, -⟩, ha, hf⟩, ⟨-, hs, hp, -⟩, hg⟩ :=
      h.healthy cap i Δ ΔF g h₁ h₂ h₃ h₄
    exact ⟨E, rho, ⟨ha, hf, hv, hc⟩, (healthy_iff hL rho g).1 hs, hp, hg⟩
  outage Δ ΔF k h₁ h₂ := by
    obtain ⟨⟨E, rho⟩, T, b₀, b₁, u, κ, hv, hc, ha, hf, ho, hact, hk, hu, hκ, huf, w, t, h3, h4, h5,
      h6⟩ := h.outageGrowth Δ ΔF k h₁ h₂
    subst ha
    exact ⟨E, rho, T, b₀, b₁, u, κ, ⟨rfl, hf, hv, hc⟩, (outage_iff hL rho _ _ _).1 ho, hk, hact,
      hu, hκ, huf, w, t, h3, h5, h4, h6⟩

/-- **Few validators suffice** (outside the headline): each available or stable output has an index
at which it is served in the sleepy regime with at most `k` honest validators awake at any time, for
every `k ≥ 2` that the threshold `θ` allows against one faulty validator. The index is chosen before
the delays. -/
structure OccursFewAwake (L : Leaders F) (K : Advert) (R : Regimes F) (V : Type) [Fintype V]
    [DecidableEq V] : Prop where
  sleepy : ∀ cap, cap ≠ .final → (O.output cap).isSome →
    ∀ k : Nat, 2 ≤ k → K.params.θ * ((k : ℚ) + 1) < (k : ℚ) →
      ∃ i, ∀ Δ ΔF : Time, 1 < Δ → 1 < ΔF → ∃ (E : Env V) (rho : Run F E),
        CleanAt Δ ΔF rho ∧ R.sleepy rho ∧ LedOn L K rho cap i 0 rho.horizon ∧
          rho.point.TxLiveActive (delays rho K.params.catchUp) 0
            (delays rho (K.params.latency cap i)) ∧ rho.point.AwakeAtMost k

/-- The system-level stress witness gives the one-run one. -/
theorem occursFewAwake_of_realizable (hL : L.Observes)
    (h : Realizable (sysOf O F V) (L.progress V) K.contract) :
    OccursFewAwake L K (regimes L K) V where
  sleepy cap hc ho k hk hθ := by
    obtain ⟨i, hi⟩ := h.sleepyStress cap (nonfinal hc) ho k hk hθ
    refine ⟨i, fun Δ ΔF h₁ h₂ => ?_⟩
    obtain ⟨⟨E, rho⟩, ⟨⟨hv, hx, -⟩, ha, hf⟩, ⟨hs, hp, ht⟩, hw⟩ := hi Δ ΔF h₁ h₂
    exact ⟨E, rho, ⟨ha, hf, hv, hx⟩, (sleepy_iff hL rho).1 hs, hp, ht, hw⟩

end Consensus

end

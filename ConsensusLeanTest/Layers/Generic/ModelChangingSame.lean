module
public import ConsensusLeanTest.Layers.Generic.ModelChanging
public import ConsensusLeanTest.Layers.Generic.ModelSame

@[expose] public section

/-! # Nothing is lost for a changing validator set

With today's leaders and committees as the draw (`slots`), `CorrectChanging` says the same as the
three statements of `Spec/Dynamic/Correct`, for every protocol: `sameChanging`. And changes occur
as they do there: `changesOccur_same`. The guarantees of
`Keeps` go through `keeps_iff`, as for a fixed set; the two guarantees about requests are today's
`RequestsRun`. No level reads this file. -/

namespace Consensus.Layers.Model

open Consensus.Model Blocks

variable {O : OutputSchema} {F : ProtocolFamily O}

/-- The new definition, for every validator set and environment. -/
def AllCorrectChanging (L : Leaders F) (K : Advert) (W : ∀ pub, Dynamic.SetView F pub)
    (lag : K.Idx → Nat) (list : ∀ pub, (F pub).Object → List Tx) (α : ℚ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Env V),
    CorrectChanging F W (fun s => slots L K (cap s)) (fun s => pace K (cap s)) (numbers K α) lag
      list E

variable {L : Leaders F} {K : Advert} {W : ∀ pub, Dynamic.SetView F pub}

section Proof

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {rho : Run F E} {c : Capability}
  {α : ℚ}

theorem healthyChanging_iff {g : Int} :
    HealthyChanging (W (pubOf E)) rho (slots L K c) (numbers K α).healthy g ↔
      (Dynamic.regimes L K W).healthy rho g := by
  change _ ↔ Dynamic.HealthyService L K rho g ∧ Dynamic.FaultsBelow K (W (pubOf E)) rho
  unfold HealthyChanging Dynamic.HealthyService
  rw [← watched_eq]
  rfl

/-- What convicts for a changing set is today's accountability by weight. -/
theorem convict_changing (rho : Run F E) (g : O.Id) :
    (∀ u v i j, i ≤ rho.events.length → j ≤ rho.events.length →
      rho.point.HonestAt u (rho.cutTime i) → rho.point.HonestAt v (rho.cutTime j) →
      Compatible (rho.readIdx g u i) (rho.readIdx g v j) ∨
        ConvictChanging (W (pubOf E)) rho α u i v j) ↔
    (Dynamic.WeightAccountable (W (pubOf E)) rho α g ∨ rho.HashCollision) := by
  constructor
  · intro h
    by_cases hc : rho.HashCollision
    · exact Or.inr hc
    · exact Or.inl fun u i v j hu hv => (h u v i j hu.1 hv.1 hu.2 hv.2).imp_right fun h =>
        h.resolve_right hc
  · rintro (h | h) u v i j hi hj hu hv
    · exact (h u i v j ⟨hi, hu⟩ ⟨hj, hv⟩).imp_right Or.inl
    · exact Or.inr (Or.inr h)

/-- Liveness of the requests as a ledger, in today's words. -/
theorem requests_live_iff {n D : Nat} {t₀ : Int} :
    ((requests (W (pubOf E)) n).shown rho).Live
      (fun v i => (W (pubOf E)).requests (Dynamic.stateAt rho v i)) t₀
      ((requests (W (pubOf E)) n).delays rho (D + 1)) ↔
    ∀ x t t', rho.point.SubmittedToSome x t →
      (Valset.Request.decode (Fintype.card V) x).isSome →
      max t t₀ + E.ΔAC + delays rho D ≤ t' → t' ≤ rho.horizon →
      ∀ v, rho.point.Ready (n * E.ΔAC) v t' →
        x ∈ (W (pubOf E)).requests (Dynamic.stateAt rho v ((reads rho).endCut t')) := by
  have e : ∀ t : Int, max t t₀ + (requests (W (pubOf E)) n).delays rho (D + 1) =
      max t t₀ + E.ΔAC + delays rho D := fun t => by
    simp only [System.delays, delays, requests, system, Nat.cast_add, Nat.cast_one,
      Int.add_mul, Int.one_mul]
    omega
  exact ⟨fun h x t t' hx hd ht hl v hv => h x t t' ⟨hx, hd⟩ ((e t).trans_le ht) hl v hv,
    fun h x t t' hx ht hl v hv => h x t t' hx.1 hx.2 ((e t).symm.trans_le ht) hl v hv⟩

/-- The two guarantees about requests are today's `RequestsRun`. -/
theorem requestsRun_iff {lag : K.Idx → Nat} :
    (LiveAgain (S := requests (W (pubOf E)) K.params.catchUp)
        (fun rho g => HealthyChanging (W (pubOf E)) rho (slots L K .final) (numbers K α).healthy g)
        (lucky (slots L K .final) K.params.catchUp) (pace K .final) rho
        (fun v i => (W (pubOf E)).requests (Dynamic.stateAt rho v i)) ∧
      RequestsApply (W (pubOf E)) (slots L K .final) (pace K .final) (numbers K α).healthy
        K.params.catchUp lag rho) ↔
    Dynamic.RequestsRun L K W lag rho := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i gst hh hl => requests_live_iff.1 (h1 i gst (healthyChanging_iff.2 hh) hl),
      fun i gst hh hl u k v j hu hj hv hd =>
        h2 i gst (healthyChanging_iff.2 hh) hl u k v j hu hj hv hd⟩
  · intro h
    exact ⟨fun i g hh hl => requests_live_iff.2 (h.finalized i g (healthyChanging_iff.1 hh) hl),
      fun i g hh hl u k v j hu hj hv hd =>
        h.effective i g (healthyChanging_iff.1 hh) hl u k v j hu hj hv hd⟩

end Proof

/-- **For a changing set the new definition says exactly what the certified one says.** -/
theorem sameChanging (lag : K.Idx → Nat) (list : ∀ pub, (F pub).Object → List Tx) (α : ℚ) :
    AllCorrectChanging L K W lag list α ↔
      Dynamic.AlwaysCorrect W list α ∧ Dynamic.SleepyCorrect L K W ∧
        Dynamic.HealthyCorrect L K W lag := by
  have key : ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Env V),
      Keeps (changing (W (pubOf E)) (fun s => slots L K (cap s)) (numbers K α))
        (fun s => slots L K (cap s)) (fun s => pace K (cap s)) K.params.catchUp K.params.recovery
        (list (pubOf E)) ↔
      ∀ rho : Run F E, rho.StructuralValid →
        AlwaysRun rho (list _) (Dynamic.WeightAccountable (W (pubOf E)) rho α) ∧
        (SleepyRun L K rho ((Dynamic.regimes L K W).sleepy rho)
          ((Dynamic.regimes L K W).outage rho) ∨ rho.Forgery ∨ rho.HashCollision) ∧
        (HealthyRun L K rho ((Dynamic.regimes L K W).healthy rho) ∨ rho.Forgery ∨
          rho.HashCollision) :=
    fun V _ _ E => keeps_iff (fun _ _ => and_congr sleepy_iff Iff.rfl)
      (fun _ _ _ => healthyChanging_iff) (fun _ _ _ _ => and_congr outage_iff Iff.rfl)
      (fun rho g _ => convict_changing rho g)
  constructor
  · intro h
    refine ⟨fun V _ _ E rho hr => ⟨((key V E).1 (h V E).keeps rho hr).1, (h V E).read rho hr⟩,
      fun V _ _ E rho hr => ((key V E).1 (h V E).keeps rho hr).2.1, fun V _ _ E rho hr => ?_⟩
    by_cases hb : rho.Forgery ∨ rho.HashCollision
    · exact Or.inr hb
    · exact Or.inl ⟨(((key V E).1 (h V E).keeps rho hr).2.2).resolve_right hb,
        requestsRun_iff.1 ⟨((h V E).final _ rfl rho hr).resolve_left hb,
          ((h V E).apply rho hr).resolve_left hb⟩⟩
  · rintro ⟨hA, hS, hH⟩ V _ _ E
    refine ⟨(key V E).2 fun rho hr => ⟨(hA V E rho hr).1, hS V E rho hr,
        (hH V E rho hr).imp_left And.left⟩, fun rho hr => (hA V E rho hr).2,
      fun f hf rho hr => ?_, fun rho hr => ?_⟩
    · obtain rfl := Option.some.inj hf
      exact or_iff_not_imp_left.2 fun hb =>
        (requestsRun_iff.2 ((hH V E rho hr).resolve_right hb).2).1
    · exact or_iff_not_imp_left.2 fun hb =>
        (requestsRun_iff.2 ((hH V E rho hr).resolve_right hb).2).2

theorem takesEffect_iff {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {rho : Run F E}
    {α : ℚ} {lag : K.Idx → Nat} {P : Valset.RequestKind → Prop} :
    TakesEffect W (slots L K .final) (pace K .final) (numbers K α).healthy K.params.catchUp lag rho
      P ↔ Dynamic.TakesEffect L K W lag rho P :=
  ⟨fun ⟨i, g, u, k, v, j, pre, x, post, o, hh, h⟩ =>
      ⟨i, g, u, k, v, j, pre, x, post, o, healthyChanging_iff.1 hh, h⟩,
    fun ⟨i, g, u, k, v, j, pre, x, post, o, hh, h⟩ =>
      ⟨i, g, u, k, v, j, pre, x, post, o, healthyChanging_iff.2 hh, h⟩⟩

/-- **Changes occur exactly as the certified statement says.** -/
theorem changesOccur_same (V : Type) [Fintype V] [DecidableEq V] (lag : K.Idx → Nat) (α : ℚ) :
    ChangesOccur F W (fun s => slots L K (cap s)) (fun s => pace K (cap s)) (numbers K α) lag V ↔
      Dynamic.ChangesOccur L K W lag V := by
  constructor
  · intro h
    obtain ⟨E₁, r₁, c₁, h₁⟩ := h.deposit
    obtain ⟨E₂, r₂, c₂, h₂⟩ := h.exit
    obtain ⟨E₃, r₃, c₃, s₃, h₃⟩ := h.sleepy .available
    obtain ⟨E₄, r₄, T, b₀, b₁, c₄, o₄, h₄⟩ := h.outage
    obtain ⟨E₅, r₅, i, g, v, j, c₅, hh, h₅⟩ := h.beyond
    exact ⟨⟨E₁, r₁, c₁, takesEffect_iff.1 h₁⟩, ⟨E₂, r₂, c₂, takesEffect_iff.1 h₂⟩,
      ⟨E₃, r₃, c₃, ⟨sleepy_iff.1 s₃.1, s₃.2⟩, h₃⟩,
      ⟨E₄, r₄, T, b₀, b₁, c₄, ⟨outage_iff.1 o₄.1, o₄.2⟩, h₄⟩,
      ⟨E₅, r₅, i, g, v, j, c₅, healthyChanging_iff.1 hh, h₅⟩⟩
  · intro h
    obtain ⟨E₁, r₁, c₁, h₁⟩ := h.deposit
    obtain ⟨E₂, r₂, c₂, h₂⟩ := h.exit
    obtain ⟨E₃, r₃, c₃, s₃, h₃⟩ := h.sleepy
    obtain ⟨E₄, r₄, T, b₀, b₁, c₄, o₄, h₄⟩ := h.outage
    obtain ⟨E₅, r₅, i, g, v, j, c₅, hh, h₅⟩ := h.beyond
    exact ⟨⟨E₁, r₁, c₁, takesEffect_iff.2 h₁⟩, ⟨E₂, r₂, c₂, takesEffect_iff.2 h₂⟩,
      fun _ => ⟨E₃, r₃, c₃, ⟨sleepy_iff.2 s₃.1, s₃.2⟩, h₃⟩,
      ⟨E₄, r₄, T, b₀, b₁, c₄, ⟨outage_iff.2 o₄.1, o₄.2⟩, h₄⟩,
      ⟨E₅, r₅, i, g, v, j, c₅, healthyChanging_iff.2 hh, h₅⟩⟩

end Consensus.Layers.Model
end

module
public import ConsensusLeanTest.Layers.Execution.Model
public import ConsensusLean.Spec.Occurs
public import ConsensusLeanTest.Layers.Execution.ModelOccurs
import ConsensusLean.Lemmas.Model.Alone

@[expose] public section

/-! # Nothing is lost for today's model

`slots` states today's leaders and committees as a condition on the draw. With it the new
definition says the same as the certified one (`Spec/Correct`), for every protocol: `same`. No level
reads this file. -/

namespace Consensus.Layers.Model

open Consensus.Model Blocks

variable {O : OutputSchema} {F : ProtocolFamily O}

/-- The members of the watched committee at `t`. -/
def watched (L : Leaders F) {V : Type} [Fintype V] {E : Env V} (d : Drawn F E) (t : Time) :
    Finset V :=
  (L.committee (pubOf E) t).elim Finset.univ fun r => (d.sel r).map d.key.toEmbedding

/-- **Slots, leaders and committees, as a condition on the draw.** -/
def slots (L : Leaders F) (K : Advert) (c : Capability) : Draw F K.Idx where
  sleepy {_ _ _ E} d := d.point.CommitteeSleepyOn (watched L d) K.params.θ 0
    (K.params.catchUp * E.ΔAC) (K.params.committeeAhead * E.ΔAC) 0 d.point.horizon
  outage {_ _ _ E} d := ∀ δ, 0 ≤ δ → δ ≤ K.params.η * E.ΔAC →
    d.point.CommitteeSleepyOn (fun t => watched L d (max 0 (t - δ))) K.params.θ
      (K.params.η * E.ΔAC) (max (K.params.catchUp * E.ΔAC) (K.params.η * E.ΔAC - 1))
      (K.params.committeeAhead * E.ΔAC) 0 d.point.horizon
  healthy {_ _ _ _} g d :=
    d.point.CommitteeHealthyOn (watched L d) K.params.βK (max g 0) d.point.horizon
  lucky {_ _ _ E} i a b d := PatternRecurrence d.point d.key (fun s => d.sel (L.role (pubOf E) s))
    (L.grid (pubOf E)) (K.progress c i) (K.params.catchUp * E.ΔAC) a (b.getD d.point.horizon)
  later h ha t ht _ hd := h t ((max_le_max_right 0 ha).trans ht) hd hd

/-- The pace of one ledger. -/
def pace (K : Advert) (c : Capability) : Pace K.Idx :=
  ⟨K.params.latency c, fun i _ => K.params.heal c i, K.params.catchUp⟩

variable (L : Leaders F) (K : Advert)

/-- The numbers, with their new names. -/
def numbers (K : Advert) (α : ℚ) : Numbers where
  sleepy := ⟨K.params.θ, K.params.catchUp, K.params.ahead⟩
  healthy := ⟨K.params.β, K.params.slowDelay⟩
  outage := ⟨K.params.lag, K.params.budget, K.params.η⟩
  recovery := K.params.recovery
  convicted := α

/-- The new definition, for every validator set and environment. -/
def AllCorrect (list : ∀ pub, (F pub).Object → List Tx) (α : ℚ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Env V),
    Correct F (fun s => slots L K (cap s)) (fun s => pace K (cap s)) (numbers K α) list E

section Proof

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {rho : Run F E}

omit [DecidableEq V] in
theorem cutTime_nonneg (h : rho.StructuralValid) (i : Nat) : 0 ≤ rho.cutTime i := by
  unfold Run.cutTime
  split
  · exact le_rfl
  · split
    · exact (h.in_horizon _ (List.mem_of_getElem? ‹_›)).1
    · exact le_rfl

/-- `cap` the other way round. -/
def svc : Capability → Service
  | .final => .final
  | .stable => .stable
  | .available => .available

theorem cap_svc (c : Capability) : cap (svc c) = c := by cases c <;> rfl

theorem read_svc {c : Capability} {n : Nat} {g : O.Id} (h : O.output c = some g) :
    (system F E n).read (svc c) = some fun rho => rho.readIdx g := by
  simp [system, cap_svc, h]

theorem live_iff {c : Nat} {g : O.Id} {t₀ : Int} {D : Nat} :
    ((system F E c).shown rho).Live (rho.readIdx g) t₀ ((system F E c).delays rho (D + 1)) ↔
      (reads rho).TxLive (c * E.ΔAC) g t₀ (delays rho D) := by
  have e : ∀ t : Int, max t t₀ + (system F E c).delays rho (D + 1) =
      max t t₀ + E.ΔAC + delays rho D := fun t => by
    simp only [System.delays, delays, system, Nat.cast_add, Nat.cast_one,
      Int.add_mul, Int.one_mul]
    omega
  constructor
  · intro h x t t' hx ht hl v hv
    exact h x t t' hx ((e t).trans_le ht) hl v hv
  · intro h x t t' hx ht hl v hv
    exact h x t t' hx ((e t).symm.trans_le ht) hl v hv

theorem safe_iff {c : Nat} {g : O.Id} {t₀ : Int} :
    ((system F E c).shown rho).Safe (rho.readIdx g) t₀ ↔ (reads rho).ReadySafe (c * E.ΔAC) g t₀ :=
  ⟨fun h => ⟨fun u v i j hi hj hu hv => h.1 u v i j hi.1 hi.2 hj.1 hj.2 hu hv,
      fun v i j hi hij hj hu hv => h.2 v i j hi.1 hi.2 hij hj.1 hj.2 hu hv⟩,
    fun h => ⟨fun u v i j h1 h2 h3 h4 hu hv => h.1 u v i j ⟨h1, h2⟩ ⟨h3, h4⟩ hu hv,
      fun v i j h1 h2 hij h3 h4 hu hv => h.2 v i j ⟨h1, h2⟩ hij ⟨h3, h4⟩ hu hv⟩⟩

theorem convict_iff {α : ℚ} {u v : V} {i j : Nat} : Convict α rho u i v j ↔
    (Fintype.card V : ℚ) * α ≤
      (convicted rho.Slashable (rho.ViewIdx u i ∪ rho.ViewIdx v j)).card ∨ rho.HashCollision := by
  refine or_congr_left ⟨fun ⟨A, hA, h⟩ => h.trans ?_, fun h => ⟨_, fun x hx => ?_, h⟩⟩
  · exact_mod_cast Finset.card_le_card fun x hx => by simpa [convicted] using hA x hx
  · simpa [convicted] using hx

variable {L : Leaders F} {K : Advert} {c : Capability} {α : ℚ}

omit [DecidableEq V] in
theorem watched_eq : watched L (drawn rho) = committee L rho := by
  funext t
  change (L.committee (pubOf E) t).elim Finset.univ (fun r => (rho.sel r).map rho.key.toEmbedding)
    = _
  unfold committee
  cases L.committee (pubOf E) t <;> rfl

theorem sleepy_iff : Sleepy (slots L K c) (numbers K α).sleepy rho ↔
    Consensus.Sleepy L K rho := by
  unfold Sleepy Consensus.Sleepy
  rw [← watched_eq]
  rfl

theorem healthy_iff {g : Int} : Healthy (slots L K c) (numbers K α).healthy rho g ↔
    Consensus.Healthy L K rho g := by
  unfold Healthy Consensus.Healthy
  rw [← watched_eq]
  rfl

theorem outage_iff {T b₀ b₁ : Int} : Outage (slots L K c) (numbers K α).sleepy
    (numbers K α).outage rho T b₀ b₁ ↔
      Consensus.Outage L K rho T b₀ b₁ := by
  unfold Outage Consensus.Outage
  rw [← watched_eq]
  rfl

theorem kept_iff {n : Nat} {f g : O.Id} {T t₀ : Int} :
    ((system F E n).shown rho).Kept (rho.readIdx f) (rho.readIdx g) T t₀ ↔
      (reads rho).ProtectedReadyFrom (n * E.ΔAC) f g T t₀ :=
  ⟨fun h v hv t h1 h2 w hw => h v hv t h1 h2 w hw, fun h v hv t h1 h2 w hw => h v hv t h1 h2 w hw⟩

theorem getD_read {n : Nat} {g : O.Id} : (((system F E n).read .available).map (· rho)).getD
    (rho.readIdx g) = rho.readIdx ((O.output .available).getD g) := by
  simp only [system, cap]
  cases O.output .available <;> rfl

/-- Luck is today's pattern of honest leaders. -/
theorem lucky_iff {n : Nat} {i : K.Idx} {a : Int} {b : Option Int} :
    lucky (slots L K c) ((system F E n).draw rho) i a b ↔
      LedOn L K rho c i a (b.getD rho.horizon) := Iff.rfl

end Proof

theorem ne_final {s : Service} (h : s ≠ .final) : cap s ≠ .final := by cases s <;> simp_all [cap]

theorem svc_ne {c : Capability} (h : c ≠ .final) : svc c ≠ .final := by cases c <;> simp_all [svc]

section Keeps

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {L : Leaders F} {K : Advert}
  {X : Situations F E} {sl : Run F E → Prop} {out : Run F E → Time → Time → Time → Prop}
  {he : Run F E → Time → Prop} {acc : Run F E → O.Id → Prop}
  {list : (protoOf F E).Object → List Tx}

/-- **The guarantees in given situations are today's**, run by run, once the situations are
today's regimes and what convicts is today's accountability. For a fixed and for a changing set. -/
theorem keeps_iff (hs : ∀ s rho, X.sleepy s rho ↔ sl rho)
    (hh : ∀ s rho g, X.healthy s rho g ↔ he rho g)
    (ho : ∀ rho T b₀ b₁, X.outage rho T b₀ b₁ ↔ out rho T b₀ b₁)
    (hc : ∀ (rho : Run F E) g, rho.StructuralValid →
      ((∀ u v i j, i ≤ rho.events.length → j ≤ rho.events.length →
        rho.point.HonestAt u (rho.cutTime i) → rho.point.HonestAt v (rho.cutTime j) →
        Compatible (rho.readIdx g u i) (rho.readIdx g v j) ∨ X.convict rho u i v j) ↔
      (acc rho g ∨ rho.HashCollision))) :
    Keeps X (fun s => slots L K (cap s)) (fun s => pace K (cap s)) K.params.catchUp
      K.params.recovery list ↔
    ∀ rho : Run F E, rho.StructuralValid → AlwaysRun rho list (acc rho) ∧
      (SleepyRun L K rho (sl rho) (out rho) ∨ rho.Forgery ∨ rho.HashCollision) ∧
      (HealthyRun L K rho (he rho) ∨ rho.Forgery ∨ rho.HashCollision) := by
  constructor
  · intro h rho hr
    refine ⟨?_, or_iff_not_imp_right.2 fun hb => ?_, or_iff_not_imp_right.2 fun hb => ?_⟩
    · refine ⟨fun c₁ c₂ g₁ g₂ hc h₁ h₂ v i hi hv => ?_, fun g hg v i j hi hij hj hu hv => ?_,
        fun c g hg v i hi hv => ?_, (h.noneInvented rho hr).imp_left fun h c g hg => ?_,
        fun g hg => ?_, h.nobodyFramed rho hr⟩
      · exact h.fit.nested (svc c₁) (svc c₂) _ _ (by cases c₁ <;> cases c₂ <;> simp_all
          [svc, Capability.rank]) (read_svc h₁) (read_svc h₂) rho hr v i hi hv
      · exact (h.neverBack _ (read_svc hg) rho hr).grows v i j hi.1 hi.2 hij hj.1 hj.2 hu hv
      · exact h.fit.distinct (svc c) _ (read_svc hg) rho hr v i hi hv
      · exact h (svc c) g (by rwa [cap_svc])
      · exact (hc rho g hr).1 fun u v i j hi hj hu hv =>
          (h.neverBack _ (read_svc hg) rho hr).accountable u v i j hi hj hu hv
    · refine ⟨fun c g hc hg hs' => ?_, fun c g hc hg i hs' hl => ?_, fun g hg T b₀ b₁ ho' => ?_⟩
      · exact safe_iff.1 (((h.goesOn _ (svc_ne hc) _ (read_svc hg) rho hr).resolve_left hb).safe
          ((hs _ rho).2 hs'))
      · have := ((h.goesOn _ (svc_ne hc) _ (read_svc hg) rho hr).resolve_left hb).live i
          ((hs _ rho).2 hs')
        rw [cap_svc] at this
        exact live_iff.1 (this hl)
      · have := (h.lasts _ (read_svc (c := .stable) hg) rho hr).resolve_left hb T b₀ b₁
          ((ho rho T b₀ b₁).2 ho')
        erw [getD_read] at this
        exact kept_iff.1 this
    · refine ⟨fun c g hg i gst hh' hl => ?_, fun c g hc hg i gst hh' hl => ?_⟩
      · have := (h.liveAgain _ _ (read_svc hg) rho hr).resolve_left hb i gst ((hh _ rho gst).2 hh')
        rw [cap_svc] at this
        exact live_iff.1 (this hl)
      · have := (h.safeAgain _ (svc_ne hc) _ (read_svc hg) rho hr).resolve_left hb i gst
          ((hh _ rho gst).2 hh')
        rw [cap_svc] at this
        exact safe_iff.1 (this hl)
  · intro h
    refine ⟨fun s hs' f hf rho hr => ?_, fun s hs' f hf rho hr => ?_, fun s f hf rho hr => ?_,
      fun f hf rho hr => ?_, fun f hf rho hr => ?_, ⟨fun c c' f g hc' hf hg rho hr v i hi hv => ?_,
      fun c f hf rho hr v i hi hv => ?_⟩, fun rho hr => (h rho hr).1.noneInvented.imp_left
        fun h s g hg => h (cap s) g hg, fun rho hr => (h rho hr).1.nonFraming⟩ <;>
      obtain ⟨g₁, h₁, rfl⟩ := Option.map_eq_some_iff.1 hf
    · refine or_iff_not_imp_left.2 fun hb => ?_
      have h' := (h rho hr).2.1.resolve_right hb
      exact ⟨fun hx => safe_iff.2 (h'.sleepySafe _ _ (ne_final hs') h₁ ((hs _ rho).1 hx)),
        fun i hx hl => live_iff.2 (h'.sleepyLive _ _ (ne_final hs') h₁ i ((hs _ rho).1 hx) hl)⟩
    · exact or_iff_not_imp_left.2 fun hb i gst hx hl => safe_iff.2
        (((h rho hr).2.2.resolve_right hb).healedSafe _ _ (ne_final hs') h₁ i gst
          ((hh _ rho gst).1 hx) hl)
    · exact or_iff_not_imp_left.2 fun hb i gst hx hl => live_iff.2
        (((h rho hr).2.2.resolve_right hb).healthyLive _ _ h₁ i gst ((hh _ rho gst).1 hx) hl)
    · refine or_iff_not_imp_left.2 fun hb T b₀ b₁ hx => ?_
      erw [getD_read]
      exact kept_iff.2 (((h rho hr).2.1.resolve_right hb).persists _ h₁ T b₀ b₁
        ((ho rho T b₀ b₁).1 hx))
    · refine ⟨fun v i j h1 h2 hij h3 h4 => (h rho hr).1.finalMonotone _ h₁ v i j ⟨h1, h2⟩ hij
        ⟨h3, h4⟩, fun u v i j hi hj hu hv => ?_⟩
      exact (hc rho g₁ hr).2 ((h rho hr).1.finalAccountable _ h₁) u v i j hi hj hu hv
    · obtain ⟨g₂, h₂, rfl⟩ := Option.map_eq_some_iff.1 hg
      exact (h rho hr).1.nested (cap c) (cap c') g₁ g₂ (by cases c <;> cases c' <;> simp_all
        [cap, Capability.rank]) h₁ h₂ v i hi hv
    · exact (h rho hr).1.noRepeats (cap c) g₁ h₁ v i hi hv

/-- What convicts for a fixed set is today's accountability. -/
theorem convict_fixed {α : ℚ} (rho : Run F E) (g : O.Id) (hr : rho.StructuralValid) :
    (∀ u v i j, i ≤ rho.events.length → j ≤ rho.events.length →
      rho.point.HonestAt u (rho.cutTime i) → rho.point.HonestAt v (rho.cutTime j) →
      Compatible (rho.readIdx g u i) (rho.readIdx g v j) ∨ Convict α rho u i v j) ↔
    (Accountable α rho g ∨ rho.HashCollision) := by
  constructor
  · intro h
    by_cases hc : rho.HashCollision
    · exact Or.inr hc
    · exact Or.inl fun u v i j hi hj hu hv => (h u v i j hi.1 hj.1 hu hv).imp_right fun h =>
        (convict_iff.1 h).resolve_right hc
  · rintro (h | h) u v i j hi hj hu hv
    · exact (h u v i j ⟨hi, cutTime_nonneg hr i⟩ ⟨hj, cutTime_nonneg hr j⟩ hu hv).imp_right
        fun h => convict_iff.2 (Or.inl h)
    · exact Or.inr (Or.inr h)

end Keeps

/-- **The new definition says exactly what the certified one says.** -/
theorem same (list : ∀ pub, (F pub).Object → List Tx) (α : ℚ) : AllCorrect L K list α ↔
    AlwaysCorrect F list α ∧ SleepyCorrect L K ∧ HealthyCorrect L K := by
  have key : ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Env V),
      Correct F (fun s => slots L K (cap s)) (fun s => pace K (cap s)) (numbers K α) list E ↔
      ∀ rho : Run F E, rho.StructuralValid → AlwaysRun rho (list _) (Accountable α rho) ∧
        (SleepyRun L K rho (Consensus.Sleepy L K rho) (Consensus.Outage L K rho) ∨ rho.Forgery ∨
          rho.HashCollision) ∧
        (HealthyRun L K rho (Consensus.Healthy L K rho) ∨ rho.Forgery ∨ rho.HashCollision) :=
    fun V _ _ E => keeps_iff (fun _ _ => sleepy_iff) (fun _ _ _ => healthy_iff)
      (fun _ _ _ _ => outage_iff) convict_fixed
  exact ⟨fun h => ⟨fun V _ _ E rho hr => ((key V E).1 (h V E) rho hr).1,
      fun V _ _ E rho hr => ((key V E).1 (h V E) rho hr).2.1,
      fun V _ _ E rho hr => ((key V E).1 (h V E) rho hr).2.2⟩,
    fun ⟨hA, hS, hH⟩ V _ _ E => (key V E).2 fun rho hr =>
      ⟨hA V E rho hr, hS V E rho hr, hH V E rho hr⟩⟩

/-! ## The situations occur, as today -/

theorem forall_cap {P : Capability → Prop} : (∀ s : Service, P (cap s)) ↔ ∀ c, P c :=
  ⟨fun h c => cap_svc c ▸ h (svc c), fun h s => h (cap s)⟩

/-- **The situations occur exactly as the certified statement says.** -/
theorem occurs_same (V : Type) [Fintype V] [DecidableEq V] (α : ℚ) :
    Occurs F (fun s => slots L K (cap s)) (fun s => pace K (cap s)) (numbers K α) V ↔
      Consensus.Occurs L K (regimes L K) V := by
  constructor
  · intro h
    refine ⟨forall_cap.1 fun s i Δ hΔ => ?_, forall_cap.1 fun s i Δ hΔ => ?_,
      forall_cap.1 fun s hs ho k hk hθ => ?_, forall_cap.1 fun s i Δ g hΔ hg => ?_,
      forall_cap.1 fun s i Δ g hΔ hg => ?_, fun Δ k hΔ => ?_, fun Δ k hΔ => ?_⟩
    · obtain ⟨E, rho, hc, hst, hs, hl, hx⟩ := h.sleepy s i Δ hΔ
      exact ⟨E, rho, hc, hst, ⟨sleepy_iff.1 hs, hl⟩, hx⟩
    · obtain ⟨E, rho, hc, hs, hl, hx⟩ := h.sleepyGrowth s i Δ hΔ
      exact ⟨E, rho, hc, ⟨sleepy_iff.1 hs, hl⟩, hx⟩
    · obtain ⟨i, hi⟩ := h.fewAwake s (fun e => hs (e ▸ rfl)) ho k hk hθ
      refine ⟨i, fun Δ hΔ => ?_⟩
      obtain ⟨E, rho, hc, hst, hs, hl, hx⟩ := hi Δ hΔ
      exact ⟨E, rho, hc, hst, ⟨sleepy_iff.1 hs, hl⟩, hx⟩
    · obtain ⟨E, rho, hc, hst, he, hh, hl, hx⟩ := h.healthy s i Δ g hΔ hg
      exact ⟨E, rho, hc, hst, ⟨he, healthy_iff.1 hh, hl⟩, hx⟩
    · obtain ⟨E, rho, hc, he, hh, hl, hx⟩ := h.healthyGrowth s i Δ g hΔ hg
      exact ⟨E, rho, hc, ⟨he, healthy_iff.1 hh, hl⟩, hx⟩
    · obtain ⟨E, rho, T, b₀, b₁, hc, hst, ho, hx⟩ := h.outage Δ k hΔ
      exact ⟨E, rho, T, b₀, b₁, hc, hst, outage_iff.1 ho, hx⟩
    · obtain ⟨E, rho, T, b₀, b₁, u, κ, hc, ho, hx⟩ := h.outageGrowth Δ k hΔ
      exact ⟨E, rho, T, b₀, b₁, u, κ, hc, outage_iff.1 ho, hx⟩
  · intro h
    refine ⟨fun s i Δ hΔ => ?_, fun s i Δ hΔ => ?_, fun s hs ho k hk hθ => ?_,
      fun s i Δ g hΔ hg => ?_, fun s i Δ g hΔ hg => ?_, fun Δ k hΔ => ?_, fun Δ k hΔ => ?_⟩
    · obtain ⟨E, rho, hc, hst, ⟨hs, hl⟩, hx⟩ := h.sleepy (cap s) i Δ hΔ
      exact ⟨E, rho, hc, hst, sleepy_iff.2 hs, hl, hx⟩
    · obtain ⟨E, rho, hc, ⟨hs, hl⟩, hx⟩ := h.sleepyGrowth (cap s) i Δ hΔ
      exact ⟨E, rho, hc, sleepy_iff.2 hs, hl, hx⟩
    · obtain ⟨i, hi⟩ := h.fewAwake (cap s) (ne_final hs) ho k hk hθ
      refine ⟨i, fun Δ hΔ => ?_⟩
      obtain ⟨E, rho, hc, hst, ⟨hs, hl⟩, hx⟩ := hi Δ hΔ
      exact ⟨E, rho, hc, hst, sleepy_iff.2 hs, hl, hx⟩
    · obtain ⟨E, rho, hc, hst, ⟨he, hh, hl⟩, hx⟩ := h.healthy (cap s) i Δ g hΔ hg
      exact ⟨E, rho, hc, hst, he, healthy_iff.2 hh, hl, hx⟩
    · obtain ⟨E, rho, hc, ⟨he, hh, hl⟩, hx⟩ := h.healthyGrowth (cap s) i Δ g hΔ hg
      exact ⟨E, rho, hc, he, healthy_iff.2 hh, hl, hx⟩
    · obtain ⟨E, rho, T, b₀, b₁, hc, hst, ho, hx⟩ := h.outage Δ k hΔ
      exact ⟨E, rho, T, b₀, b₁, hc, hst, outage_iff.2 ho, hx⟩
    · obtain ⟨E, rho, T, b₀, b₁, u, κ, hc, ho, hx⟩ := h.outageGrowth Δ k hΔ
      exact ⟨E, rho, T, b₀, b₁, u, κ, hc, outage_iff.2 ho, hx⟩

section Generic

variable {Idx : Type} {V : Type} [Fintype V] [DecidableEq V] {D : Service → Draw F Idx}
  {p : Service → Pace Idx} {n : Numbers}

theorem CleanAt.clean {E : Env V} {rho : Run F E} {Δ : Int} {c : Nat} (h : CleanAt Δ rho) :
    (system F E c).Clean rho := ⟨h.2.1, fun hb => hb.elim h.2.2.1 h.2.2.2⟩

/-- A transaction at stake in today's words is an item owed. -/
theorem owed_of {E : Env V} {rho : Run F E} {c : Nat} {t₀ : Int} {D : Nat}
    (h : rho.point.TxLiveActive (c * E.ΔAC) t₀ (D * E.ΔAC)) :
    ((system F E c).shown rho).Owed t₀ ((system F E c).delays rho (D + 1)) := by
  obtain ⟨x, t, t', u, w, ht, hu, ha, hx, -, -, hd, hh, hw⟩ := h
  have e : (system F E c).delays rho (D + 1) = E.ΔAC + D * E.ΔAC := by
    simp only [System.delays, system, Nat.cast_add, Nat.cast_one, Int.add_mul, Int.one_mul]
    exact Int.add_comm _ _
  refine ⟨x, t, t', w, ⟨u, t, ht, le_rfl, hu, ha, hx⟩, ?_, hh, hw⟩
  rw [e, ← Int.add_assoc]
  exact hd

/-- **The sleepy situation of `Correct` occurs**, at every message delay above 1. -/
theorem Occurs.goesOn (h : Occurs F D p n V) (s : Service) (i : Idx) {Δ : Int} (hΔ : 1 < Δ) :
    ∃ E : Env V, E.ΔAC = Δ ∧ GoesOn.Occurs (system F E n.sleepy.catchUp) (Sleepy (D s) n.sleepy)
      (lucky (D s)) (p s) i := by
  obtain ⟨E, rho, hc, -, hs, hl, hx⟩ := h.sleepy s i Δ hΔ
  exact ⟨E, hc.1, rho, hc.clean, hs, hl, owed_of hx⟩

/-- **The healthy situation of `Correct` occurs.** -/
theorem Occurs.liveAgain (h : Occurs F D p n V) (s : Service) (i : Idx) {Δ g : Int} (hΔ : 1 < Δ)
    (hg : 0 ≤ g) : ∃ E : Env V, E.ΔAC = Δ ∧ LiveAgain.Occurs (system F E n.sleepy.catchUp)
      (Healthy (D s) n.healthy) (lucky (D s)) (p s) i g := by
  obtain ⟨E, rho, hc, -, -, hh, hl, hx, hy⟩ := h.healthy s i Δ g hΔ hg
  exact ⟨E, hc.1, rho, hc.clean, hh, hl, owed_of hx, hy⟩

/-- **An outage of `Correct` occurs.** -/
theorem Occurs.lasts (h : Occurs F D p n V) {Δ : Int} (hΔ : 1 < Δ) :
    ∃ E : Env V, E.ΔAC = Δ ∧ Lasts.Occurs (system F E n.sleepy.catchUp)
      (Outage (D .stable) n.sleepy n.outage) n.recovery := by
  obtain ⟨E, rho, T, b₀, b₁, hc, -, ho, -, -, -, hb, hu, -, w, t, ht, hh, hw⟩ := h.outage Δ 0 hΔ
  have hb : b₀ + E.ΔAC ≤ b₁ := hb
  have h0 : (0 : Int) < E.ΔAC := E.ΔAC_pos
  exact ⟨E, hc.1, rho, T, b₀, b₁, hc.clean, ho, by omega, hu, t, w, ht, hh, hw⟩

/-- **A run cut short is a run**, as today's `CutShort` says. Today's statement names the shorter
run (`Run.upTo`); the generic one says that there is one. So this is not an equivalence. -/
theorem cutShort_of (h : Consensus.CutShort) (E : Env V) (c : Nat) :
    (system F E c).CutShort := by
  intro rho hr b hb hl
  obtain ⟨h1, h2⟩ := h F V E rho hr b hb hl
  refine ⟨rho.upTo b, h1, fun t => Iff.rfl, fun s f hf v t ht => ?_⟩
  obtain ⟨g, -, rfl⟩ := Option.map_eq_some_iff.1 hf
  exact h2 g v t ht

/-- **In the execution model a run cut short is a run**, for every protocol. -/
theorem cutShort (E : Env V) (c : Nat) : (system F E c).CutShort :=
  cutShort_of Consensus.cutShort E c

end Generic

end Consensus.Layers.Model
end

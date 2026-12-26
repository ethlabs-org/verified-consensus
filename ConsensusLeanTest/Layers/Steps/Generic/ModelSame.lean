module
public import ConsensusLeanTest.Layers.Steps.Generic.Model
public import ConsensusLean.Spec.Correct

@[expose] public section

/-! # Nothing is lost for today's model

`slots` states today's leaders and committees as a condition on the draw. With it the new
definition says the same as the certified one (`Spec/Correct`), for every protocol: `same`. No level
reads this file. -/

namespace Consensus.Layers.Steps.Model

open Consensus.Model Blocks

variable {O : OutputSchema} {F : ProtocolFamily O}

/-- The members of the watched committee at `t`. -/
def watched (L : Leaders F) (d : Drawn F) (t : Time) : Finset d.V :=
  (L.committee (pubOf d.E) t).elim Finset.univ fun r => (d.sel r).map d.key.toEmbedding

/-- **Slots, leaders and committees, as a condition on the draw.** -/
def slots (L : Leaders F) (K : Advert) (c : Capability) : Draw F K.Idx where
  sleepy d := d.point.CommitteeSleepyOn (watched L d) K.params.θ 0 (K.params.catchUp * d.E.ΔAC)
    (K.params.committeeAhead * d.E.ΔAC) 0 d.point.horizon
  outage d := ∀ δ, 0 ≤ δ → δ ≤ K.params.η * d.E.ΔAC →
    d.point.CommitteeSleepyOn (fun t => watched L d (max 0 (t - δ))) K.params.θ
      (K.params.η * d.E.ΔAC) (max (K.params.catchUp * d.E.ΔAC) (K.params.η * d.E.ΔAC - 1))
      (K.params.committeeAhead * d.E.ΔAC) 0 d.point.horizon
  healthy g d := d.point.CommitteeHealthyOn (watched L d) K.params.βK (max g 0) d.point.horizon
  lucky i a b d := PatternRecurrence d.point d.key (fun s => d.sel (L.role (pubOf d.E) s))
    (L.grid (pubOf d.E)) (K.progress c i) (K.params.catchUp * d.E.ΔAC) a (b.getD d.point.horizon)

/-- The pace of one ledger. -/
def pace (K : Advert) (c : Capability) : Pace K.Idx :=
  ⟨K.params.latency c, K.params.heal c, K.params.catchUp⟩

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
    ((system F E n).shown rho).read (svc c) = some (rho.readIdx g) := by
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

theorem getD_read {n : Nat} {g : O.Id} : (((system F E n).shown rho).read .available).getD
    (rho.readIdx g) = rho.readIdx ((O.output .available).getD g) := by
  simp only [system, cap]
  cases O.output .available <;> rfl

end Proof

theorem ne_final {s : Service} (h : s ≠ .final) : cap s ≠ .final := by cases s <;> simp_all [cap]

theorem svc_ne {c : Capability} (h : c ≠ .final) : svc c ≠ .final := by cases c <;> simp_all [svc]

/-- **The new definition says exactly what the certified one says.** -/
theorem same (list : ∀ pub, (F pub).Object → List Tx) (α : ℚ) : AllCorrect L K list α ↔
    AlwaysCorrect F list α ∧ SleepyCorrect L K ∧ HealthyCorrect L K := by
  constructor
  · intro h
    refine ⟨fun V _ _ E rho hr => ?_, fun V _ _ E rho hr => or_iff_not_imp_right.2 fun hb => ?_,
      fun V _ _ E rho hr => or_iff_not_imp_right.2 fun hb => ?_⟩ <;> have h := h V E
    · refine ⟨fun c₁ c₂ g₁ g₂ hc h₁ h₂ v i hi hv => ?_, fun g hg v i j hi hij hj hu hv => ?_,
        fun c g hg v i hi hv => ?_, (h.noneInvented rho hr).imp_left fun h c g hg => ?_,
        fun g hg => ?_, h.nobodyFramed rho hr⟩
      · exact h.fit.nested rho hr (svc c₁) (svc c₂) _ _ (by cases c₁ <;> cases c₂ <;> simp_all
          [svc, Capability.rank]) (read_svc h₁) (read_svc h₂) v i hi hv
      · exact (h.neverBack rho hr _ (read_svc hg)).grows v i j hi.1 hi.2 hij hj.1 hj.2 hu hv
      · exact h.fit.distinct rho hr (svc c) _ (read_svc hg) v i hi hv
      · exact h (svc c) g (by rwa [cap_svc])
      · by_cases hc : rho.HashCollision
        · exact Or.inr hc
        · exact Or.inl fun u v i j hi hj hu hv => ((h.neverBack rho hr _ (read_svc
            hg)).accountable u v i j hi.1 hj.1 hu hv).imp_right fun h =>
              (convict_iff.1 h).resolve_right hc
    · refine ⟨fun c g hc hg hs => ?_, fun c g hc hg i hs hl => ?_, fun g hg T b₀ b₁ ho => ?_⟩
      · exact safe_iff.1 (((h.goesOn _ (svc_ne hc) rho hr _ (read_svc hg)).resolve_left hb).safe
          (sleepy_iff.2 hs))
      · have := ((h.goesOn _ (svc_ne hc) rho hr _ (read_svc hg)).resolve_left hb).live i
          (sleepy_iff.2 hs)
        rw [cap_svc] at this
        exact live_iff.1 (this hl)
      · have := (h.lasts rho hr _ (read_svc (c := .stable) hg)).resolve_left hb T b₀ b₁
          (outage_iff.2 ho)
        erw [getD_read] at this
        exact kept_iff.1 this
    · refine ⟨fun c g hg i gst hh hl => ?_, fun c g hc hg i gst hh hl => ?_⟩
      · have := (h.liveAgain _ rho hr _ (read_svc hg)).resolve_left hb i gst (healthy_iff.2 hh)
        rw [cap_svc] at this
        exact live_iff.1 (this hl)
      · have := (h.safeAgain _ (svc_ne hc) rho hr _ (read_svc hg)).resolve_left hb i gst
          (healthy_iff.2 hh)
        rw [cap_svc] at this
        exact safe_iff.1 (this hl)
  · intro ⟨hA, hS, hH⟩ V _ _ E
    refine ⟨fun s hs rho hr f hf => ?_, fun s hs rho hr f hf => ?_, fun s rho hr f hf => ?_,
      fun rho hr f hf => ?_, fun rho hr f hf => ?_, ⟨fun rho hr c c' f g hc hf hg v i hi hv => ?_,
      fun rho hr c f hf v i hi hv => ?_⟩, fun rho hr => (hA V E rho hr).noneInvented.imp_left
        fun h s g hg => h (cap s) g hg, fun rho hr => (hA V E rho hr).nonFraming⟩ <;>
      obtain ⟨g₁, h₁, rfl⟩ := Option.map_eq_some_iff.1 hf
    · refine or_iff_not_imp_left.2 fun hb => ?_
      have h := (hS V E rho hr).resolve_right hb
      exact ⟨fun h' => safe_iff.2 (h.sleepySafe _ _ (ne_final hs) h₁ (sleepy_iff.1 h')),
        fun i h' hl => live_iff.2 (h.sleepyLive _ _ (ne_final hs) h₁ i (sleepy_iff.1 h') hl)⟩
    · exact or_iff_not_imp_left.2 fun hb i gst hh hl => safe_iff.2
        (((hH V E rho hr).resolve_right hb).healedSafe _ _ (ne_final hs) h₁ i gst
          (healthy_iff.1 hh) hl)
    · exact or_iff_not_imp_left.2 fun hb i gst hh hl => live_iff.2
        (((hH V E rho hr).resolve_right hb).healthyLive _ _ h₁ i gst (healthy_iff.1 hh) hl)
    · refine or_iff_not_imp_left.2 fun hb T b₀ b₁ ho => ?_
      erw [getD_read]
      exact kept_iff.2 (((hS V E rho hr).resolve_right hb).persists _ h₁ T b₀ b₁
        (outage_iff.1 ho))
    · refine ⟨fun v i j h1 h2 hij h3 h4 => (hA V E rho hr).finalMonotone _ h₁ v i j ⟨h1, h2⟩ hij
        ⟨h3, h4⟩, fun u v i j hi hj hu hv => ?_⟩
      rcases (hA V E rho hr).finalAccountable _ h₁ with h | h
      · exact (h u v i j ⟨hi, cutTime_nonneg hr i⟩ ⟨hj, cutTime_nonneg hr j⟩ hu hv).imp_right
          fun h => convict_iff.2 (Or.inl h)
      · exact Or.inr (Or.inr h)
    · obtain ⟨g₂, h₂, rfl⟩ := Option.map_eq_some_iff.1 hg
      exact (hA V E rho hr).nested (cap c) (cap c') g₁ g₂ (by cases c <;> cases c' <;> simp_all
        [cap, Capability.rank]) h₁ h₂ v i hi hv
    · exact (hA V E rho hr).noRepeats (cap c) g₁ h₁ v i hi hv

end Consensus.Layers.Steps.Model
end

module
public import ConsensusLeanTest.Layers.Execution.ModelChanging
public import ConsensusLeanTest.Layers.Execution.ModelSame
import ConsensusLean.Lemmas.Model.Alone
import ConsensusLean.Lemmas.Model.Truncate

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
theorem requests_live_iff {n D : Nat} {t₀ e : Int} {well : Int → Prop} :
    ((requests (W (pubOf E)) n).shown rho).Live
      (fun v i => (W (pubOf E)).requests (Dynamic.stateAt rho v i)) t₀ e
      ((requests (W (pubOf E)) n).delays rho (D + 1)) well ↔
    ∀ x t t', rho.point.SubmittedToSome x t →
      (Valset.Request.decode (Fintype.card V) x).isSome →
      max t t₀ + E.ΔAC + delays rho D ≤ t' → t' ≤ e → well t' →
      ∀ v, rho.point.Ready (n * E.ΔAC) v t' →
        x ∈ (W (pubOf E)).requests (Dynamic.stateAt rho v ((reads rho).endCut t')) := by
  have e : ∀ t : Int, max t t₀ + (requests (W (pubOf E)) n).delays rho (D + 1) =
      max t t₀ + E.ΔAC + delays rho D := fun t => by
    simp only [System.delays, delays, requests, system, Nat.cast_add, Nat.cast_one,
      Int.add_mul, Int.one_mul]
    omega
  exact ⟨fun h x t t' hx hd ht hl hw v hv => h x t t' ⟨hx, hd⟩ ((e t).trans_le ht) hl hw v hv,
    fun h x t t' hx ht hl hw v hv =>
      h x t t' hx.1 hx.2 ((e t).symm.trans_le ht) hl hw v hv⟩

/-! ### A run cut short -/

/-- In the shorter run every node is in the same state, at the same times. -/
theorem state_upTo (hr : rho.StructuralValid) {b : Int} {i : Nat}
    (hi : i ≤ (rho.upTo b).events.length) : i ≤ rho.events.length ∧
      (rho.upTo b).cutTime i = rho.cutTime i ∧
        ∀ v, Dynamic.stateAt (rho.upTo b) v i = Dynamic.stateAt rho v i :=
  let ⟨h1, h2, h3⟩ := before_upTo hr hi
  ⟨h1, h2, fun v => by unfold Dynamic.stateAt; rw [h3]⟩

theorem firstTaken_upTo (hv : rho.ExecutionValid) {b : Int} {v : V} {i : Nat} {s}
    (h : Dynamic.FirstTaken (W (pubOf E)) (rho.upTo b) v i s) :
    Dynamic.FirstTaken (W (pubOf E)) rho v i s ∧
      (rho.upTo b).cutTime (i + 1) = rho.cutTime (i + 1) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  obtain ⟨g1, g2, g3⟩ := state_upTo hv.1 h1
  rw [g2] at h2
  rw [g3] at h3
  refine ⟨⟨⟨g1, h2⟩, h3, fun u k hk hu => ?_⟩, g2⟩
  have hk' : k ≤ (rho.upTo b).events.length := (hk.trans (Nat.le_succ i)).trans h1
  obtain ⟨-, k2, k3⟩ := state_upTo hv.1 hk'
  rw [← k3]
  exact h4 u k hk ⟨hk', k2 ▸ hu.2⟩

theorem sleepyChanging_upTo (hθ : 0 ≤ K.params.θ) (rho : Run F E) (b : Int)
    (hv : rho.ExecutionValid) (_ : 0 ≤ b) (hh : b ≤ rho.horizon)
    (h : (Dynamic.regimes L K W).sleepy rho) : (Dynamic.regimes L K W).sleepy (rho.upTo b) :=
  ⟨sleepy_upTo hθ hv hh h.1, fun v i s hs => by
    obtain ⟨h1, h2⟩ := firstTaken_upTo hv hs
    rw [h2]
    exact h.2 v i s h1⟩

theorem healthyChanging_upTo (rho : Run F E) (b : Int) (g : Int)
    (hv : rho.ExecutionValid) (_ : 0 ≤ b) (hh : b ≤ rho.horizon)
    (h : (Dynamic.regimes L K W).healthy rho g) :
    (Dynamic.regimes L K W).healthy (rho.upTo b) g := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
  refine ⟨⟨psync_upTo hv hh h1, fun v t a c => h2 v t a (c.trans hh), slow_upTo hv hh
    (mul_pos (by exact_mod_cast K.params.slowDelay.pos) E.ΔAC_pos) h3,
    committeeHealthy_upTo hh h4⟩, fun v i s hs => ?_⟩
  obtain ⟨h6, h7⟩ := firstTaken_upTo hv hs
  rw [h7]
  exact h5 v i s h6

theorem noQuorum_upTo {b : Int} (hv : rho.ExecutionValid)
    (h : Dynamic.NoFaultyQuorum (W (pubOf E)) rho) :
    Dynamic.NoFaultyQuorum (W (pubOf E)) (rho.upTo b) := fun v i s hs => by
  obtain ⟨h1, h2⟩ := firstTaken_upTo hv hs
  rw [h2]
  exact h v i s h1

/-- The last moment up to a time is the same in the shorter run. -/
theorem last_upTo (hr : rho.StructuralValid) {b t : Int} (h0 : 0 ≤ t) (ht : t ≤ b) :
    (reads (rho.upTo b)).endCut t = (reads rho).endCut t ∧
      (reads rho).endCut t ≤ (rho.upTo b).events.length := by
  have a1 : (reads rho).endCut t ≤ rho.events.length := Nat.findGreatest_le _
  have a2 : rho.cutTime ((reads rho).endCut t) ≤ t :=
    Nat.findGreatest_spec (P := fun i => rho.cutTime i ≤ t) (Nat.zero_le _) h0
  have b1 : (reads (rho.upTo b)).endCut t ≤ (rho.upTo b).events.length := Nat.findGreatest_le _
  have b2 : (rho.upTo b).cutTime ((reads (rho.upTo b)).endCut t) ≤ t :=
    Nat.findGreatest_spec (P := fun i => (rho.upTo b).cutTime i ≤ t) (Nat.zero_le _) h0
  have a3 := le_upTo hr a1 (a2.trans ht)
  obtain ⟨c1, c2, -⟩ := before_upTo hr b1
  obtain ⟨-, d2, -⟩ := before_upTo hr a3
  exact ⟨le_antisymm (Nat.le_findGreatest c1 (c2.symm.trans_le b2))
    (Nat.le_findGreatest a3 (d2.trans_le a2)), a3⟩

/-- The two guarantees about requests, on all runs, are today's `RequestsRun`. As in `keeps_iff`, a
run is cut short when a request is due. -/
theorem requestsRun_iff {lag : K.Idx → Nat} :
    ((∀ rho : Run F E, rho.StructuralValid →
      LiveAgain (S := requests (W (pubOf E)) K.params.catchUp)
        (fun rho g => Upto (fun rho => HealthyChanging (W (pubOf E)) rho (slots L K .final)
          (numbers K α).healthy g) rho)
        (lucky (slots L K .final)) (pace K .final) rho
        (fun v i => (W (pubOf E)).requests (Dynamic.stateAt rho v i))) ∧
      ∀ rho : Run F E, rho.StructuralValid →
        RequestsApply (W (pubOf E)) (slots L K .final) (pace K .final) (numbers K α).healthy
          K.params.catchUp lag rho) ↔
    ∀ rho : Run F E, rho.StructuralValid →
      Dynamic.RequestsRun L K W lag rho ∨ rho.Forgery ∨ rho.HashCollision := by
  constructor
  · rintro ⟨h1, h2⟩ rho hr
    refine or_iff_not_imp_right.2 fun hb => ?_
    have hv : rho.ExecutionValid := ⟨hr, (not_or.1 hb).1⟩
    have hb' := upTo_clean hr (not_or.1 hb) hr.horizon_nonneg le_rfl
    have whole {gst : Int} (hh : (Dynamic.regimes L K W).healthy rho gst) :
        Upto (fun rho => HealthyChanging (W (pubOf E)) rho (slots L K .final)
          (numbers K α).healthy gst) rho rho.horizon :=
      ⟨hr.horizon_nonneg, le_rfl,
        healthyChanging_iff.2 (healthyChanging_upTo rho _ gst hv hr.horizon_nonneg le_rfl hh)⟩
    exact ⟨fun i gst hh hl x t t' hx hd ht hle => requests_live_iff.1
        (h1 rho hr i gst _ ⟨whole hh, hb'⟩) x t t' hx hd ht hle
          ((slots L K .final).part hl le_rfl hle),
      fun i gst hh hl u k v j hu hj hv hd =>
        h2 rho hr i gst _ ⟨whole hh, hb'⟩ u k v j hu hj (cutTime_le hr j)
          ((slots L K .final).part hl le_rfl (cutTime_le hr j)) hv hd⟩
  · intro h
    -- the run cut at a time until which the longer one was healthy
    have cut {rho : Run F E} (hr : rho.StructuralValid) {g t b : Int} (h0 : 0 ≤ b) (hbt : b ≤ t)
        (hh : (requests (W (pubOf E)) K.params.catchUp).Until
          (Upto fun rho => HealthyChanging (W (pubOf E)) rho (slots L K .final)
            (numbers K α).healthy g) rho t) :
        b ≤ rho.horizon ∧ Dynamic.RequestsRun L K W lag (rho.upTo b) ∧
          (Dynamic.regimes L K W).healthy (rho.upTo b) g := by
      obtain ⟨⟨h1, h2, h3⟩, hb⟩ := hh
      have hr' := upTo_structural hr h1 h2
      have hv' : (rho.upTo t).ExecutionValid := ⟨hr', (not_or.1 hb).1⟩
      have hb' := upTo_clean hr' (not_or.1 hb) h0 hbt
      rw [upTo_upTo hbt] at hb'
      exact ⟨hbt.trans h2, (h _ (upTo_structural hr h0 (hbt.trans h2))).resolve_right hb',
        upTo_upTo (rho := rho) hbt ▸ healthyChanging_upTo _ b g hv' h0 hbt
          (healthyChanging_iff.1 h3)⟩
    refine ⟨fun rho hr i g e hh => requests_live_iff.2 fun x t t' hx hd ht hle hl v hv => ?_,
      fun rho hr i g e hh u k v j hu hj hje hl hv hd => ?_⟩
    · have h0 := deadline_nonneg hx ht
      obtain ⟨hle, h1, h2⟩ := cut hr h0 hle hh
      have h3 := h1.finalized i g h2 (ledOn_upTo hle hl) x t t' hx hd ht le_rfl v hv
      obtain ⟨he, hi⟩ := last_upTo hr h0 le_rfl
      rw [he, (state_upTo hr hi).2.2 v] at h3
      exact h3
    · obtain ⟨hle, h1, h2⟩ := cut hr (cutTime_nonneg hr j) hje hh
      have hj' := le_upTo hr hj le_rfl
      have hlag : (0 : Int) ≤ lag i * E.ΔAC + K.params.catchUp * E.ΔAC :=
        add_nonneg (mul_nonneg (Nat.cast_nonneg _) E.ΔAC_pos.le)
          (mul_nonneg (Nat.cast_nonneg _) E.ΔAC_pos.le)
      have hk' := le_upTo hr hu.1 ((le_max_left _ _).trans ((le_add_of_nonneg_right hlag).trans
        ((add_assoc _ _ _).symm.trans_le hd)))
      obtain ⟨-, j2, j3⟩ := state_upTo hr hj'
      obtain ⟨-, k2, k3⟩ := state_upTo hr hk'
      rw [← j3, ← k3]
      exact h1.effective i g h2 (ledOn_upTo hle hl) u k v j ⟨hk', k2 ▸ hu.2⟩ hj'
        (by rw [j2]; exact hv) (by rw [j2, k2]; exact hd)

end Proof

/-- **For a changing set the new definition says exactly what the certified one says.** -/
theorem sameChanging (hθ : 0 ≤ K.params.θ) (lag : K.Idx → Nat)
    (list : ∀ pub, (F pub).Object → List Tx) (α : ℚ) :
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
    fun V _ _ E => keeps_iff (sleepyChanging_upTo hθ) healthyChanging_upTo
      (fun _ _ _ _ hv h => ⟨outage_order h.1, outage_end hv h.1, noQuorum_upTo hv h.2⟩)
      (fun _ _ => and_congr sleepy_iff Iff.rfl)
      (fun _ _ _ => healthyChanging_iff) (fun _ _ _ _ => and_congr outage_iff Iff.rfl)
      (fun rho g _ => convict_changing rho g)
  constructor
  · intro h
    refine ⟨fun V _ _ E rho hr => ⟨((key V E).1 (h V E).keeps rho hr).1, (h V E).read rho hr⟩,
      fun V _ _ E rho hr => ((key V E).1 (h V E).keeps rho hr).2.1, fun V _ _ E rho hr => ?_⟩
    refine or_iff_not_imp_right.2 fun hb => ?_
    exact ⟨(((key V E).1 (h V E).keeps rho hr).2.2).resolve_right hb,
      (requestsRun_iff.1 ⟨(h V E).final _ rfl, (h V E).apply⟩ rho hr).resolve_right hb⟩
  · rintro ⟨hA, hS, hH⟩ V _ _ E
    obtain ⟨h1, h2⟩ := requestsRun_iff.2 fun rho hr => (hH V E rho hr).imp_left And.right
    exact ⟨(key V E).2 fun rho hr => ⟨(hA V E rho hr).1, hS V E rho hr,
        (hH V E rho hr).imp_left And.left⟩, fun rho hr => (hA V E rho hr).2,
      fun f hf => by obtain rfl := Option.some.inj hf; exact h1, h2⟩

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

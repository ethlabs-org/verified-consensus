module
public import ConsensusLeanTest.Layers.Chain.Problem
import Mathlib.Tactic.Linarith
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The claims of the chain solve the generic problem -/

namespace Consensus.Layers.Chain

variable {V B Runs Item : Type} [PartialOrder B] {Rules : Runs → Prop} {o : Runs → Outcome V B}
  {made : Runs → Nat → Set (V × Proposal V B)} {I : Intake V B Runs Item} {k life : Nat}

/-- What a node confirms is closed downwards. This follows from the definitions at each level. -/
@[expose] def Closed (o : Outcome V B) : Prop :=
  ∀ v s C D, o.confirms v s C → D ≤ C → o.confirms v s D

omit [PartialOrder B] in
theorem slot_of {t : Int} {s : Nat} (h : t = 4 * s + 6) : ((t - 6) / 4).toNat = s := by omega

theorem nested {S S' : Set B} (h : ∀ C ∈ S, ∀ D ≤ C, D ∈ S) (h' : ∀ C ∈ S', ∀ D ≤ C, D ∈ S')
    (hc : ∀ C ∈ S, ∀ D ∈ S', OneChain C D) : S ⊆ S' ∨ S' ⊆ S := by
  by_contra hn
  obtain ⟨h1, h2⟩ := not_or.1 hn
  obtain ⟨C, hC, hC'⟩ := Set.not_subset.1 h1
  obtain ⟨D, hD, hD'⟩ := Set.not_subset.1 h2
  exact (hc C hC D hD).elim (fun e => hC' (h' D hD C e)) fun e => hD' (h _ hC D e)

/-- Safety in the words of the generic problem, from time `t₀` on. -/
theorem safe {r : Runs × Nat} {g : Nat} {t₀ : Int} (hc : Closed (o r.1)) (hs : (o r.1).Safe life g)
    (h₀ : ∀ s : Nat, 4 * s + 6 ≤ r.2 → t₀ ≤ 4 * s + 6 → (o r.1).Settled life g s) :
    ((system Rules o made I).shown r).Safe (fun v s => {C | (o r.1).confirms v s C}) t₀ := by
  refine ⟨fun u v i j hi' hi hj' hj _ _ => ?_, fun v i j hi' hi hij hj' hj _ hv => ?_,
    fun v i hi' hi _ C hC D hD => (hs i v C (h₀ i hi' hi) hC).2.2 i v D (h₀ i hi' hi) hD⟩
  · exact nested (fun _ hC _ hD => hc _ _ _ _ hC hD)
      (fun _ hC _ hD => hc _ _ _ _ hC hD)
      fun C hC D hD => (hs i u C (h₀ i hi' hi) hC).2.2 j v D (h₀ j hj' hj) hD
  · intro C hC
    rcases hij.lt_or_eq with h | rfl
    · exact (hs i v C (h₀ i hi' hi) hC).2.1 j h (h₀ j hj' hj) v
        ((slot_of (s := j) rfl) ▸ hv.2 : v ∈ (o r.1).awake j)
    · exact hC

/-- Liveness in the words of the generic problem: an item is in within `i + 1` slots, if the draw is
lucky from time `a` until it is due. -/
theorem live {r : Runs × Nat} {g i : Nat} {t₀ a : Int} (hI : Includes made I r.1)
    (hm : ∀ s p Q, (o r.1).onlyLeader s p Q → (p, Q) ∈ made r.1 (s + 1)) (hc : Closed (o r.1))
    {progress : Nat → Prop} (hl : (o r.1).Live life g progress)
    (hp : ∀ s, progress s)
    (h₀ : ∀ s : Nat, 4 * s + 6 ≤ r.2 → t₀ ≤ 4 * s + 6 →
      (o r.1).Settled life g s ∧ Reaches o I r.1 s) (h0 : 0 ≤ t₀) (ha : a ≤ t₀) :
    ((system Rules o made I).shown r).Live (fun v s => {C | (o r.1).confirms v s C}) t₀
      ((system Rules o made I).delays r (4 * i + 12 + 1))
      fun t' => Lucky ((system Rules o made I).draw r) i a t' := by
  intro x t t' hx ht hend luck v hv
  have hd : (system Rules o made I).delays r (4 * i + 12 + 1) = 4 * i + 13 := by
    simp [System.delays, system]
    omega
  change t' ≤ (r.2 : Int) at hend
  rw [hd] at ht
  obtain ⟨j, hj, p, Q, hQ⟩ := luck ((max t t₀) / 4).toNat (by omega) (by omega)
  set s := ((max t t₀) / 4).toNat + j with hsdef
  have hset := h₀ s (by omega) (by omega)
  have good : ∀ i : Nat, s ≤ i → 4 * i + 6 ≤ r.2 → (o r.1).good i := fun i hi he =>
    (h₀ i he (by omega)).1.1 i (hset.1.2.1.trans hi) le_rfl
  obtain ⟨s₀, u, hs₀, hxu⟩ := hx
  obtain ⟨C, hC, hin⟩ := hI.all s p Q (hm s p Q hQ) x
    (hset.2 s₀ (by omega) u x hxu p (Or.inr ⟨Q, hQ⟩))
  have hv' : v ∈ (o r.1).awake ((t' - 6) / 4).toNat := hv.2
  refine ⟨C, hc v _ Q.block C ?_ hC, hin⟩
  change (o r.1).confirms v ((t' - 6) / 4).toNat Q.block
  exact hl s p Q hset.1 hQ (hp _) _ (by omega) (fun i hi _ => good i (by omega) (by omega)) v hv'

/-- **The guarantees of a level solve the generic problem**, with the conditions that the level
names for progress and for outages. -/
theorem solves {recovers outages : Prop} {progress : Nat → Prop} (hc : ∀ r, Rules r → Closed (o r))
    (hm : ∀ r s p Q, (o r).onlyLeader s p Q → (p, Q) ∈ made r (s + 1))
    (h : ∀ r, Rules r → (o r).Guarantees k life recovers progress outages) (hp : ∀ s, progress s)
    (ho : outages) : Solves Rules o made I k life recovers := by
  have healed : ∀ (r : (system Rules o made I).Run) (i : Nat) (g : Int),
      (pace life).healed (system Rules o made I) r i g = max g 0 + (8 * life + 8) := fun r i g => by
    simp [Pace.healed, System.delays, system, pace]
  have started : ∀ (r : (system Rules o made I).Run) (g : Int),
      (pace life).started (system Rules o made I) r g = max g 0 + 5 + 1 := fun r g => by
    simp [Pace.started, System.delays, system, pace]
  have settled : ∀ r g, Healthy o I r g → ∀ s : Nat, 4 * s + 6 ≤ r.2 →
      max g 0 + (8 * life + 8 : Int) ≤ 4 * s + 6 →
      (o r.1).Settled life ((max g 0 + 3) / 4).toNat s ∧ Reaches o I r.1 s := fun r g h s he hs =>
    ⟨⟨fun i hi hi' => (h i (by omega) (by omega)).1, by omega, Or.inr (by omega)⟩,
      (h s he (by omega)).2⟩
  refine ⟨⟨rfl, rfl⟩, fun r hr b h0 _ => ⟨(r.1, b.toNat), hr, fun t => ?_, fun s f hf v t _ => ?_⟩,
    fun r _ => ⟨fun _ _ _ h => h, fun _ t _ ht h => ?_⟩, fun s f hf r hr => ?_,
    fun f hf r hr => Or.inr ?_, fun f hf r hr => Or.inr ?_, fun hrec f hf r hr => Or.inr ?_,
    fun hrec f hf r hr => Or.inr ?_⟩
  · change t ≤ (b.toNat : Int) ↔ t ≤ b
    rw [Int.toNat_of_nonneg h0]
  · cases s <;> cases hf <;> rfl
  · have h6 : (6 : Int) ≤ t := h.1
    have ht : t ≤ (r.2 : Int) := ht
    refine ⟨show 4 * ((t - 6) / 4).toNat + 6 ≤ r.2 by omega,
      show (4 * ((t - 6) / 4).toNat + 6 : Int) ≤ t by omega,
      fun i _ (hi : (4 * i + 6 : Int) ≤ t) => ?_⟩
    exact show i ≤ ((t - 6) / 4).toNat by omega
  · obtain rfl : (fun r v s => {C | (o r.1).confirms v s C}) = f := by cases s <;> cases hf <;> rfl
    rintro v i - - x ⟨C, hC, hx⟩
    by_cases h : ∃ s' < i, ∃ p Q, (p, Q) ∈ made r.1 (s' + 1) ∧ Q.block = C
    · obtain ⟨s', hs, p, Q, hQ, rfl⟩ := h
      obtain ⟨s₀, h₀, u, hu⟩ := hr.2.given s' p Q hQ x (hr.2.only s' p Q hQ hx)
      exact Or.inl ⟨s₀, u, show (4 * (s₀ + 1) : Int) ≤ 4 * i + 6 by omega, hu⟩
    · push Not at h
      exact Or.inr ⟨C, hC, hx, h⟩
  all_goals
    obtain rfl := Option.some.inj hf
    obtain ⟨hr, hI⟩ := hr
    have G := h r.1 hr
  · have h₀ : Sleepy o I r → ∀ s : Nat, 4 * s + 6 ≤ r.2 → (0 : Int) ≤ 4 * s + 6 →
        (o r.1).Settled life 0 s ∧ Reaches o I r.1 s := fun h s he _ =>
      ⟨⟨fun i _ hi => (h i (by omega)).1, by omega, Or.inl rfl⟩, (h s he).2⟩
    exact ⟨fun h => safe (hc r.1 hr) (G.safe 0 (Or.inl rfl)) fun s he hs => (h₀ h s he hs).1,
      fun i h => live hI (hm r.1) (hc r.1 hr) (G.live 0 (Or.inl rfl)) hp (h₀ h) le_rfl le_rfl⟩
  · intro T b₀ b₁ ⟨m, e, O, hg, hT, _, he⟩ v hv t ht hend u hu C hC
    have hb : (system Rules o made I).delays r 5 = 5 := by simp [System.delays, system]
    rw [he, hb] at ht
    change t ≤ (r.2 : Int) at hend
    have h6 : (6 : Int) ≤ T := hv.1
    have l : ∀ t, ((system Rules o made I).shown r).last t = ((t - 6) / 4).toNat := fun _ => rfl
    exact (G.survives ho m e v _ C O (by rw [l]; omega) hC).2.1 _ (by rw [l]; omega)
      (fun i hi hi' => hg i hi (by rw [l] at hi'; omega)) u hu.2
  · intro i g h _
    rw [healed]
    exact safe (hc r.1 hr) (G.safe _ (Or.inr hrec)) fun s he hs => (settled r g h s he hs).1
  · intro i g h
    rw [healed]
    refine live hI (hm r.1) (hc r.1 hr) (G.live _ (Or.inr hrec)) hp (settled r g h) (by omega) ?_
    change (pace life).started (system Rules o made I) r g ≤ _
    rw [started]
    omega

theorem covers (k life : Nat) : Covers k life := by
  intro Δ T b₀ b₁ hΔ h₀ h₁ hT h
  have h4 : 0 < 4 * Δ := by omega
  have a1 := Int.mul_ediv_self_le (x := b₀ - 2 * Δ) h4.ne'
  have a2 := Int.lt_ediv_add_one_mul_self (b₀ - 2 * Δ) h4
  have c1 := Int.mul_ediv_self_le (x := b₁ - Δ - 1) h4.ne'
  have c2 := Int.lt_ediv_add_one_mul_self (b₁ - Δ - 1) h4
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Int.ediv_nonneg (by omega) h4.le :
    0 ≤ (b₀ - 2 * Δ) / (4 * Δ))
  obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le (Int.ediv_nonneg (by omega) h4.le :
    0 ≤ (b₁ - Δ - 1) / (4 * Δ))
  rw [hm] at a1 a2
  rw [he] at c1 c2
  have h5 : (m : Int) < e + 1 := lt_of_mul_lt_mul_right (a := 4 * Δ) (by linarith) h4.le
  have h6 : (e : Int) < m + life := lt_of_mul_lt_mul_right (a := 4 * Δ) (by linarith) h4.le
  refine ⟨m, e + 1, by linarith, ?_, by omega, by omega, by linarith, ?_⟩ <;> push_cast <;> linarith

end Consensus.Layers.Chain
end

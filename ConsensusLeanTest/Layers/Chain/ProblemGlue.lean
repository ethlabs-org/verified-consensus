module
public import ConsensusLeanTest.Layers.Chain.Problem
import Mathlib.Tactic.Linarith
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The claims of the chain solve the generic problem -/

namespace Consensus.Layers.Chain

variable {V B Runs Item : Type} [PartialOrder B] {Rules : Runs → Prop} {o : Runs → Outcome V B}
  {I : Intake V B Runs Item} {k life : Nat}

/-- Three facts that follow from the definitions at each level: what a node confirms is closed
downwards, before a good slot somebody is awake, and a sole proposer was awake in the slot before
its own. -/
structure Plain (o : Outcome V B) : Prop where
  closed : ∀ v s C D, o.confirms v s C → D ≤ C → o.confirms v s D
  someone : ∀ s, o.good (s + 1) → (o.awake s).Nonempty
  leader : ∀ s p Q, o.onlyLeader s p Q → p ∈ o.awake s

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
theorem safe {r : Runs} {g : Nat} {t₀ : Int} (hc : Plain (o r)) (hs : (o r).Safe life g)
    (h₀ : ∀ s : Nat, t₀ ≤ 4 * s + 6 → (o r).Settled life g s) :
    ((system Rules o I).shown r).Safe (fun v s => {C | (o r).confirms v s C}) t₀ := by
  refine ⟨fun u v i j _ hi _ hj _ _ => ?_, fun v i j _ hi hij _ _ _ hv => ?_⟩
  · exact nested (fun _ hC _ hD => hc.closed _ _ _ _ hC hD)
      (fun _ hC _ hD => hc.closed _ _ _ _ hC hD)
      fun C hC D hD => (hs i u C (h₀ i hi) hC).2.2 j v D (h₀ j hj) hD
  · intro C hC
    rcases hij.lt_or_eq with h | rfl
    · have hj : t₀ ≤ 4 * j + 6 := le_trans (show t₀ ≤ 4 * i + 6 from hi) (by omega)
      exact (hs i v C (h₀ i hi) hC).2.1 j h (h₀ j hj) v
        ((slot_of (s := j) rfl) ▸ hv.2 : v ∈ (o r).awake j)
    · exact hC

/-- Liveness in the words of the generic problem: an item is in within `i + 1` slots. -/
theorem live {r : Runs} {g i : Nat} {t₀ : Int} (hc : Plain (o r)) (hI : Includes o I r)
    (hs : (o r).Safe life g) {progress : Nat → Prop} (hl : (o r).Live life g progress)
    (ha : ∀ s, progress s)
    (h₀ : ∀ s : Nat, t₀ ≤ 4 * s + 6 → (o r).Settled life g s)
    (hR : ∀ s : Nat, t₀ ≤ 4 * s + 6 → Reaches o I r s) (hp : 0 ≤ t₀)
    (luck : ∀ s, ∃ j ≤ i, ∃ p Q, (o r).onlyLeader (s + j) p Q) :
    ((system Rules o I).shown r).Live (fun v s => {C | (o r).confirms v s C}) t₀
      ((system Rules o I).delays r (4 * i + 12 + 1)) := by
  intro x t t' hx ht _ v hv
  have hd : (system Rules o I).delays r (4 * i + 12 + 1) = 4 * i + 13 := by
    simp [System.delays, system]
    omega
  rw [hd] at ht
  obtain ⟨j, hj, p, Q, hQ⟩ := luck ((max t t₀) / 4).toNat
  set s := ((max t t₀) / 4).toNat + j with hsdef
  have hset : (o r).Settled life g s := h₀ s (by omega)
  have good : ∀ i : Nat, s ≤ i → (o r).good i := fun i hi =>
    (h₀ i (by omega)).1 i (hset.2.1.trans hi) le_rfl
  obtain ⟨s₀, u, hs₀, hxu⟩ := hx
  have hin : I.holds Q.block x := hI s p Q hQ x
    (hR s (by omega) s₀ (by omega) u x hxu p (hc.leader s p Q hQ))
  have hv' : v ∈ (o r).awake ((t' - 6) / 4).toNat := hv.2
  refine ⟨Q.block, ?_, hin⟩
  change (o r).confirms v ((t' - 6) / 4).toNat Q.block
  have hle : s + 1 ≤ ((t' - 6) / 4).toNat := by omega
  rcases hle.lt_or_eq with h | h
  · obtain ⟨w, hw⟩ := hc.someone (s + 1) (good _ (by omega))
    have hw := hl s p Q hset (good _ (by omega)) hQ (ha _) w hw
    exact (hs (s + 1) w _ (h₀ (s + 1) (by omega)) hw).2.1 _ h (h₀ _ (by omega)) v hv'
  · exact h ▸ hl s p Q hset (good _ (by omega)) hQ (ha _) v (h ▸ hv')

/-- **The guarantees of a level solve the generic problem**, with the conditions that the level
names for progress and for outages. -/
theorem solves {recovers outages : Prop} {progress : Nat → Prop} (hc : ∀ r, Rules r → Plain (o r))
    (h : ∀ r, Rules r → (o r).Guarantees k life recovers progress outages) (hp : ∀ s, progress s)
    (ho : outages) : Solves Rules o I k life recovers := by
  have healed : ∀ (r : Runs) (i : Nat) (g : Int), (pace life).healed (system Rules o I) r i g =
      max g 0 + (8 * life + 8) := fun r i g => by
    simp [Pace.healed, System.delays, system, pace]
  have settled : ∀ r g, Healthy o I r g → ∀ s : Nat, max g 0 + (8 * life + 8 : Int) ≤ 4 * s + 6 →
      (o r).Settled life ((max g 0 + 3) / 4).toNat s := fun r g h s hs =>
    ⟨fun i hi _ => (h i (by omega)).1, by omega, Or.inr (by omega)⟩
  have reach : ∀ r g, Healthy o I r g → ∀ s : Nat, max g 0 + (8 * life + 8 : Int) ≤ 4 * s + 6 →
      Reaches o I r s := fun r g h s hs => (h s (by omega)).2
  refine ⟨⟨rfl, rfl⟩, fun f hf r hr => Or.inr ?_, fun f hf r hr => Or.inr ?_,
    fun hrec f hf r hr => Or.inr ?_, fun hrec f hf r hr => Or.inr ?_⟩ <;>
    obtain rfl := Option.some.inj hf <;>
    obtain ⟨hr, hI⟩ := hr <;> have G := h r hr
  · have h₀ : Sleepy o I r → ∀ s : Nat, (0 : Int) ≤ 4 * s + 6 → (o r).Settled life 0 s :=
      fun h s _ => ⟨fun i _ _ => (h i).1, by omega, Or.inl rfl⟩
    exact ⟨fun h => safe (hc r hr) (G.safe 0 (Or.inl rfl)) (h₀ h), fun i h hL =>
      live (hc r hr) hI (G.safe 0 (Or.inl rfl)) (G.live 0 (Or.inl rfl)) hp (h₀ h)
        (fun s _ => (h s).2) le_rfl hL⟩
  · intro T b₀ b₁ ⟨m, e, O, hg, hT, _, he⟩ v hv t ht _ u hu C hC
    have hb : (system Rules o I).delays r 5 = 5 := by simp [System.delays, system]
    rw [he, hb] at ht
    have h6 : (6 : Int) ≤ T := hv.1
    have l : ∀ t, ((system Rules o I).shown r).last t = ((t - 6) / 4).toNat := fun _ => rfl
    exact (G.survives ho m e v _ C O (by rw [l]; omega) hC).2.1 _ (by rw [l]; omega)
      (fun i hi _ => hg i hi) u hu.2
  · intro i g h _
    erw [healed]
    exact safe (hc r hr) (G.safe _ (Or.inr hrec)) (settled r g h)
  · intro i g h hL
    erw [healed]
    exact live (hc r hr) hI (G.safe _ (Or.inr hrec)) (G.live _ (Or.inr hrec)) hp (settled r g h)
      (reach r g h) (by omega) hL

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

/-! ## The situations occur -/

/-- **A run in which something is owed**: it follows the rules, all its slots are good, also for
items, every slot has a sole proposer that is honest and awake, two nodes are awake throughout,
every voter is awake throughout, and users gave a node an item in the first slot. -/
structure Witness (Rules : Runs → Prop) (o : Runs → Outcome V B) (I : Intake V B Runs Item)
    (r : Runs) : Prop where
  rules : Rules r
  includes : Includes o I r
  good : ∀ s, (o r).good s
  onTime : ∀ s, (o r).onTime s
  reaches : ∀ s, Reaches o I r s
  led : ∀ s, ∃ p Q, (o r).onlyLeader s p Q
  pair : ∃ u v, u ≠ v ∧ ∀ s, u ∈ (o r).awake s ∧ v ∈ (o r).awake s
  voters : ∀ s, ∀ v ∈ (o r).voters s, ∀ i, v ∈ (o r).awake i
  asked : ∃ v, (I.asked r v 0).Nonempty

omit [PartialOrder B] in
/-- In a witness run an item is owed from any time on, to a reader that is ready when it is due. -/
theorem Witness.owed {r : Runs} (w : Witness Rules o I r) (t₀ : Int) (D : Nat) :
    ((system Rules o I).shown r).Owed t₀ D := by
  obtain ⟨v, x, hx⟩ := w.asked
  obtain ⟨u, _, _, hu⟩ := w.pair
  refine ⟨x, 4, 4 * ((max t₀ 0).toNat + D + 1 : Nat) + 6, u, ⟨0, v, by omega, hx⟩, by omega,
    trivial, by omega, ?_⟩
  have e : ((4 * ((max t₀ 0).toNat + D + 1 : Nat) + 6 - 6 : Int) / 4).toNat =
      (max t₀ 0).toNat + D + 1 := by
    omega
  exact e ▸ (hu _).1

omit [PartialOrder B] in
/-- **A witness run shows that the situations occur.** The outage that it shows has no bad slot:
the chain's `Outage` allows that. -/
theorem Witness.occurs {r : Runs} (w : Witness Rules o I r) (hl : 2 ≤ life)
    (recovers : Prop := True) : Occurs Rules o I k life recovers := by
  have clean : (system Rules o I).Clean r := ⟨⟨w.rules, w.includes⟩, id⟩
  have lucky : ∀ i a b, Lucky (Rules := Rules) (I := I) ((system Rules o I).draw r) i a b :=
    fun i _ _ s => ⟨0, Nat.zero_le i, w.led s⟩
  obtain ⟨u, v, huv, hw⟩ := w.pair
  refine ⟨fun i => ⟨r, clean, fun s => ⟨w.good s, w.reaches s⟩, lucky i _ _, ?_⟩,
    ⟨r, 6, 4 * (k + 1 : Nat) + 2, 4 * (k + 2 : Nat) + 1, clean,
    ⟨k + 1, k + 2, ⟨fun i _ => w.good i, w.onTime _, ⟨by omega, by omega⟩, hl,
      fun s _ _ x hx i _ _ => w.voters s x hx i⟩, fun i _ => w.good i, by push_cast; omega, rfl,
      rfl⟩, by omega, ⟨u, le_rfl, (hw 0).1⟩, 4 * (k + 2 : Nat) + 6, u, ?_, trivial, by omega, ?_⟩,
    fun _ i g _ =>
      ⟨r, clean, fun s _ => ⟨w.good s, w.reaches s⟩, lucky i _ _, ?_, ?_⟩⟩
  · simpa [System.delays, system] using w.owed 0 ((pace life).latency i + 1)
  · simp only [System.delays, system]
    omega
  · have e : ((4 * (k + 2 : Nat) + 6 - 6 : Int) / 4).toNat = k + 2 := by omega
    exact e ▸ (hw _).1
  · simpa [System.delays, system] using
      w.owed ((pace life).healed (system Rules o I) r i g) ((pace life).latency i + 1)
  · set t₀ := (pace life).healed (system Rules o I) r i g
    have e : ∀ n : Nat, ((4 * (n : Int) + 6 - 6) / 4).toNat = n := fun n => by omega
    refine ⟨u, v, 4 * ((max t₀ 0).toNat + 1 : Nat) + 6, 4 * ((max t₀ 0).toNat + 2 : Nat) + 6, huv,
      by omega, by omega, trivial, ⟨by omega, ?_⟩, ⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩
    · exact (e _).symm ▸ (hw _).1
    · exact (e _).symm ▸ (hw _).2
    · exact (e _).symm ▸ (hw _).1

end Consensus.Layers.Chain
end

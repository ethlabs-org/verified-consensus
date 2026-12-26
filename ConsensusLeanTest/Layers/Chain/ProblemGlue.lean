module
public import ConsensusLeanTest.Layers.Chain.Problem

public section

/-! # The claims of the chain solve the generic problem -/

namespace Consensus.Layers.Chain

variable {V B Runs : Type} [PartialOrder B] {Rules : Runs → Prop} {o : Runs → Outcome V B}
  {k life : Nat}

/-- Two facts that follow from the definitions at each level: what a node confirms is closed
downwards, and before a good slot somebody is awake. -/
structure Plain (o : Outcome V B) : Prop where
  closed : ∀ v s C D, o.confirms v s C → D ≤ C → o.confirms v s D
  someone : ∀ s, o.good (s + 1) → (o.awake s).Nonempty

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
    ((system Rules o).shown r).Safe (fun v s => {C | (o r).confirms v s C}) t₀ := by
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
theorem live {r : Runs} {g i : Nat} {t₀ : Int} (hc : Plain (o r))
    (hs : (o r).Safe life g) (hl : (o r).Live life g)
    (h₀ : ∀ s : Nat, t₀ ≤ 4 * s + 6 → (o r).Settled life g s) (hp : 0 ≤ t₀)
    (luck : ∀ s, ∃ j ≤ i, ∃ p Q, (o r).onlyLeader (s + j) p Q) :
    ((system Rules o).shown r).Live (fun v s => {C | (o r).confirms v s C}) t₀
      ((system Rules o).delays r (4 * i + 12 + 1)) := by
  intro x t t' hx ht _ v hv
  have hd : (system Rules o).delays r (4 * i + 12 + 1) = 4 * i + 13 := by
    simp [System.delays, system]
    omega
  rw [hd] at ht
  obtain ⟨j, hj, p, Q, hQ⟩ := luck ((max t t₀) / 4).toNat
  set s := ((max t t₀) / 4).toNat + j with hsdef
  have hset : (o r).Settled life g s := h₀ s (by omega)
  have good : ∀ i : Nat, s ≤ i → (o r).good i := fun i hi =>
    (h₀ i (by omega)).1 i (hset.2.1.trans hi) le_rfl
  have hin : Q.block ∈ x := hx s p Q hQ (by omega)
  have hv' : v ∈ (o r).awake ((t' - 6) / 4).toNat := hv.2
  refine ⟨Q.block, ?_, hin⟩
  change (o r).confirms v ((t' - 6) / 4).toNat Q.block
  have hle : s + 1 ≤ ((t' - 6) / 4).toNat := by omega
  rcases hle.lt_or_eq with h | h
  · obtain ⟨w, hw⟩ := hc.someone (s + 1) (good _ (by omega))
    have hw := hl s p Q hset (good _ (by omega)) hQ trivial w hw
    exact (hs (s + 1) w _ (h₀ (s + 1) (by omega)) hw).2.1 _ h (h₀ _ (by omega)) v hv'
  · exact h ▸ hl s p Q hset (good _ (by omega)) hQ trivial v (h ▸ hv')

/-- **The claims of a level solve the generic problem.** -/
theorem solves (hc : ∀ r, Rules r → Plain (o r)) (hs : ∀ r, Rules r → ∀ g, (o r).Safe life g)
    (hl : ∀ r, Rules r → ∀ g, (o r).Live life g) (ho : ∀ r, Rules r → (o r).Survives k life) :
    Solves Rules o k life := by
  have healed : ∀ (r : Runs) (i : Nat) (g : Int), (pace life).healed (system Rules o) r i g =
      max g 0 + (8 * life + 8) := fun r i g => by
    simp [Pace.healed, System.delays, system, pace]
  have settled : ∀ r g, Healthy o r g → ∀ s : Nat, max g 0 + (8 * life + 8 : Int) ≤ 4 * s + 6 →
      (o r).Settled life ((max g 0 + 3) / 4).toNat s := fun r g h s hs =>
    ⟨fun i hi _ => h i (by omega), by omega, Or.inr (by omega)⟩
  refine ⟨fun f hf r hr => Or.inr ?_, fun f hf r hr => Or.inr ?_, fun f hf r hr => Or.inr ?_,
    fun f hf r hr => Or.inr ?_⟩ <;> obtain rfl := Option.some.inj hf
  · have h₀ : Sleepy o r → ∀ s : Nat, (0 : Int) ≤ 4 * s + 6 → (o r).Settled life 0 s :=
      fun h s _ => ⟨fun i _ _ => h i, by omega, Or.inl rfl⟩
    exact ⟨fun h => safe (hc r hr) (hs r hr 0) (h₀ h), fun i h hL =>
      live (hc r hr) (hs r hr 0) (hl r hr 0) (h₀ h) le_rfl hL⟩
  · intro i g h _
    erw [healed]
    exact safe (hc r hr) (hs r hr _) (settled r g h)
  · intro i g h hL
    erw [healed]
    exact live (hc r hr) (hs r hr _) (hl r hr _) (settled r g h) (by omega) hL
  · intro T b₀ b₁ ⟨m, e, O, hg, hT, _, he⟩ v hv t ht _ u hu C hC
    have hb : (system Rules o).delays r 0 = 0 := by simp [System.delays]
    rw [he, hb] at ht
    have h6 : (6 : Int) ≤ T := hv.1
    have l : ∀ t, ((system Rules o).shown r).last t = ((t - 6) / 4).toNat := fun _ => rfl
    exact (ho r hr m e v _ C O (by rw [l]; omega) hC).2.1 _ (by rw [l]; omega)
      (fun i hi _ => hg i hi) u hu.2

end Consensus.Layers.Chain
end

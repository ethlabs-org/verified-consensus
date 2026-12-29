module
public import ConsensusLeanLayers.Check.TodayCallsNewest

public section

/-! # A node goes by the newest justified pair that it knows of

Not part of the design and not measured.

`Settling.pairs` for nodes with calls: with each block that a node takes, it keeps the pair that it
goes by or takes a newer one (`learn`). Nothing is asked of the validators. -/

set_option linter.style.longLine false

namespace Consensus.Layers.TodayCalls

open Chain Finality Framed

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-- What `Settling.pairs` asks, for one node. -/
@[expose] def Paired (x : Text V B) (K : Known B) : Prop := ∀ b ∈ K.chains, ∀ p, x.justified b = some p → K.root ≤ p.2 →
  ∃ q, K.justified = some q ∧ (p.1 < q.1 ∨ p.1 = q.1 ∧ x.rank p.2 ≤ x.rank q.2)

omit [OrderBot B] in
/-- It stays so with each block that a node takes. -/
theorem Paired.take {x : Text V B} {K : Known B} (h : Paired x K) (b : B) : Paired x (learn x K b) := by
  classical
  -- before the root moves
  have h1 : Paired x ⟨insert b K.chains, K.root, if ∃ p, x.justified b = some p ∧ K.root ≤ p.2 ∧ ∀ q, K.justified = some q → q.1 < p.1 ∨ q.1 = p.1 ∧ x.rank q.2 < x.rank p.2 then x.justified b else K.justified⟩ := by
    intro c hc p hp hr
    dsimp only
    split
    · next hq =>
      obtain ⟨q, hq, -, hn⟩ := hq
      rcases hc with rfl | hc
      · exact ⟨p, hp, Or.inr ⟨rfl, le_rfl⟩⟩
      · obtain ⟨q', h2, h3⟩ := h c hc p hp hr
        have := hn q' h2
        exact ⟨q, hq, by omega⟩
    · next hq =>
      rcases hc with rfl | hc
      · by_contra hn
        push Not at hn
        exact hq ⟨p, hp, hr, fun q h2 => by have := hn q h2; omega⟩
      · exact h c hc p hp hr
  unfold learn
  dsimp only
  generalize (if ∃ p, x.justified b = some p ∧ K.root ≤ p.2 ∧ ∀ q, K.justified = some q → q.1 < p.1 ∨ q.1 = p.1 ∧ x.rank q.2 < x.rank p.2 then x.justified b else K.justified) = j at h1 ⊢
  rcases x.record.final b with _ | p
  · exact h1
  · dsimp only
    split
    · next hq => exact fun c hc p hp hr => h1 c hc p hp (hq.1.le.trans hr)
    · exact h1

/-- **A node goes by the newest pair**, at any time, also between two calls. -/
theorem paired {P : Parts V B} (h0 : P.text.justified ⊥ = none) (r : Run P) (v : V) (t : Nat) : Paired P.text (r.knows v t) ∧ ∀ i, Paired P.text (r.within v t i).known := by
  have start : Paired P.text ⟨{⊥}, ⊥, none⟩ := by
    rintro b rfl p hp
    rw [h0] at hp; cases hp
  have hQ := fun K b (h : Paired P.text K) (_ : ∀ a < b, a ∈ K.chains) => h.take b
  exact ⟨known_at hQ start r v t, fun i => known_within hQ start r v t i⟩

end Consensus.Layers.TodayCalls
end

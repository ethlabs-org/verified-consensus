module
public import ConsensusLeanLayers.Check.Chain
public import ConsensusLeanLayers.FastLocks.Glue

public section

/-! # A check of the obligations of fast locks

Not part of the design and not measured. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.FastLocks

open Chain

theorem fastSound : FastSound := fun _ _ _ _ _ _ _ _ hl =>
  ⟨fun j _ H _ hL => hL.2.2.1.trans_le (hl j H), fun _ _ _ _ hL _ => hL.2.2.2.1.1.1, fun _ _ _ _ _ _ hL M hM _ => hL.2.2.2.1.2 M hM⟩

/-- **With few others, one of the voters is behind each block with half support.** -/
theorem half_voter {V B : Type} [PartialOrder B] [OrderBot B] {P : Parts V B} {r : Run V B} {size : Nat → Set V → Nat} {K : Nat → Set V} (hc : Counts size) (h : r.Follows P) {v : V} {j : Nat} {C : B}
    (few : 2 * size j (r.others j) < size j (K j)) (half : C ∈ HalfSupport size K j (r.notes v j)) : ∃ x ∈ r.voters j, C ≤ r.vote j x := by
  by_contra hn
  have h1 := hc.mono j (support (r.look v j 2 (4 * j + 6)).resolved (r.seen v j 6) C) (r.others j) fun x ⟨⟨Y, hY, hXY⟩, _⟩ =>
    have ⟨h3, h4⟩ := h.genuine v j 2 x Y hY.1
    h3.resolve_left fun hv => hn ⟨x, hv, hXY.trans (h4 hv).le⟩
  have h2 : size j (K j) ≤ 2 * size j (support (r.look v j 2 (4 * j + 6)).resolved (r.seen v j 6) C) := half.2
  omega

theorem fastFair : FastFair := by
  intro V B _ _ P r K last k hc h ho v j H L ⟨_, _, _, hg⟩ _
  obtain ⟨x, hx, hLx⟩ := half_voter hc h (ho j (Nat.zero_le j)) hg.1.1
  exact ⟨fun a C hall ⟨i, h1, h2, _⟩ _ => h.tree _ _ _ (hall j (by omega) le_rfl x hx) hLx, fun _ _ => Or.inr ⟨j, le_rfl, x, hx, hLx⟩⟩

theorem addsUpWithin : AddsUpWithin := fun _ _ _ _ _ => min_le_left _ _

theorem fastWorks : FastWorks := ⟨fastSound, fastFair⟩

end Consensus.Layers.FastLocks
end

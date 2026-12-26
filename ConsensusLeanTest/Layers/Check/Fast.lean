module
public import ConsensusLeanTest.Layers.Check.Chain
public import ConsensusLeanTest.Layers.FastLocks.Glue

public section

/-! # A check of the obligations of fast locks

Not part of the design and not measured. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.FastLocks

open Chain

theorem fastSound : FastSound := fun _ _ _ _ _ _ _ _ hl =>
  ⟨fun j _ H _ hL => hL.2.2.1.trans_le (hl j H), fun _ _ _ _ hL _ => hL.2.2.2.1.1.1, fun _ _ _ _ _ _ hL M hM _ => hL.2.2.2.1.2 M hM⟩

theorem fastFair : FastFair := by
  intro V B _ _ P r K last k hc h ho v j H L ⟨_, _, _, hg⟩ _
  -- one of the voters supports the block
  obtain ⟨x, hx, hLx⟩ : ∃ x ∈ r.voters j, L.block ≤ r.vote j x := by
    by_contra hn
    have hsub : support (r.look v j 2 (4 * j + 6)).resolved (r.seen v j 6) L.block ⊆ r.others j := by
      rintro x ⟨⟨Y, hY, hXY⟩, -⟩
      obtain ⟨h3, h4⟩ := h.genuine v j 2 x Y hY.1
      exact h3.resolve_left fun hv => hn ⟨x, hv, hXY.trans (h4 hv).le⟩
    have h5 := hc.mono j _ _ hsub
    have h6 : P.size j (K j) ≤ 2 * P.size j (support (r.look v j 2 (4 * j + 6)).resolved (r.seen v j 6) L.block) := hg.1.1.2
    have := ho j
    omega
  exact ⟨fun a C hall ⟨i, h1, h2, _⟩ _ => h.tree _ _ _ (hall j (by omega) le_rfl x hx) hLx, fun _ _ => Or.inr ⟨j, le_rfl, x, hx, hLx⟩⟩

theorem addsUpWithin : AddsUpWithin := fun _ _ _ _ _ => min_le_left _ _

theorem fastWorks : FastWorks := ⟨fastSound, fastFair⟩

end Consensus.Layers.FastLocks
end

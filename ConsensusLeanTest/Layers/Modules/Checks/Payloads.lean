module
public import ConsensusLeanTest.Layers.Modules.Feature.PayloadsObligations
public import ConsensusLeanTest.Layers.Modules.Checks.Chain

public section

/-! # Throwaway proofs of obligations: payloads

They show that the obligations hold as stated. Not tidied, and not part of the design. -/

set_option linter.all false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Consensus.Layers.Modules

theorem o_seen : Payloads.Seen := by
  intro V B _ _ _ size ρ l hm hb r hgood v s C hC X hXC hX0 hbX
  have h := r.follows
  -- a majority in a good slot contains a voter
  have some_voter : ∀ t, ∀ w ∈ r.chain.awake t, ∀ early all : Votes V B, early ⊆ all → r.chain.seen w t 2 ⊆ all → (∃ d, early ⊆ r.chain.seen w t d) →
      ∀ Y, Majority (size t) early all Y → ∃ x ∈ r.chain.voters t, Y ≤ r.chain.vote t x := by
    rintro t w hw early all he h2 ⟨d, h6⟩ Y hY
    by_contra hn
    have hs : support early all Y ⊆ r.chain.others t \ r.chain.voters t := by
      rintro x ⟨⟨Z, hZ, hYZ⟩, -⟩
      have g := h.genuine w t d x Z (h6 hZ)
      have hx : x ∉ r.chain.voters t := fun hx => hn ⟨x, hx, g.2 hx ▸ hYZ⟩
      exact ⟨g.1.resolve_left hx, hx⟩
    have hh : r.chain.voters t ∪ support early all Y ⊆ heard all := Set.union_subset
      (fun x hx => ⟨_, h2 ((hgood t).arrive x hx w hw)⟩) fun x ⟨⟨Z, hZ, _⟩, _⟩ => ⟨Z, he hZ⟩
    have a1 := (hm t).mono _ _ hh
    have a2 := (hm t).add (r.chain.voters t) (support early all Y)
    have e : r.chain.voters t ∩ support early all Y = ∅ := by
      ext x; exact ⟨fun ⟨a, b⟩ => (hs b).2 a, fun a => a.elim⟩
    rw [e, (hm t).empty] at a2
    have a3 := (hm t).mono _ _ (hs.trans Set.sdiff_subset)
    have a4 : size t _ < size t _ := (hgood t).majority
    unfold Majority at hY
    omega
  have of_result : ∀ t w R, r.chain.result w t = some R → X ≤ R → ∃ x ∈ r.chain.voters t, X ≤ r.chain.vote t x := by
    intro t w R hR hXR
    have hw := Run.awake_of_result h hR
    exact some_voter t w hw _ _ (h.keeps t w hw 2 6 (by omega)) (h.keeps t w hw 2 6 (by omega)) ⟨2, subset_rfl⟩ X ((h.results t w hw X).2 ⟨R, hR, hXR⟩)
  have main : ∀ i, ∀ w ∈ r.chain.voters i, X ≤ r.chain.vote i w → ∃ i' ≤ i, ∃ u ∈ r.chain.voters i', r.payloads.below X ∈ r.payloads.has i' u := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
    intro w hw hle
    cases i with
    | zero => rw [h.start w hw] at hle; exact absurd (le_antisymm hle bot_le) hX0
    | succ t =>
      have hwt := h.joined t hw
      have ofHead : X ≤ r.chain.head (t + 1) w → ∃ i' ≤ t + 1, ∃ u ∈ r.chain.voters i', r.payloads.below X ∈ r.payloads.has i' u := by
        intro hH
        have back : ∀ j ≤ t, (∃ x ∈ r.chain.voters j, X ≤ r.chain.vote j x) → ∃ i' ≤ t + 1, ∃ u ∈ r.chain.voters i', r.payloads.below X ∈ r.payloads.has i' u :=
          fun j hj ⟨x, hx, hv⟩ => let ⟨i', a, b⟩ := ih j (by omega) x hx hv; ⟨i', by omega, b⟩
        rcases (h.heads t w hw).isOne with e | ⟨j, h1, hL⟩ | hM
        · rw [e] at hH; exact absurd (le_antisymm hH bot_le) hX0
        · obtain ⟨-, R, hR, hHR⟩ := hb r.chain w j _ _ (h.writes w j ▸ hL)
          exact back j (by omega) (of_result j w R hR (hH.trans hHR))
        · obtain ⟨x, hx, hv⟩ := some_voter t w hwt _ _ subset_rfl ((h.keeps t w hwt 2 3 (by omega)).trans Set.subset_union_left) ⟨5, Run.view_le h hwt⟩ _ hM
          exact back t le_rfl ⟨x, hx, hH.trans hv⟩
      rcases r.proposed.votes t w hw with ⟨P, hP, h1, h2, h3⟩ | ⟨-, h3⟩
      · obtain ⟨p1, p2, p3⟩ := r.proposed.onParent _ _ P hP
        rw [h3] at hle
        rcases hle.lt_or_eq with hlt | rfl
        · exact ofHead (h1 ▸ p3 X hlt)
        · exact ⟨t + 1, le_rfl, w, hw, h2.1 hbX⟩
      · exact ofHead (h3 ▸ hle)
  obtain ⟨⟨R, hR, hCR⟩, -⟩ := hC
  obtain ⟨x, hx, hv⟩ := of_result s v R hR (hXC.trans hCR)
  exact main s x hx hv
end Consensus.Layers.Modules

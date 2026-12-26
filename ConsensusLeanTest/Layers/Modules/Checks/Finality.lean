module
public import ConsensusLeanTest.Layers.Modules.Feature.FinalityObligations
public import ConsensusLeanTest.Layers.Modules.Feature.ChangingSetGlue
public import ConsensusLeanTest.Layers.Modules.Checks.Chain

public section

/-! # Throwaway proofs of obligations: finality

They show that the obligations hold as stated. Not tidied, and not part of the design. -/

set_option linter.all false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Consensus.Layers.Modules

theorem o_changing : Finality.AccountableChanging := by
  intro V B _ _ f members h b b' p p' hb hb' hne
  have key : ∀ b b' p p', f.final b = some p → f.final b' = some p' → ¬ OneChain p.2 p'.2 → p.1 ≤ p'.1 → ∃ T T', T ≠ T' ∧
      2 * (members T).ncard + 2 * (members T').ncard ≤ 3 * (members T ∪ members T').ncard + 3 * {v ∈ members T ∩ members T' | f.Offends v}.ncard := by
    intro b b' p p' hb hb' hne hle
    obtain ⟨h1, -, -, -, hq⟩ := h.finalize b p.1 p.2 hb
    obtain ⟨-, hlt, hT', -, -⟩ := h.finalize b' p'.1 p'.2 hb'
    obtain ⟨T, hT, hq'⟩ := h.leave b' p.1 h1 (hle.trans_lt hlt)
    have hd : p.2 ≠ T := fun e => hne (h.tree _ _ _ (e ▸ hT) hT')
    refine ⟨p.2, T, hd, ?_⟩
    have hsub : {v ∈ members p.2 | (v, p) ∈ f.finalizing b} ∩ {v ∈ members T | (v, (p.1, T)) ∈ f.leaving b'} ⊆ {v ∈ members p.2 ∩ members T | f.Offends v} :=
      fun v hv => ⟨⟨hv.1.1, hv.2.1⟩, b, b', p.1, p.2, T, hd, hv.1.2, hv.2.2⟩
    have h2 := Set.ncard_union_add_ncard_inter {v ∈ members p.2 | (v, p) ∈ f.finalizing b} {v ∈ members T | (v, (p.1, T)) ∈ f.leaving b'}
    have h3 := Set.ncard_le_ncard (s := {v ∈ members p.2 | (v, p) ∈ f.finalizing b} ∪ {v ∈ members T | (v, (p.1, T)) ∈ f.leaving b'}) (t := members p.2 ∪ members T)
      (Set.union_subset_union (fun _ h => h.1) fun _ h => h.1) (Set.toFinite _)
    have h4 := Set.ncard_le_ncard hsub (Set.toFinite _)
    unfold Finality.Quorum at hq hq'
    change 2 * (members p.2).ncard ≤ 3 * {v ∈ members p.2 | (v, p) ∈ f.finalizing b}.ncard at hq
    change 2 * (members T).ncard ≤ 3 * {v ∈ members T | (v, (p.1, T)) ∈ f.leaving b'}.ncard at hq'
    omega
  rcases le_total p.1 p'.1 with hle | hle
  · exact key b b' p p' hb hb' hne hle
  · exact key b' b p' p hb' hb (fun h => hne h.symm) hle

theorem o_accountable : Finality.Accountable := Finality.accountable_of_changing o_changing

theorem o_stays : Finality.StaysOnChain := by
  intro V B _ _ _ D during k l hl hlk hm hS hc r h hd f hf honest hfl hcard m e v s C O hsm hC b p hp
  have votes := (o_survives V B D during k l hl hlk hm hS hc r h hd).votes m e O s v C hsm hC
  obtain ⟨hb, -, -, hst⟩ := hS
  have back := fun v i s X (hL : X ∈ r.locks v i s) => hb r v i s X (h.writes v i ▸ hL)
  have F := Run.follow hm hb h (g := 0) (fun j X => ∃ u R, r.result u j = some R ∧ X ≤ R)
    (fun j X hX => ⟨Nat.zero_le _, hX⟩) (fun j X hX i hi v s _ _ _ Y hL => Or.inl ⟨v, (back v i s Y hL).2⟩)
  -- all locks are on one chain with C
  have chain : ∀ m e, r.Outage D k l m e → ∀ s C, s + 1 ≤ m → ∀ j, (∀ i, s < i → i ≤ max j (s + 1) → r.AllVoteFor i C) →
      ∀ v s', ∀ X ∈ r.locks v j s', OneChain C X := by
    intro m e O s C hsm j hall v s' L hL
    have h1 := O.short
    rcases Nat.lt_or_ge s j with hsj | hjs
    · refine hst r h hd s j C (fun i h2 h3 => hall i h2 (by omega)) ?_ v s' L (h.writes v j ▸ hL)
      rcases Nat.lt_or_ge j m with hjm | hmj
      · exact ⟨j, hsj, le_rfl, by omega, O.before j hjm.le⟩
      · rcases Nat.lt_or_ge j e with hje | hej
        · exact ⟨m, by omega, hmj, by omega, O.before m le_rfl⟩
        · exact ⟨j, hsj, le_rfl, by omega, O.after j hej⟩
    · obtain ⟨w, hw⟩ := (O.before (s + 1) hsm).voter hm
      exact h.tree _ _ _ (hall (s + 1) (by omega) (by omega) w hw)
        (F (s + 1) (fun i _ hi => O.before i (by omega)) j _ ⟨v, (back v j s' L hL).2⟩ (by omega) w hw)
  have hq := (hf.finalize b p.1 p.2 hp).2.2.2.1
  obtain ⟨u, hu, huh⟩ : ∃ u, (u, p) ∈ f.leaving b ∧ u ∈ honest := by
    by_contra hn
    push Not at hn
    have := Set.ncard_le_ncard (s := {v | (v, p) ∈ f.leaving b}) (t := honestᶜ) hn (Set.toFinite _)
    unfold Finality.TwoThirds at hq
    change 2 * Nat.card V ≤ 3 * {v | (v, p) ∈ f.leaving b}.ncard at hq
    omega
  obtain ⟨t, j, h1, hX⟩ := hfl b p.1 p.2 u huh hu
  exact chain m e O s C (by omega) j (fun i h3 _ => votes i h3) u t _ hX

end Consensus.Layers.Modules

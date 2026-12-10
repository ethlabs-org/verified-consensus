module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Service
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Live

public section

/-! # Progress rows in a reachable FG store -/

namespace Consensus.Goldilocks.Store

variable {P : Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}

/-- Attestations on a held chain are not above its height. Those at its current entry have
set their progress bits. -/
theorem rows_prog (hr : st.Reachable acp₀) {W : NodeBlock P ACP} (hW : W ∈ st.tree) :
    ∀ X, st.Anc X W → ∀ a ∈ X.fgPayload, a.h ≤ (st.σ W.root).h ∧
      (a.h = (st.σ W.root).h → a.T = (st.σ W.root).Th → a.val ∈ (st.σ W.root).prog) := by
  have hg := (accepted_tree _ _ _ _ hr).2.2.2 W hW
  clear hW
  induction hg with
  | refl =>
    intro X hX a ha
    rcases Relation.ReflTransGen.cases_tail hX with rfl | ⟨Z, -, -, -, hp⟩
    · cases ha
    · cases hp
  | @tail V W _ hpar ih =>
    obtain ⟨hV, hW, hp⟩ := hpar
    obtain ⟨-, -, -, ht⟩ := hr.step_σ hW hp
    intro X hX a ha
    have hX' := anc_parent hV hp hX
    have hle : a.h ≤ (st.σ V.root).h := by
      rcases hX' with rfl | hX'
      · rcases ((P.fg.stateTransition_eq_some.1 ht).1.2 a ha).2 with ⟨h, -⟩ | ⟨_, -, -, -, h⟩
        · exact h.le
        · exact h.le
      · exact (ih X hX' a ha).1
    rcases step_entry ht with ⟨hh, hT, -, hprog, -⟩ | ⟨hh, -, -⟩
    · refine ⟨hh ▸ hle, fun haH haT => hprog _ ?_⟩
      rw [hh] at haH
      rw [hT] at haT
      rcases hX' with rfl | hX'
      · exact Or.inr ⟨a, ha, rfl, haH, haT⟩
      · exact Or.inl ((ih X hX' a ha).2 haH haT)
    · exact ⟨by omega, fun haH => by omega⟩

/-- A mature block with a quorum of progress rows in its payload or on its parent's chain
enters the next height. -/
theorem cross_of_rows (hr : st.Reachable acp₀) {X Pr : NodeBlock P ACP}
    (hX : X ∈ st.tree) (hPr : Pr ∈ st.tree) (hpar : X.parent = some Pr.root)
    (S : Finset (Fin P.n)) (hS : P.fg.q ≤ S.card)
    (hrow : ∀ v ∈ S, ∃ a : FG.Att P.n, a.val = v ∧ a.h = (st.σ Pr.root).h ∧
      a.T = (st.σ Pr.root).Th ∧ (a ∈ X.fgPayload ∨ st.OnChain Pr a))
    (hage : (st.σ Pr.root).ThSlot + P.fg.δt ≤ X.slot) :
    (st.σ X.root).h = (st.σ Pr.root).h + 1 := by
  obtain ⟨-, -, -, ht⟩ := hr.step_σ hX hpar
  refine P.fg.cross_of_progress ht (hS.trans (Finset.card_le_card fun v hv => ?_)) hage
  obtain ⟨a, rfl, hh, hT, ha | ⟨Z, -, hZ, ha⟩⟩ := hrow v hv
  · exact mem_foldl_prog_of (Or.inr ⟨a, ha, rfl, hh, hT⟩)
  · exact mem_foldl_prog_of (Or.inl ((rows_prog hr hPr Z hZ a ha).2 hh hT))

/-- Counting attestations keeps the progress bits and sets those of the attestations that count
at the height: timeouts there, whatever they name, and target votes for the entry. -/
private theorem mem_foldl_prog_of_counts {n : Nat} {σ : FG.ChainState n}
    {atts : List (FG.Att n)} {v : Fin n}
    (h : v ∈ σ.prog ∨ ∃ a ∈ atts, a.val = v ∧ a.h = σ.h ∧ (a.timeout = true ∨ a.T = σ.Th)) :
    v ∈ (atts.foldl FG.ChainState.witnessedProcessAtt σ).prog := by
  induction atts generalizing σ with
  | nil => exact h.resolve_right (by simp)
  | cons a as ih =>
    obtain ⟨f, p, t, he⟩ := FG.ChainState.foldl_witnessedProcessAtt_eq σ [a]
    have hh : (σ.witnessedProcessAtt a).h = σ.h := by simpa using congrArg FG.ChainState.h he
    have hT : (σ.witnessedProcessAtt a).Th = σ.Th := by simpa using congrArg FG.ChainState.Th he
    have key : σ.prog ⊆ (σ.witnessedProcessAtt a).prog ∧
        (a.h = σ.h ∧ (a.timeout = true ∨ a.T = σ.Th) → a.val ∈ (σ.witnessedProcessAtt a).prog) := by
      clear * - σ a
      unfold FG.ChainState.witnessedProcessAtt
      rcases hf : a.fin with _ | q <;> dsimp only <;> split_ifs <;>
        simp_all [FG.ChainState.CountsAt]
    rw [List.foldl_cons]
    refine ih ?_
    rw [hh, hT]
    rcases h with h | ⟨b, hb, hbv, hbh, hbT⟩
    · exact Or.inl (key.1 h)
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact Or.inl (hbv ▸ key.2 ⟨hbh, hbT⟩)
      · exact Or.inr ⟨b, hb, hbv, hbh, hbT⟩

/-- One accepted block that keeps the height keeps the entry and the progress bits and adds the
bits of its attestations that count at the height; or it enters the next height. -/
private theorem step_entry_counts {gp : FG.FGParams} {σ σ' : FG.ChainState gp.n}
    {B : FG.FGBlock gp.n} (h : gp.stateTransition σ B = some σ') :
    (σ'.h = σ.h ∧ σ'.Th = σ.Th ∧
      ∀ v, (v ∈ σ.prog ∨ ∃ a ∈ B.atts, a.val = v ∧ a.h = σ.h ∧
        (a.timeout = true ∨ a.T = σ.Th)) → v ∈ σ'.prog) ∨
    (σ'.h = σ.h + 1 ∧ σ'.Th = B.root) := by
  obtain ⟨-, rfl⟩ := gp.stateTransition_eq_some.1 h
  have hP := fun v (hv : v ∈ σ.prog ∨ ∃ a ∈ B.atts, a.val = v ∧ a.h = σ.h ∧
      (a.timeout = true ∨ a.T = σ.Th)) =>
    mem_foldl_prog_of_counts (σ := { σ with s := B.slot }) hv
  obtain ⟨f, p, t, he⟩ := FG.ChainState.foldl_witnessedProcessAtt_eq { σ with s := B.slot } B.atts
  rw [he] at hP ⊢
  dsimp only at hP ⊢
  obtain ⟨F, hF, σ₁, rfl, -, hcase⟩ := gp.heightEvents_cases
    { σ with s := B.slot, L := B.root, fin := f, prog := p, target := t }
  rcases hcase with ⟨-, he'⟩ | ⟨-, -, he'⟩ | ⟨-, -, he'⟩ <;> rw [he']
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl, hP⟩

/-- Attestations on a held chain are not above its height; those that count at its current
height (timeouts there, target votes for its entry) have set their progress bits. -/
private theorem rows_prog_counts (hr : st.Reachable acp₀) {W : NodeBlock P ACP}
    (hW : W ∈ st.tree) :
    ∀ X, st.Anc X W → ∀ a ∈ X.fgPayload, a.h ≤ (st.σ W.root).h ∧
      (a.h = (st.σ W.root).h → (a.timeout = true ∨ a.T = (st.σ W.root).Th) →
        a.val ∈ (st.σ W.root).prog) := by
  have hg := (accepted_tree _ _ _ _ hr).2.2.2 W hW
  clear hW
  induction hg with
  | refl =>
    intro X hX a ha
    rcases Relation.ReflTransGen.cases_tail hX with rfl | ⟨Z, -, -, -, hp⟩
    · cases ha
    · cases hp
  | @tail V W _ hpar ih =>
    obtain ⟨hV, hW, hp⟩ := hpar
    obtain ⟨-, -, -, ht⟩ := hr.step_σ hW hp
    intro X hX a ha
    have hX' := anc_parent hV hp hX
    have hle : a.h ≤ (st.σ V.root).h := by
      rcases hX' with rfl | hX'
      · rcases ((P.fg.stateTransition_eq_some.1 ht).1.2 a ha).2 with ⟨h, -⟩ | ⟨_, -, -, -, h⟩
        · exact h.le
        · exact h.le
      · exact (ih X hX' a ha).1
    rcases step_entry_counts ht with ⟨hh, hT, hprog⟩ | ⟨hh, -⟩
    · refine ⟨hh ▸ hle, fun haH haT => hprog _ ?_⟩
      rw [hh] at haH
      rw [hT] at haT
      rcases hX' with rfl | hX'
      · exact Or.inr ⟨a, ha, rfl, haH, haT⟩
      · exact Or.inl ((ih X hX' a ha).2 haH haT)
    · exact ⟨by omega, fun haH => by omega⟩

/-- **A mature block with a quorum of counting rows crosses.** As `cross_of_rows`, with rows
that count at the parent's height: timeouts there, whatever block they name, or target votes for
its entry. -/
theorem cross_of_counting_rows (hr : st.Reachable acp₀) {X Pr : NodeBlock P ACP}
    (hX : X ∈ st.tree) (hPr : Pr ∈ st.tree) (hpar : X.parent = some Pr.root)
    (S : Finset (Fin P.n)) (hS : P.fg.q ≤ S.card)
    (hrow : ∀ v ∈ S, ∃ a : FG.Att P.n, a.val = v ∧ a.h = (st.σ Pr.root).h ∧
      (a.timeout = true ∨ a.T = (st.σ Pr.root).Th) ∧ (a ∈ X.fgPayload ∨ st.OnChain Pr a))
    (hage : (st.σ Pr.root).ThSlot + P.fg.δt ≤ X.slot) :
    (st.σ X.root).h = (st.σ Pr.root).h + 1 := by
  obtain ⟨-, -, -, ht⟩ := hr.step_σ hX hpar
  refine P.fg.cross_of_progress ht (hS.trans (Finset.card_le_card fun v hv => ?_)) hage
  obtain ⟨a, rfl, hh, hT, ha | ⟨Z, -, hZ, ha⟩⟩ := hrow v hv
  · exact mem_foldl_prog_of_counts (Or.inr ⟨a, ha, rfl, hh, hT⟩)
  · exact mem_foldl_prog_of_counts (Or.inl ((rows_prog_counts hr hPr Z hZ a ha).2 hh hT))

end Consensus.Goldilocks.Store

end

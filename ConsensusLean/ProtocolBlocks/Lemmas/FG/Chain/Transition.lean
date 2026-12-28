module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.State
public import Mathlib.Data.Set.Card

public section

/-! # One block of the finality gadget

What one accepted block does to the chain state: which votes it counts, and whether it finalizes,
justifies or times out. -/

/-! ## Goldilocks FG: one block of the state transition

The step facts that the chain-level proofs share: the chain fold one block at a time, the
counting of a block's attestations (it changes only `fin`, `prog` and `target`), and the
finality step. -/

namespace Consensus.Goldilocks.FG

namespace QuorumRule

variable {n : Nat} (Q : QuorumRule n) {c : List (FGBlock n)}

theorem on_mono {S T : Finset (Fin n)} (h : S ⊆ T) (hS : Q.On c S) : Q.On c T := Q.mono h hS

/-- The stock rule counts signers. -/
theorem stock_on {hn : 1 ≤ n} {S : Finset (Fin n)} :
    (stock n hn).On c S ↔ (2 * n + 2) / 3 ≤ S.card := by simp [On, stock]

end QuorumRule

namespace ChainState

variable {n : Nat}

private theorem processAtt_eq (σ : ChainState n) (a : Att n) :
    ∃ fin prog target, σ.processAtt a = { σ with fin := fin, prog := prog, target := target } := by
  unfold processAtt
  dsimp only
  repeat' split
  all_goals exact ⟨_, _, _, rfl⟩

/-- Counting attestations changes only the finality, progress and target bits. -/
theorem foldl_processAtt_eq (σ : ChainState n) (atts : List (Att n)) :
    ∃ fin prog target, atts.foldl processAtt σ =
      { σ with fin := fin, prog := prog, target := target } := by
  induction atts generalizing σ with
  | nil => exact ⟨_, _, _, rfl⟩
  | cons a as ih =>
    obtain ⟨f, p, t, he⟩ := σ.processAtt_eq a
    obtain ⟨f', p', t', he'⟩ := ih (σ.processAtt a)
    rw [List.foldl_cons, he', he]
    exact ⟨f', p', t', rfl⟩

/-- Counting attestations keeps `Q_target ⊆ Q_prog`. -/
theorem foldl_processAtt_target_subset (σ : ChainState n) (atts : List (Att n))
    (h : σ.target ⊆ σ.prog) :
    (atts.foldl processAtt σ).target ⊆ (atts.foldl processAtt σ).prog := by
  induction atts generalizing σ with
  | nil => exact h
  | cons a as ih =>
    refine ih _ ?_
    unfold processAtt
    dsimp only
    repeat' split
    all_goals first
      | exact h
      | exact Finset.insert_subset_insert _ h
      | exact h.trans (Finset.subset_insert _ _)

/-- The pending pair is the latest justification while it is not finalized. -/
theorem mem_pending {σ : ChainState n} {p : Nat × Nat} :
    p ∈ σ.pending ↔ σ.hF < σ.hj ∧ p = (σ.hj, σ.J) := by
  unfold pending
  split_ifs with h <;> simp [h, eq_comm]

/-- Counting an attestation keeps the height, the entry and the pending pair. -/
theorem processAtt_fields (σ : ChainState n) (a : Att n) :
    (σ.processAtt a).h = σ.h ∧ (σ.processAtt a).Th = σ.Th ∧
      (σ.processAtt a).pending = σ.pending := by
  obtain ⟨f, p, t, he⟩ := foldl_processAtt_eq σ [a]
  simp only [List.foldl_cons, List.foldl_nil] at he
  simp [he, pending]

/-- A progress bit after counting is old or set by a counted attestation on the entry. -/
theorem mem_foldl_processAtt_prog {σ : ChainState n} {atts : List (Att n)} {v : Fin n}
    (h : v ∈ (atts.foldl processAtt σ).prog) :
    v ∈ σ.prog ∨ ∃ a ∈ atts, a.val = v ∧ a.h = σ.h ∧ a.T = σ.Th := by
  induction atts generalizing σ with
  | nil => exact Or.inl h
  | cons a as ih =>
    obtain ⟨hh, hT, -⟩ := σ.processAtt_fields a
    rcases ih h with h | ⟨b, hb, hb'⟩
    · have : v ∈ σ.prog ∨ (a.val = v ∧ a.h = σ.h ∧ a.T = σ.Th) := by
        clear ih hh hT
        unfold processAtt at h
        dsimp only at h
        repeat' split at h
        all_goals simp_all
        all_goals exact h.elim (fun h => Or.inr h.symm) Or.inl
      exact this.imp_right fun h => ⟨a, List.mem_cons_self, h⟩
    · rw [hh, hT] at hb'
      exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hb'⟩

/-- Counting attestations keeps the finality bits. -/
theorem fin_subset_foldl_processAtt (σ : ChainState n) (atts : List (Att n)) :
    σ.fin ⊆ (atts.foldl processAtt σ).fin := by
  induction atts generalizing σ with
  | nil => exact subset_rfl
  | cons a as ih =>
    refine subset_trans ?_ (ih _)
    unfold processAtt
    dsimp only
    repeat' split
    all_goals simp

/-- A finality bit after counting is old or set by a counted attestation whose finality pair
is pending. -/
theorem mem_foldl_processAtt_fin {σ : ChainState n} {atts : List (Att n)} {v : Fin n}
    (h : v ∈ (atts.foldl processAtt σ).fin) :
    v ∈ σ.fin ∨ ∃ a ∈ atts, a.val = v ∧ ∃ p ∈ σ.pending, a.fin = some p := by
  induction atts generalizing σ with
  | nil => exact Or.inl h
  | cons a as ih =>
    obtain ⟨-, -, hp⟩ := σ.processAtt_fields a
    rcases ih h with h | ⟨b, hb, hb'⟩
    · have : v ∈ σ.fin ∨ (a.val = v ∧ ∃ p ∈ σ.pending, a.fin = some p) := by
        clear ih hp
        unfold processAtt at h
        dsimp only at h
        repeat' split at h
        all_goals aesop
      exact this.imp_right fun h => ⟨a, List.mem_cons_self, h⟩
    · rw [hp] at hb'
      exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hb'⟩

/-- A target bit after counting is old or set by a counted non-timeout attestation on the
entry. -/
theorem mem_foldl_processAtt_target {σ : ChainState n} {atts : List (Att n)}
    {v : Fin n} (h : v ∈ (atts.foldl processAtt σ).target) :
    v ∈ σ.target ∨ ∃ a ∈ atts, a.val = v ∧ a.h = σ.h ∧ a.T = σ.Th ∧ a.timeout = false := by
  induction atts generalizing σ with
  | nil => exact Or.inl h
  | cons a as ih =>
    obtain ⟨hh, hT, -⟩ := σ.processAtt_fields a
    rcases ih h with h | ⟨b, hb, hb'⟩
    · have : v ∈ σ.target ∨ (a.val = v ∧ a.h = σ.h ∧ a.T = σ.Th ∧ a.timeout = false) := by
        clear ih hh hT
        unfold processAtt at h
        dsimp only at h
        repeat' split at h
        all_goals aesop
      exact this.imp_right fun h => ⟨a, List.mem_cons_self, h⟩
    · rw [hh, hT] at hb'
      exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hb'⟩

end ChainState

namespace FGParams

variable (gp : FGParams)

theorem chainState_nil : gp.chainState [] = some (ChainState.init gp) := rfl

theorem chainState_append (c : List (FGBlock gp.n)) (B : FGBlock gp.n) :
    gp.chainState (c ++ [B]) = (gp.chainState c).bind (gp.stateTransition · B) := by
  simp only [chainState, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Induction over the chains that have a state, one block at a time. -/
theorem chainState_induction {P : List (FGBlock gp.n) → ChainState gp.n → Prop}
    (init : P [] (ChainState.init gp))
    (step : ∀ c σ B σ', gp.chainState c = some σ → P c σ → gp.stateTransition σ B = some σ' →
      P (c ++ [B]) σ')
    {c : List (FGBlock gp.n)} {σ : ChainState gp.n} (h : gp.chainState c = some σ) : P c σ := by
  induction c using List.reverseRecOn generalizing σ with
  | nil => cases h; exact init
  | append_singleton c B ih =>
    rw [chainState_append, Option.bind_eq_some_iff] at h
    obtain ⟨σ₀, h₀, hB⟩ := h
    exact step c σ₀ B σ h₀ (ih h₀) hB

/-- Under the stock rule a quorum is `q` signers. -/
theorem on_iff [gp.StockRule] {c : List (FGBlock gp.n)} {S : Finset (Fin gp.n)} :
    gp.quorum.On c S ↔ gp.q ≤ S.card := by
  rw [StockRule.quorum_eq, QuorumRule.stock_on, q]

/-- With fewer than `q` signers outside `H`, a quorum of the stock rule has a signer in `H`. -/
theorem exists_mem_of_on [gp.StockRule] {c : List (FGBlock gp.n)} {S : Finset (Fin gp.n)}
    {H : Set (Fin gp.n)} (hq : Hᶜ.ncard < gp.q) (hS : gp.quorum.On c S) : ∃ v ∈ S, v ∈ H := by
  by_contra! h
  have := Set.ncard_le_ncard (s := (S : Set (Fin gp.n))) (t := Hᶜ) h (Set.toFinite _)
  rw [Set.ncard_coe_finset] at this
  have := gp.on_iff.1 hS
  omega

theorem stateTransition_eq_some {σ σ' : ChainState gp.n} {B : FGBlock gp.n} :
    gp.stateTransition σ B = some σ' ↔
      (σ.s < B.slot ∧
        ∀ a ∈ B.atts, a.WellFormed ∧ σ.validAtt a) ∧
      QuorumStep.heightEvents (gp.quorum.On σ.chain) gp.δt
        { B.atts.foldl ChainState.processAtt { σ with s := B.slot } with
          L := B.root, chain := σ.chain ++ [B] } = σ' := by
  unfold stateTransition
  split_ifs with h
  · exact ⟨fun e => ⟨h, Option.some.inj e⟩, fun ⟨_, e⟩ => congrArg some e⟩
  · exact ⟨fun e => (nomatch e), fun ⟨h', _⟩ => absurd h' h⟩

end FGParams

/-! Quorum-parametric height events. Execution instances identify their projected step
with this algorithm at the pre-step family's index. -/

namespace QuorumStep

variable {n : Nat} (Q : Finset (Fin n) → Prop) [DecidablePred Q]

omit [DecidablePred Q] in
theorem justifies_iff (σ : ChainState n) :
    justifies Q σ ↔ Q σ.target ∧ (¬ σ.previousHeightJustified ∨ σ.hF = σ.hj) := by rfl

omit [DecidablePred Q] in
theorem timesOut_iff (δt : Nat) (σ : ChainState n) :
    timesOut Q δt σ ↔ Q σ.prog ∧ σ.ThSlot + δt ≤ σ.s := by rfl

/-- The finality step keeps `(F, h_F)`, or a finality quorum moves it to the pending `(J, h_j)`. -/
theorem finalize_eq (σ : ChainState n) :
    ∃ F hF, finalize Q σ = { σ with F := F, hF := hF } ∧
      ((F = σ.F ∧ hF = σ.hF) ∨ (F = σ.J ∧ hF = σ.hj ∧ σ.hF < σ.hj ∧ Q σ.fin)) := by
  unfold finalize
  split_ifs with h
  · exact ⟨_, _, rfl, Or.inr ⟨rfl, rfl, h⟩⟩
  · exact ⟨σ.F, σ.hF, rfl, Or.inl ⟨rfl, rfl⟩⟩

/-- A finality quorum finalizes the pending justification. -/
theorem finalize_of_quorum {σ : ChainState n} (hp : σ.hF < σ.hj) (hq : Q σ.fin) :
    finalize Q σ = { σ with F := σ.J, hF := σ.hj } := ite_eq_left ⟨hp, hq⟩

/-- A target quorum and a finality quorum justify, and finalize the pending justification. -/
theorem justify_of_target_fin (δt : Nat) (σ : ChainState n) (hp : σ.hF < σ.hj) (hq : Q σ.target)
    (hf : Q σ.fin) : (heightEvents Q δt σ).hj = σ.h ∧ (heightEvents Q δt σ).J = σ.Th ∧
      (heightEvents Q δt σ).hF = σ.hj := by
  have hj : justifies Q { σ with F := σ.J, hF := σ.hj } := ⟨hq, Or.inr rfl⟩
  unfold heightEvents
  simp only [finalize_of_quorum Q hp hf, hj, ↓reduceIte]
  exact ⟨rfl, rfl, rfl⟩

/-- The height events: the finality step gives `σ₁`, which then justifies (the votes to finalize
start again, advance), times out (advance) or stays. -/
theorem heightEvents_cases (δt : Nat) (σ : ChainState n) :
    ∃ F hF σ₁, σ₁ = { σ with F := F, hF := hF } ∧
      ((F = σ.F ∧ hF = σ.hF) ∨ (F = σ.J ∧ hF = σ.hj ∧ σ.hF < σ.hj ∧ Q σ.fin)) ∧
      ((justifies Q σ₁ ∧ heightEvents Q δt σ = ChainState.advance
          { σ₁ with J := σ₁.Th, hj := σ₁.h, fin := ∅ }) ∨
        (¬ justifies Q σ₁ ∧ timesOut Q δt σ₁ ∧ heightEvents Q δt σ = ChainState.advance σ₁) ∨
        (¬ justifies Q σ₁ ∧ ¬ timesOut Q δt σ₁ ∧ heightEvents Q δt σ = σ₁)) := by
  obtain ⟨F, hF, he, hc⟩ := finalize_eq Q σ
  refine ⟨F, hF, _, rfl, hc, ?_⟩
  rw [heightEvents]
  rw [he]
  dsimp only
  split_ifs with h₁ h₂
  · exact Or.inl ⟨h₁, rfl⟩
  · exact Or.inr (Or.inl ⟨h₁, h₂, rfl⟩)
  · exact Or.inr (Or.inr ⟨h₁, h₂, rfl⟩)

end QuorumStep

end Consensus.Goldilocks.FG

end

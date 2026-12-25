module
public import ConsensusLean.ProtocolBlocks.Milestones.Statements.FGSafety
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Transition

public section

/-! # What holds in every chain state

The order of the heights, the pending pairs and the vote sets in every state that a chain of
blocks reaches, and which blocks of the chain the state names. -/

/-! ## Goldilocks FG: chain-state invariants (G0.2, G0.9)

The invariants of every chain state that a chain reaches (G0.2 (a), (d), (e) and
`Q_target ⊆ Q_prog`), by induction over the chain with one block at a time; then the facts
about one accepted block: the height step and entry constancy (G0.2 (b), (h), (i)) and
retention (G0.9). -/

namespace Consensus.Goldilocks.FG

namespace QuorumStep

variable (gp : FGParams)

/-- The invariants of `ChainInvariants` for one chain state. -/
structure Invariant (σ : ChainState gp.n) : Prop where
  one_le_h : 1 ≤ σ.h
  hF_le_hj : σ.hF ≤ σ.hj
  hj_lt_h : σ.hj < σ.h
  J_eq : σ.hj = 0 → σ.J = gp.genesis
  F_eq : σ.hF = 0 → σ.F = gp.genesis
  length_le : σ.pending.length ≤ FGParams.KW
  pairwise : σ.pending.Pairwise (fun p r => p.1 < r.1)
  mem_pending : ∀ p ∈ σ.pending, σ.hF < p.1 ∧ p.1 ≤ σ.hj
  getLast : σ.hF < σ.hj → σ.pending.getLast? = some (σ.hj, σ.J)
  target_subset : σ.target ⊆ σ.prog

private theorem getLast?_filter {l : List (Nat × Nat)} {x : Nat × Nat} {P : Nat × Nat → Bool}
    (h : l.getLast? = some x) (hx : P x) : (l.filter P).getLast? = some x := by
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 h
  simp [List.filter_append, hx]

private theorem good_finalize {σ : ChainState gp.n} (hG : Invariant gp σ) {F hF : Nat}
    (hc : (F = σ.F ∧ hF = σ.hF) ∨ (hF, F) ∈ σ.pending) :
    σ.hF ≤ hF ∧
      Invariant gp
        { σ with F := F, hF := hF, pending := σ.pending.filter (fun p => hF < p.1) } := by
  have hle : σ.hF ≤ hF ∧ hF ≤ σ.hj ∧ (hF = 0 → F = gp.genesis) := by
    rcases hc with ⟨rfl, rfl⟩ | hm
    · exact ⟨le_rfl, hG.hF_le_hj, hG.F_eq⟩
    · have := hG.mem_pending _ hm
      exact ⟨this.1.le, this.2, by omega⟩
  refine ⟨hle.1, hG.one_le_h, hle.2.1, hG.hj_lt_h, hG.J_eq, hle.2.2,
    (List.length_filter_le _ _).trans hG.length_le, hG.pairwise.filter _, ?_, ?_, hG.target_subset⟩
  · intro p hp
    simp only [List.mem_filter, decide_eq_true_eq] at hp
    exact ⟨hp.2, (hG.mem_pending p hp.1).2⟩
  · intro h
    dsimp only at h ⊢
    exact getLast?_filter (hG.getLast (by omega)) (by simpa using h)

/-- One accepted block: after counting, the finality step and the prune give `σ₁` (same
height, entry and justification; `h_F` does not decrease; the latest block is `B`), which then
justifies, times out or stays. -/
theorem step_cases (Q : Finset (Fin gp.n) → Prop) [DecidablePred Q]
    {σ σ' : ChainState gp.n} {B : FGBlock gp.n} (hG : Invariant gp σ)
    (h : heightEvents Q gp.δt
      { B.atts.foldl ChainState.processAtt { σ with s := B.slot } with
        L := B.root, chain := σ.chain ++ [B] } = σ') :
    ∃ σ₁ : ChainState gp.n, Invariant gp σ₁ ∧ σ.hF ≤ σ₁.hF ∧ σ₁.h = σ.h ∧ σ₁.Th = σ.Th ∧
      σ₁.J = σ.J ∧ σ₁.hj = σ.hj ∧ σ₁.L = B.root ∧ σ₁.chain = σ.chain ++ [B] ∧
      σ₁.pending = σ.pending.filter (fun p => σ₁.hF < p.1) ∧
      ((justifies Q σ₁ ∧ σ' = ChainState.advance
          { σ₁ with J := σ₁.Th, hj := σ₁.h,
                    pending := (σ₁.pending ++ [(σ₁.h, σ₁.Th)]).drop
                      ((σ₁.pending ++ [(σ₁.h, σ₁.Th)]).length - FGParams.KW),
                    fin := Function.update σ₁.fin σ₁.h ∅ }) ∨
        (¬ justifies Q σ₁ ∧ timesOut Q gp.δt σ₁ ∧ σ' = ChainState.advance σ₁) ∨
        (¬ justifies Q σ₁ ∧ ¬ timesOut Q gp.δt σ₁ ∧ σ' = σ₁)) := by
  subst σ'
  have hsub := ChainState.foldl_processAtt_target_subset { σ with s := B.slot } B.atts
    hG.target_subset
  obtain ⟨f, p, t, he⟩ := ChainState.foldl_processAtt_eq { σ with s := B.slot } B.atts
  rw [he] at hsub ⊢
  obtain ⟨F, hF, σ₁, rfl, hc, hcase⟩ := heightEvents_cases Q gp.δt
    { σ with s := B.slot, L := B.root, fin := f, prog := p, target := t, chain := σ.chain ++ [B] }
  have hG₀ : Invariant gp { σ with
      s := B.slot, L := B.root, fin := f, prog := p, target := t, chain := σ.chain ++ [B] } :=
    ⟨hG.one_le_h, hG.hF_le_hj, hG.hj_lt_h, hG.J_eq, hG.F_eq, hG.length_le, hG.pairwise,
      hG.mem_pending, hG.getLast, hsub⟩
  obtain ⟨hle, h₁⟩ := good_finalize gp hG₀ (hc.imp_right And.left)
  refine ⟨_, h₁, hle, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  rcases hcase with ⟨h1, he⟩ | ⟨h1, h2, he⟩ | ⟨h1, h2, he⟩
  · exact Or.inl ⟨h1, he⟩
  · exact Or.inr (Or.inl ⟨h1, h2, he⟩)
  · exact Or.inr (Or.inr ⟨h1, h2, he⟩)

theorem invariant_step (Q : Finset (Fin gp.n) → Prop) [DecidablePred Q]
    {σ σ' : ChainState gp.n} {B : FGBlock gp.n} (hG : Invariant gp σ)
    (h : heightEvents Q gp.δt
      { B.atts.foldl ChainState.processAtt { σ with s := B.slot } with
        L := B.root, chain := σ.chain ++ [B] } = σ') :
    Invariant gp σ' := by
  obtain ⟨σ₁, h₁, -, -, -, -, -, -, -, -, hcase⟩ := step_cases gp Q hG h
  have := h₁.one_le_h; have := h₁.hj_lt_h; have := h₁.hF_le_hj
  rcases hcase with ⟨-, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  · refine ⟨by simp [ChainState.advance], ?_, ?_, ?_, h₁.F_eq, ?_, ?_, ?_, ?_,
    by simp [ChainState.advance]⟩ <;>
      simp only [ChainState.advance]
    · omega
    · omega
    · omega
    · simp [FGParams.KW]
    · refine List.Pairwise.sublist (List.drop_sublist _ _) ?_
      refine List.pairwise_append.2 ⟨h₁.pairwise, by simp, fun p hp r hr => ?_⟩
      simp only [List.mem_singleton] at hr
      subst hr
      have := h₁.mem_pending p hp; omega
    · intro p hp
      rcases List.mem_append.1 (List.mem_of_mem_drop hp) with hp | hp
      · have := h₁.mem_pending p hp; omega
      · simp only [List.mem_singleton] at hp
        subst hp
        simp only; omega
    · intro _
      rw [List.getLast?_drop]
      simp [FGParams.KW]
  · exact ⟨by simp only [ChainState.advance]; omega, h₁.hF_le_hj,
      by simp only [ChainState.advance]; omega,
      h₁.J_eq, h₁.F_eq, h₁.length_le, h₁.pairwise, h₁.mem_pending, h₁.getLast,
      by simp [ChainState.advance]⟩
  · exact h₁

theorem invariant_init : Invariant gp (ChainState.init gp) :=
  ⟨le_rfl, le_rfl, Nat.one_pos, fun _ => rfl, fun _ => rfl,
    by simp [ChainState.init, FGParams.KW], List.Pairwise.nil,
    by simp [ChainState.init], by simp [ChainState.init], by simp [ChainState.init]⟩

end QuorumStep

namespace FGParams

variable (gp : FGParams)

private theorem step_cases {σ σ' : ChainState gp.n} {B : FGBlock gp.n}
    (hG : QuorumStep.Invariant gp σ) (h : gp.stateTransition σ B = some σ') :
    let Q := gp.quorum.On (σ.chain ++ [B])
    ∃ σ₁ : ChainState gp.n, QuorumStep.Invariant gp σ₁ ∧ σ.hF ≤ σ₁.hF ∧
      σ₁.h = σ.h ∧ σ₁.Th = σ.Th ∧ σ₁.J = σ.J ∧ σ₁.hj = σ.hj ∧ σ₁.L = B.root ∧
      σ₁.chain = σ.chain ++ [B] ∧ σ₁.pending = σ.pending.filter (fun p => σ₁.hF < p.1) ∧
      ((QuorumStep.justifies Q σ₁ ∧ σ' = ChainState.advance
          { σ₁ with J := σ₁.Th, hj := σ₁.h,
                    pending := (σ₁.pending ++ [(σ₁.h, σ₁.Th)]).drop
                      ((σ₁.pending ++ [(σ₁.h, σ₁.Th)]).length - KW),
                    fin := Function.update σ₁.fin σ₁.h ∅ }) ∨
        (¬ QuorumStep.justifies Q σ₁ ∧ QuorumStep.timesOut Q gp.δt σ₁ ∧
          σ' = ChainState.advance σ₁) ∨
        (¬ QuorumStep.justifies Q σ₁ ∧ ¬ QuorumStep.timesOut Q gp.δt σ₁ ∧ σ' = σ₁)) := by
  obtain ⟨-, he⟩ := gp.stateTransition_eq_some.mp h
  exact QuorumStep.step_cases gp _ hG he

private theorem good_step {σ σ' : ChainState gp.n} {B : FGBlock gp.n}
    (hG : QuorumStep.Invariant gp σ) (h : gp.stateTransition σ B = some σ') :
    QuorumStep.Invariant gp σ' := by
  obtain ⟨-, he⟩ := gp.stateTransition_eq_some.mp h
  exact QuorumStep.invariant_step gp _ hG he

private theorem good {c : List (FGBlock gp.n)} {σ : ChainState gp.n}
    (h : gp.chainState c = some σ) : QuorumStep.Invariant gp σ :=
  gp.chainState_induction (P := fun _ σ => QuorumStep.Invariant gp σ)
    (QuorumStep.invariant_init gp)
    (fun _ _ _ _ _ hG hB => gp.good_step hG hB) h

end FGParams

variable (gp : FGParams)

/-- **G0.2 (a), (c) part, (d), (e).** -/
theorem chain_invariants : ChainInvariants gp := fun _ _ h =>
  let hG := gp.good h
  ⟨hG.one_le_h, hG.hF_le_hj, hG.hj_lt_h, hG.J_eq, hG.F_eq, hG.length_le, hG.pairwise,
    hG.mem_pending, hG.getLast, hG.target_subset⟩

/-- **G0.2 (b), (h), (i).** -/
theorem height_step : HeightStep gp := by
  intro c σ σ' B hc h
  have hG := gp.good hc
  have hG' : QuorumStep.Invariant gp σ' := gp.good_step hG h
  obtain ⟨σ₁, h₁, hle, hh, hTh, hJ, hj, hL, -, -, hcase⟩ := gp.step_cases hG h
  have := hG.one_le_h; have := hG.hj_lt_h; have := h₁.hF_le_hj
  rcases hcase with ⟨-, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  · dsimp only [ChainState.advance, ChainState.previousHeightJustified] at hG' ⊢
    refine ⟨by omega, by omega, hle, by omega, fun _ => ⟨hL, by omega, fun _ => ?_⟩⟩
    exact ⟨by omega, hG'.getLast (by dsimp only; omega)⟩
  · dsimp only [ChainState.advance, ChainState.previousHeightJustified]
    refine ⟨by omega, by omega, hle, by omega, fun _ => ⟨hL, by omega, fun hb => by omega⟩⟩
  · exact ⟨Or.inl hh, hj.ge, hle, fun _ => ⟨hTh, hJ, hj⟩, by omega⟩

/-- **G0.9.** -/
theorem retention : Retention gp := by
  intro c σ σ' B hc h _ hh hlt
  have hG := gp.good hc
  obtain ⟨σ₁, -, hle, hh₁, -, -, hj, -, -, hp, hcase⟩ := gp.step_cases hG h
  rcases hcase with ⟨-, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  · simp only [ChainState.advance] at hh; omega
  · simp only [ChainState.advance] at hh; omega
  · rw [hp, List.mem_filter]
    exact ⟨List.mem_of_getLast? (hG.getLast (by omega)), by simpa [hj] using hlt⟩

end Consensus.Goldilocks.FG

/-! ## Goldilocks FG: the blocks a chain state names

On one chain (G0.2 (c), (h) without the entry blocks of `M₁`): an accepted block becomes the
state's latest block, at its slot; the entry, the justification and the finalization of a
chain's state are roots of the chain; and the entry of the current height is the last block of
a prefix whose state already has that height and entry. -/

namespace Consensus.Goldilocks.FG

namespace FGParams

variable (gp : FGParams)

/-- The height events keep the latest block and its slot; they keep the height and entry or
enter a new height with the latest block. The entry, justification, finalization and pending
pairs stay among the old entry, justification, finalization, latest block and pending pairs. -/
private theorem heightEvents_fields (Q : Finset (Fin gp.n) → Prop) [DecidablePred Q]
    (σ : ChainState gp.n) :
    let τ := QuorumStep.heightEvents Q gp.δt σ
    τ.L = σ.L ∧ τ.s = σ.s ∧ ((τ.h = σ.h ∧ τ.Th = σ.Th) ∨ τ.Th = σ.L) ∧
      ∀ R : Nat → Prop, R σ.Th → R σ.J → R σ.F → R σ.L → (∀ p ∈ σ.pending, R p.2) →
        R τ.Th ∧ R τ.J ∧ R τ.F ∧ ∀ p ∈ τ.pending, R p.2 := by
  obtain ⟨F, hF, σ₁, rfl, hc, hcase⟩ := QuorumStep.heightEvents_cases Q gp.δt σ
  have hF' : ∀ R : Nat → Prop, R σ.F → (∀ p ∈ σ.pending, R p.2) → R F := by
    intro R h1 h2
    rcases hc with ⟨rfl, -⟩ | ⟨hm, -⟩
    · exact h1
    · exact h2 _ hm
  have hp' : ∀ p ∈ σ.pending.filter (fun p => hF < p.1), p ∈ σ.pending :=
    fun p hp => List.mem_of_mem_filter hp
  rcases hcase with ⟨-, he⟩ | ⟨-, -, he⟩ | ⟨-, -, he⟩ <;> rw [he] <;>
    dsimp only [ChainState.advance]
  · refine ⟨rfl, rfl, Or.inr rfl, fun R hTh hJ hFR hL hp => ⟨hL, hTh, hF' R hFR hp, ?_⟩⟩
    intro q hq
    rcases List.mem_append.1 (List.mem_of_mem_drop hq) with hq | hq
    · exact hp q (hp' q hq)
    · simp only [List.mem_singleton] at hq
      subst hq
      exact hTh
  · exact ⟨rfl, rfl, Or.inr rfl, fun R hTh hJ hFR hL hp =>
      ⟨hL, hJ, hF' R hFR hp, fun q hq => hp q (hp' q hq)⟩⟩
  · exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩, fun R hTh hJ hFR hL hp =>
      ⟨hTh, hJ, hF' R hFR hp, fun q hq => hp q (hp' q hq)⟩⟩

/-- An accepted block's state: the counted state with the block as latest block at its slot,
through the height events. -/
private theorem stateTransition_fields {σ σ' : ChainState gp.n} {B : FGBlock gp.n}
    (h : gp.stateTransition σ B = some σ') :
    σ.s < B.slot ∧ ∃ σ₀ : ChainState gp.n, σ₀.L = B.root ∧ σ₀.s = B.slot ∧ σ₀.h = σ.h ∧
      σ₀.Th = σ.Th ∧ σ₀.J = σ.J ∧ σ₀.F = σ.F ∧ σ₀.pending = σ.pending ∧
      QuorumStep.heightEvents (gp.quorum.On (σ.chain ++ [B])) gp.δt σ₀ = σ' := by
  obtain ⟨⟨hs, -⟩, he⟩ := gp.stateTransition_eq_some.1 h
  obtain ⟨f, p, t, hf⟩ := ChainState.foldl_processAtt_eq { σ with s := B.slot } B.atts
  rw [hf] at he
  exact ⟨hs, { σ with s := B.slot, L := B.root, fin := f, prog := p, target := t,
                      chain := σ.chain ++ [B] }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, he⟩

/-- An accepted block is the latest block of its state, at its slot, above its parent's slot. -/
theorem stateTransition_L_s {σ σ' : ChainState gp.n} {B : FGBlock gp.n}
    (h : gp.stateTransition σ B = some σ') : σ'.L = B.root ∧ σ'.s = B.slot ∧ σ.s < B.slot := by
  obtain ⟨hs, σ₀, hL, hs₀, -, -, -, -, -, rfl⟩ := gp.stateTransition_fields h
  obtain ⟨h1, h2, -⟩ := gp.heightEvents_fields (gp.quorum.On (σ.chain ++ [B])) σ₀
  exact ⟨h1.trans hL, h2.trans hs₀, hs⟩

/-- The entry, justification, finalization, latest block and pending roots belong to the chain. -/
theorem mem_roots_of_chainState {c : List (FGBlock gp.n)} {σ : ChainState gp.n}
    (h : gp.chainState c = some σ) : σ.Th ∈ gp.roots c ∧ σ.J ∈ gp.roots c ∧
      σ.F ∈ gp.roots c ∧ σ.L ∈ gp.roots c ∧ ∀ p ∈ σ.pending, p.2 ∈ gp.roots c := by
  refine gp.chainState_induction (P := fun c σ => σ.Th ∈ gp.roots c ∧ σ.J ∈ gp.roots c ∧
    σ.F ∈ gp.roots c ∧ σ.L ∈ gp.roots c ∧ ∀ p ∈ σ.pending, p.2 ∈ gp.roots c)
    (by simp [ChainState.init, roots]) (fun c σ B σ' _ ih hB => ?_) h
  obtain ⟨hTh, hJ, hF, hL, hp⟩ := ih
  have lift : ∀ r ∈ gp.roots c, r ∈ gp.roots (c ++ [B]) := fun r hr => by
    simp only [roots, List.map_append, List.map_cons, List.map_nil, List.mem_cons,
      List.mem_append] at hr ⊢
    tauto
  have hB' : B.root ∈ gp.roots (c ++ [B]) := by simp [roots]
  obtain ⟨-, σ₀, hL₀, -, -, hTh₀, hJ₀, hF₀, hp₀, rfl⟩ := gp.stateTransition_fields hB
  obtain ⟨hL', -, -, hR⟩ := gp.heightEvents_fields (gp.quorum.On (σ.chain ++ [B])) σ₀
  obtain ⟨h1, h2, h3, h4⟩ := hR (· ∈ gp.roots (c ++ [B])) (hTh₀ ▸ lift _ hTh) (hJ₀ ▸ lift _ hJ)
    (hF₀ ▸ lift _ hF) (hL₀ ▸ hB') (hp₀ ▸ fun p hq => lift _ (hp p hq))
  exact ⟨h1, h2, h3, hL' ▸ hL₀ ▸ hB', h4⟩

/-- A chain state's justification belongs to the chain. -/
theorem mem_roots_of_chainState_J {c : List (FGBlock gp.n)} {σ : ChainState gp.n}
    (h : gp.chainState c = some σ) : σ.J ∈ gp.roots c := by
  obtain ⟨-, hJ, -⟩ := gp.mem_roots_of_chainState h
  exact hJ

/-- A chain state's finalization belongs to the chain. -/
theorem mem_roots_of_chainState_F {c : List (FGBlock gp.n)} {σ : ChainState gp.n}
    (h : gp.chainState c = some σ) : σ.F ∈ gp.roots c := by
  obtain ⟨-, -, hF, -⟩ := gp.mem_roots_of_chainState h
  exact hF

/-- The entry of a chain's height is the last root of a prefix whose state has the same height
and entry. -/
theorem exists_entry_prefix {c : List (FGBlock gp.n)} {σ : ChainState gp.n}
    (h : gp.chainState c = some σ) :
    ∃ c', c' <+: c ∧ ∃ σ', gp.chainState c' = some σ' ∧ σ'.h = σ.h ∧ σ'.Th = σ.Th ∧
      (gp.roots c').getLast? = some σ.Th := by
  refine gp.chainState_induction (P := fun c σ => ∃ c', c' <+: c ∧ ∃ σ',
    gp.chainState c' = some σ' ∧ σ'.h = σ.h ∧ σ'.Th = σ.Th ∧ (gp.roots c').getLast? = some σ.Th)
    ⟨[], List.prefix_rfl, _, gp.chainState_nil, rfl, rfl, by simp [roots, ChainState.init]⟩
    (fun c σ B σ' hc ih hB => ?_) h
  obtain ⟨-, σ₀, hL₀, -, hh₀, hTh₀, -, -, -, he⟩ := gp.stateTransition_fields hB
  obtain ⟨-, -, hcase, -⟩ := gp.heightEvents_fields (gp.quorum.On (σ.chain ++ [B])) σ₀
  rw [he] at hcase
  rcases hcase with ⟨hh, hTh⟩ | hTh
  · obtain ⟨c', hpre, σ'', h1, h2, h3, h4⟩ := ih
    exact ⟨c', hpre.trans (List.prefix_append _ _), σ'', h1, h2.trans (hh.trans hh₀).symm,
      h3.trans (hTh.trans hTh₀).symm, h4.trans (by rw [hTh, hTh₀])⟩
  · refine ⟨c ++ [B], List.prefix_rfl, σ', by rw [gp.chainState_append, hc]; exact hB, rfl, rfl,
      ?_⟩
    simp only [roots, hTh, hL₀, List.map_append, List.map_cons, List.map_nil, ← List.cons_append,
      List.getLast?_concat]

end FGParams

end Consensus.Goldilocks.FG

end

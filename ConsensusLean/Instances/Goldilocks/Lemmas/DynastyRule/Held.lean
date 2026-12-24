module
public import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Conflict
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Certificates
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Handlers

public section

/-! # The dynasty facts on the chains of held blocks

Blocks that honest nodes hold lie in one coherent set (their roots collide nowhere). This gives the
hypotheses of the chain facts for the chains that two stores record. -/

namespace Consensus.Goldilocks.DynastyRule
open FG TableRule ProtocolBlocks Consensus.Goldilocks.Store

variable {P : Params} {ACP : Type} {acp₀ : ACP} {st st₁ st₂ : Store P ACP}

/-- The chain of a held block with a parent ends with the block. -/
theorem held_snoc (hr : st.Reachable acp₀) {B : NodeBlock P ACP} (hB : B ∈ st.tree)
    (hne : B ≠ P.genesisBlock acp₀) :
    ∃ A ∈ st.tree, B.parent = some A.root ∧
      (st.σ B.root).chain = (st.σ A.root).chain ++ [B.fgView] := by
  obtain ⟨-, -, -, hanc⟩ := accepted_tree P ACP acp₀ _ hr
  rcases (hanc B hB).cases_tail with h | ⟨A, -, hA, -, hp⟩
  · exact absurd h hne
  · exact ⟨A, hA, hp, held_chain_step hr hA hB hp⟩

/-- The chain of a held ancestor is a prefix. -/
theorem held_anc_prefix (hr : st.Reachable acp₀) {A B : NodeBlock P ACP} (h : st.Anc A B) :
    (st.σ A.root).chain <+: (st.σ B.root).chain := by
  induction h with
  | refl => exact List.prefix_rfl
  | tail _ h ih =>
    rw [held_chain_step hr h.1 h.2.1 h.2.2]
    exact ih.trans (List.prefix_append _ _)

private theorem no_genesis (hr : st.Reachable acp₀) {X : NodeBlock P ACP} (hX : X ∈ st.tree) :
    ∀ B ∈ (st.σ X.root).chain, B.root ≠ P.genesisRoot := by
  intro B hB he
  obtain ⟨p, q, hpq⟩ := List.append_of_mem hB
  obtain ⟨A, -, C, hC, hp, rfl, -⟩ := held_prefix hr hX (d := p) (D := B) ⟨q, by rw [hpq]; simp⟩
  obtain ⟨-, hcoh, hg, -⟩ := accepted_tree P ACP acp₀ _ hr
  obtain rfl : C = P.genesisBlock acp₀ := hcoh.1 hC hg he
  cases hp

/-- **Held chains are unforked**: one root names one block with one history. -/
theorem held_unforked (h₁ : st₁.Reachable acp₀) (h₂ : st₂.Reachable acp₀)
    {U : Set (NodeBlock P ACP)} (hU : Set.InjOn Block.root U) (s₁ : st₁.tree ⊆ U)
    (s₂ : st₂.tree ⊆ U) {X Y : NodeBlock P ACP} (hX : X ∈ st₁.tree) (hY : Y ∈ st₂.tree) :
    Unforked P.fg.genesis (st₁.σ X.root).chain (st₂.σ Y.root).chain := by
  rw [unforked_iff]
  refine ⟨fun B hB => (List.mem_append.mp hB).elim (no_genesis h₁ hX B) (no_genesis h₂ hY B), ?_⟩
  -- each prefix is the chain of a held block, in one of the two stores
  have held : ∀ {p : List (FGBlock P.n)} {B : FGBlock P.n},
      (p ++ [B] <+: (st₁.σ X.root).chain ∨ p ++ [B] <+: (st₂.σ Y.root).chain) →
      ∃ st : Store P ACP, (st = st₁ ∨ st = st₂) ∧ ∃ A ∈ st.tree, ∃ C ∈ st.tree,
        C.parent = some A.root ∧ C.fgView = B ∧ (st.σ A.root).chain = p := by
    rintro p B (h | h)
    · obtain ⟨A, hA, C, hC, h1, h2, -, h3⟩ := held_prefix h₁ hX h
      exact ⟨st₁, Or.inl rfl, A, hA, C, hC, h1, h2, h3⟩
    · obtain ⟨A, hA, C, hC, h1, h2, -, h3⟩ := held_prefix h₂ hY h
      exact ⟨st₂, Or.inr rfl, A, hA, C, hC, h1, h2, h3⟩
  intro p B p' B' hp hp' hroot
  obtain ⟨s, hs, A, hA, C, hC, c1, rfl, rfl⟩ := held hp
  obtain ⟨s', hs', A', hA', C', hC', c1', rfl, rfl⟩ := held hp'
  have R : ∀ {t : Store P ACP}, t = st₁ ∨ t = st₂ → t.Reachable acp₀ ∧ t.tree ⊆ U := by
    rintro t (rfl | rfl); exacts [⟨h₁, s₁⟩, ⟨h₂, s₂⟩]
  obtain rfl : C = C' := hU ((R hs).2 hC) ((R hs').2 hC') hroot
  obtain rfl : A = A' := hU ((R hs).2 hA) ((R hs').2 hA')
    (Option.some.inj (c1.symm.trans c1'))
  exact ⟨congrArg ChainState.chain (σ_eq_of_mem (R hs).1 (R hs').1 hU (R hs).2 (R hs').2 hA hA'),
    rfl⟩

/-- The run of a held block's chain has the state that the store records. -/
theorem held_run (hQ : P.fg.quorum = quorum P.fg) (hr : st.Reachable acp₀) {B : NodeBlock P ACP}
    (hB : B ∈ st.tree) : ∃ p, run P.fg (st.σ B.root).chain = some p ∧ p.1 = st.σ B.root := by
  have h := (held_certified hr hB).1
  have h2 : ∀ Q, Q = quorum P.fg → ({ P.fg with quorum := Q } : FGParams).chainState
      (st.σ B.root).chain = (run P.fg (st.σ B.root).chain).map (·.1) := by
    rintro _ rfl; exact chainState_eq P.fg (st.σ B.root).chain
  exact Option.map_eq_some_iff.mp ((h2 _ hQ).symm.trans h)

/-- **A store accepts only blocks on top of its finalized chain.** -/
theorem store_extends_final (hr : st.Reachable acp₀) {B : NodeBlock P ACP} {st' : Store P ACP}
    (h : st.onBlock B = some st') :
    ∃ A ∈ st.tree, B.parent = some A.root ∧ (st.σ st.F.root).chain <+: (st.σ A.root).chain := by
  have hF := (cache_invariants P ACP acp₀ _ hr).1
  obtain ⟨-, hcoh, -, hanc⟩ := accepted_tree P ACP acp₀ _ hr
  obtain ⟨pr, σ', hn, hs, hp, -, -, -, -⟩ := onBlock_fields h
  obtain ⟨A, hA⟩ := Option.isSome_iff_exists.1 hs
  have hAr := hr.blocks_root hA
  have hAt : A ∈ st.tree := by change _ = _; rw [hAr, hA]
  have hFB : Goldilocks.Anc (insert B st.tree) st.F B := by
    by_contra hc
    unfold Store.onBlock at h
    rw [hp] at h
    simp only [hc, not_false_eq_true, or_true, ↓reduceIte] at h
    cases h
  have hBn : B ∉ st.tree := fun hB => by
    rw [show st.blocks B.root = some B from hB] at hn; cases hn
  rcases hFB.cases_tail with e | ⟨C, hFC, hC, -, hpC⟩
  · exact absurd (e ▸ hF) hBn
  have hCr : C.root = pr := Option.some.inj (hpC.symm.trans hp)
  have hCt : C ∈ st.tree := by
    rcases Set.mem_insert_iff.mp hC with rfl | hC
    · exfalso
      rw [hCr] at hn
      rw [hA] at hn; cases hn
    · exact hC
  obtain rfl : C = A := hcoh.1 hCt hAt (hCr.trans hAr.symm)
  refine ⟨C, hAt, hpC, held_anc_prefix hr ?_⟩
  -- the path from `F` to `C` does not use `B`
  have path : ∀ {X}, Goldilocks.Anc (insert B st.tree) st.F X → X ∈ st.tree → st.Anc st.F X := by
    intro X hX
    induction hX with
    | refl => exact fun _ => .refl
    | @tail Y X hY hYX ih =>
      intro hXt
      obtain ⟨hYm, -, hpX⟩ := hYX
      rcases (hanc X hXt).cases_tail with e | ⟨Z, -, hZ, -, hpZ⟩
      · rw [e] at hpX; cases hpX
      have hYt : Y ∈ st.tree := by
        rcases Set.mem_insert_iff.mp hYm with rfl | hYm
        · exfalso
          have : Z.root = Y.root := Option.some.inj (hpZ.symm.trans hpX)
          rw [← this, show st.blocks Z.root = some Z from hZ] at hn; cases hn
        · exact hYm
      exact (ih hYt).tail ⟨hYt, hXt, hpX⟩
  exact path hFC hCt

/-- The finalized chain of a store, and a held chain that finalizes its tip. -/
private theorem finalized (hr : st.Reachable acp₀) : ∃ B ∈ st.tree,
    (st.σ B.root).F = st.F.root ∧ (st.σ st.F.root).chain <+: (st.σ B.root).chain ∧
      (st.σ B.root).hF ≤ (st.σ st.F.root).h := by
  obtain ⟨hF, -, -, -, -, -, B, hB, hBF⟩ := cache_invariants P ACP acp₀ _ hr
  obtain ⟨-, hcoh, -, -⟩ := accepted_tree P ACP acp₀ _ hr
  obtain ⟨-, ⟨X, hX, hXr, hXB⟩, -⟩ := entry_state_of_source P ACP acp₀ _ hr B hB
  obtain rfl : X = st.F := hcoh.1 hX hF (hXr.trans hBF)
  refine ⟨B, hB, hBF, held_anc_prefix hr hXB, ?_⟩
  rcases Nat.eq_zero_or_pos (st.σ B.root).hF with h0 | h0
  · omega
  · obtain ⟨d, D, S, hd, ⟨σ, σ', hσ, -, -, hh, hT, -⟩, -⟩ :=
      (held_certified hr hB).2.final_justified h0
    obtain ⟨A, hA, -, -, -, -, -, hAc⟩ := held_prefix hr hB hd
    obtain rfl := Option.some.inj (hσ.symm.trans (hAc ▸ (held_certified hr hA).1))
    obtain ⟨⟨Z, hZ, hZr, -, hZh, -⟩, -⟩ := entry_state_of_source P ACP acp₀ _ hr A hA
    obtain rfl : Z = st.F := hcoh.1 hZ hF (hZr.trans (hT.trans hBF))
    rw [hZh, hh]

/-- **Conflicting finalized chains of two stores share a table**, and a third of its weight signed a
slashable pair that lies in blocks the two stores hold. -/
theorem held_conflict (hQ : P.fg.quorum = quorum P.fg) (h₁ : st₁.Reachable acp₀)
    (h₂ : st₂.Reachable acp₀) {U : Set (NodeBlock P ACP)} (hU : Set.InjOn Block.root U)
    (s₁ : st₁.tree ⊆ U) (s₂ : st₂.tree ⊆ U)
    (hn : ¬ Consensus.Compatible (st₁.σ st₁.F.root).chain (st₂.σ st₂.F.root).chain) :
    ∃ H E c₁ b c₂ d₁ e d₂ p q, (st₁.σ st₁.F.root).chain = c₁ ++ b :: c₂ ∧
      (st₂.σ st₂.F.root).chain = d₁ ++ e :: d₂ ∧
      run P.fg c₁ = some p ∧ run P.fg d₁ = some q ∧ ¬ c₁ ++ [b] <+: (st₂.σ st₂.F.root).chain ∧
      ¬ d₁ ++ [e] <+: (st₁.σ st₁.F.root).chain ∧ Tested p b ∧ Tested q e ∧
      (∃ T ∈ p.2.installed, T.requests = H) ∧ (∃ T ∈ q.2.installed, T.requests = H) ∧
      0 < total (Valset.weightsOf P.n H) ∧
      total (Valset.weightsOf P.n H) ≤ 3 * mass (Valset.weightsOf P.n H) E ∧
      ∀ v ∈ E, ∃ x, (∃ Y ∈ st₁.tree, x ∈ Y.fgPayload) ∧
        ∃ y, (∃ Y ∈ st₂.tree, y ∈ Y.fgPayload) ∧ x.val = v ∧ slashable x y := by
  obtain ⟨B₁, hB₁, f₁, p₁, j₁⟩ := finalized h₁
  obtain ⟨B₂, hB₂, f₂, p₂, j₂⟩ := finalized h₂
  have F₁ := (cache_invariants P ACP acp₀ _ h₁).1
  have F₂ := (cache_invariants P ACP acp₀ _ h₂).1
  obtain ⟨s, hs, es⟩ := held_run hQ h₁ hB₁
  obtain ⟨t, ht, et⟩ := held_run hQ h₂ hB₂
  obtain ⟨l, hl, el⟩ := held_run hQ h₁ F₁
  obtain ⟨r, hr, er⟩ := held_run hQ h₂ F₂
  have latest' : ∀ {st : Store P ACP} {l : ChainState P.n × Tables}, st.Reachable acp₀ →
      st.F ∈ st.tree → run P.fg (st.σ st.F.root).chain = some l →
      (st.σ st.F.root).chain ≠ [] → st.F.root = l.1.L := by
    intro st l h hF hl hne
    have hg : st.F ≠ P.genesisBlock acp₀ := by
      intro e
      apply hne
      rw [e]
      change (st.σ P.genesisRoot).chain = []
      rw [h.σ_genesis]; rfl
    obtain ⟨A, -, -, hA⟩ := held_snoc h hF hg
    rw [hA] at hl
    exact (latest P.fg hl).symm
  have n₁ : (st₁.σ st₁.F.root).chain ≠ [] := fun h => hn (Or.inl (h ▸ List.nil_prefix))
  have n₂ : (st₂.σ st₂.F.root).chain ≠ [] := fun h => hn (Or.inr (h ▸ List.nil_prefix))
  obtain ⟨H, E, c₁, b, c₂, d₁, e, d₂, p, q, a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4⟩ :=
    conflict_shares P.fg hs ht hl hr p₁ p₂ (held_unforked h₁ h₂ hU s₁ s₂ hB₁ hB₂)
      ((congrArg (·.F) es).trans (f₁.trans (latest' h₁ F₁ hl n₁)))
      ((congrArg (·.F) et).trans (f₂.trans (latest' h₂ F₂ hr n₂)))
      (by rw [es, el]; exact j₁) (by rw [et, er]; exact j₂) hn
  refine ⟨H, E, c₁, b, c₂, d₁, e, d₂, p, q, a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3,
    fun v hv => ?_⟩
  obtain ⟨x, hx, y, hy, hxv, hxy⟩ := b4 v hv
  obtain ⟨Y, hY, -, hxY⟩ := held_chainAtts h₁ hB₁ hx
  obtain ⟨Z, hZ, -, hyZ⟩ := held_chainAtts h₂ hB₂ hy
  exact ⟨x, ⟨Y, hY, hxY⟩, y, ⟨Z, hZ, hyZ⟩, hxv, hxy⟩

end Consensus.Goldilocks.DynastyRule
end

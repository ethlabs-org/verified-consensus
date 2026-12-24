module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Trace

public section

/-! # What a handler changes in the store

Which fields of a node's store accepting a block, adding a vote and updating finality write. -/

/-! ## Goldilocks FG store: what the handlers write

`fg_on_attestation` (and so `addAtts`) writes only the pool; `update_finality` writes `h_max`,
the justification cache and the finalized tip, each under its test; `fg_on_block` accepts a
block only after its tests and its state transition, and then adds the block and its state. -/

namespace Consensus.Goldilocks.Store

variable {P : Params} {ACP : Type}

/-- Stores with the same block table have the same tree. -/
theorem tree_congr {st st' : Store P ACP} (h : st'.blocks = st.blocks) : st'.tree = st.tree := by
  unfold tree
  rw [h]

theorem onAttestation_eq (st : Store P ACP) (a : FG.Att P.n) :
    ∃ atts, st.onAttestation a = { st with atts := atts } := by
  unfold onAttestation
  split_ifs
  · exact ⟨st.atts, rfl⟩
  · exact ⟨_, rfl⟩

theorem addAtts_eq (st : Store P ACP) (l : List (FG.Att P.n)) :
    ∃ atts, st.addAtts l = { st with atts := atts } := by
  induction l generalizing st with
  | nil => exact ⟨st.atts, rfl⟩
  | cons a l ih =>
    obtain ⟨atts, he⟩ := st.onAttestation_eq a
    obtain ⟨atts', he'⟩ := ih (st.onAttestation a)
    refine ⟨atts', ?_⟩
    rw [addAtts, List.foldl_cons, ← addAtts, he', he]

open Classical in
theorem updateFinality_spec (st : Store P ACP) (σ : FG.ChainState P.n) :
    (st.updateFinality σ).blocks = st.blocks ∧ (st.updateFinality σ).σ = st.σ ∧
      (st.updateFinality σ).atts = st.atts ∧ (st.updateFinality σ).hmax = max st.hmax σ.h ∧
      (((st.updateFinality σ).J = st.J ∧ (st.updateFinality σ).hj = st.hj) ∨
        (st.blocks σ.J = some (st.updateFinality σ).J ∧ (st.updateFinality σ).hj = σ.hj ∧
          st.Anc st.F (st.updateFinality σ).J ∧
          LexLt (st.hj, st.J.root) (σ.hj, σ.J))) ∧
      ((st.updateFinality σ).F = st.F ∨
        (st.blocks σ.F = some (st.updateFinality σ).F ∧ st.Anc st.F (st.updateFinality σ).F ∧
          st.F ≠ (st.updateFinality σ).F ∧
          st.Anc (st.updateFinality σ).F (st.updateFinality σ).J)) := by
  unfold updateFinality
  dsimp only
  rcases hJ : st.blocks σ.J with _ | X
  · dsimp only
    rcases hF : st.blocks σ.F with _ | Y
    · exact ⟨rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩, Or.inl rfl⟩
    · dsimp only
      split_ifs with hFc
      · exact ⟨rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, hFc.1, hFc.2.1, hFc.2.2.1⟩⟩
      · exact ⟨rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩, Or.inl rfl⟩
  · dsimp only
    by_cases hJc : ({ st with hmax := max st.hmax σ.h } : Store P ACP).Anc st.F X ∧
        LexLt (st.hj, st.J.root) (σ.hj, σ.J)
    · simp only [eq_true hJc, ite_true]
      rcases hF : st.blocks σ.F with _ | Y
      · exact ⟨rfl, rfl, rfl, rfl, Or.inr ⟨rfl, rfl, hJc.1, hJc.2⟩, Or.inl rfl⟩
      · dsimp only
        split_ifs with hFc
        · exact ⟨rfl, rfl, rfl, rfl, Or.inr ⟨rfl, rfl, hJc.1, hJc.2⟩,
            Or.inr ⟨rfl, hFc.1, hFc.2.1, hFc.2.2.1⟩⟩
        · exact ⟨rfl, rfl, rfl, rfl, Or.inr ⟨rfl, rfl, hJc.1, hJc.2⟩, Or.inl rfl⟩
    · simp only [eq_false hJc, ite_false]
      rcases hF : st.blocks σ.F with _ | Y
      · exact ⟨rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩, Or.inl rfl⟩
      · dsimp only
        split_ifs with hFc
        · exact ⟨rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, hFc.1, hFc.2.1, hFc.2.2.1⟩⟩
        · exact ⟨rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩, Or.inl rfl⟩

theorem onBlock_eq_some {st st' : Store P ACP} {B : NodeBlock P ACP}
    (h : st.onBlock B = some st') :
    ∃ pr, ∃ σ' : FG.ChainState P.n, B.parent = some pr ∧ st.blocks B.root = none ∧
      (st.blocks pr).isSome ∧
      Goldilocks.Anc (insert B st.tree) st.F B ∧
      P.fg.stateTransition (st.σ pr) B.fgView = some σ' ∧
      st' = (updateFinality { st with blocks := Function.update st.blocks B.root (some B),
                                      σ := Function.update st.σ B.root σ' } σ').addAtts
                B.fgPayload := by
  unfold onBlock at h
  split at h
  · cases h
  rename_i pr hpr
  split_ifs at h with hc
  split at h
  · cases h
  rename_i σ' hσ'
  simp only [not_or, not_not, Bool.not_eq_true, Option.isSome_eq_false_iff,
    Option.isNone_iff_eq_none] at hc
  exact ⟨pr, σ', hpr, hc.1, Option.isSome_iff_ne_none.2 hc.2.1, hc.2.2, hσ',
    (Option.some.inj h).symm⟩

/-- A successful source transition also succeeds at a receiver with the same parent
state, provided its own new-root, held-parent and finalized-ancestry guards hold.
Establishing those guards at a historical receipt is a separate obligation. -/
theorem onBlock_transfer {src src' dst : Store P ACP} {B : NodeBlock P ACP} {pr : Nat}
    (hsrc : src.onBlock B = some src') (hparent : B.parent = some pr)
    (hnew : dst.blocks B.root = none) (hheld : (dst.blocks pr).isSome)
    (hstate : dst.σ pr = src.σ pr)
    (hanc : Goldilocks.Anc (insert B dst.tree) dst.F B) :
    ∃ dst', dst.onBlock B = some dst' := by
  obtain ⟨root, σ', hp, _, _, _, hσ, _⟩ := onBlock_eq_some hsrc
  have heq : root = pr := Option.some.inj (hp.symm.trans hparent)
  subst root
  have htransition : P.fg.stateTransition (dst.σ pr) B.fgView = some σ' := by
    rw [hstate]
    exact hσ
  obtain ⟨parent, hparentHeld⟩ := Option.isSome_iff_exists.mp hheld
  unfold onBlock
  simp only [hparent, hnew, hparentHeld, Option.isSome_none, Option.isNone_some,
    Bool.false_eq_true, hanc, not_true_eq_false, or_self, ↓reduceIte, htransition]
  exact ⟨_, rfl⟩

end Consensus.Goldilocks.Store

/-! ## `update_finality` never lowers the justified height -/

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

theorem updateFinality_hj_le {P : Goldilocks.Params} {ACP : Type}
    (st : Store P ACP) (σ : FG.ChainState P.n) : st.hj ≤ (st.updateFinality σ).hj := by
  rcases (Store.updateFinality_spec st σ).2.2.2.2.1 with h | ⟨_, he, _, hlex⟩
  · exact le_of_eq h.2.symm
  · rw [he]
    rcases hlex with h | h
    · exact h.le
    · exact le_of_eq h.1

end Consensus.ProtocolBlocks

namespace Consensus.Goldilocks.Store

variable {P : Params} {ACP : Type} {acp₀ : ACP} {H : Set (Fin P.n)} {U : Set (NodeBlock P ACP)}
  {tr : FGTrace P ACP}

/-- `fg_on_attestation` writes only the pool, adding at most its attestation. -/
theorem onAttestation_fields (st : Store P ACP) (b : FG.Att P.n) :
    (st.onAttestation b).blocks = st.blocks ∧ (st.onAttestation b).σ = st.σ ∧
      ∀ a ∈ (st.onAttestation b).atts, a ∈ st.atts ∨ a = b := by
  unfold onAttestation
  split_ifs
  · exact ⟨rfl, rfl, fun a ha => Or.inl ha⟩
  · exact ⟨rfl, rfl, fun a ha => by simpa using ha⟩

/-- `addAtts` writes only the pool, adding at most the attestations of its list. -/
theorem addAtts_fields (st : Store P ACP) (l : List (FG.Att P.n)) :
    (st.addAtts l).blocks = st.blocks ∧ (st.addAtts l).σ = st.σ ∧
      ∀ a ∈ (st.addAtts l).atts, a ∈ st.atts ∨ a ∈ l := by
  induction l generalizing st with
  | nil => exact ⟨rfl, rfl, fun a h => Or.inl h⟩
  | cons b l ih =>
    obtain ⟨h1, h2, h3⟩ := onAttestation_fields st b
    obtain ⟨h1', h2', h3'⟩ := ih (st.onAttestation b)
    refine ⟨h1'.trans h1, h2'.trans h2, fun a ha => ?_⟩
    rcases h3' a ha with ha | ha
    · rcases h3 a ha with ha | rfl
      · exact Or.inl ha
      · exact Or.inr List.mem_cons_self
    · exact Or.inr (List.mem_cons_of_mem _ ha)

/-- An accepted block: its tests, its state transition, and the blocks, states and pool it
writes. -/
theorem onBlock_fieldsWith {law : OnBlockLaw P ACP} {st st' : Store P ACP}
    {B : NodeBlock P ACP} (h : law.accept st B st') :
    ∃ (pr : Nat) (σ' : FG.ChainState P.n), st.blocks B.root = none ∧ (st.blocks pr).isSome ∧
      B.parent = some pr ∧ law.transition st pr B σ' ∧
      st'.blocks = Function.update st.blocks B.root (some B) ∧
      st'.σ = Function.update st.σ B.root σ' ∧ ∀ a ∈ st'.atts, a ∈ st.atts ∨ a ∈ B.fgPayload := by
  obtain ⟨pr, σ', hp, hn, hs, -, ht, rfl⟩ := law.accept_shape _ _ _ h
  let st₁ : Store P ACP :=
    { st with blocks := Function.update st.blocks B.root (some B),
              σ := Function.update st.σ B.root σ' }
  obtain ⟨hb, hσ, ha, -⟩ := updateFinality_spec st₁ σ'
  obtain ⟨h1, h2, h3⟩ := addAtts_fields (updateFinality st₁ σ') B.fgPayload
  refine ⟨pr, σ', hn, hs, hp, ht, h1.trans hb, h2.trans hσ, fun a h => ?_⟩
  rw [ha] at h3
  exact h3 a h

/-- The stock handler specializes the structural block fields. -/
theorem onBlock_fields {st st' : Store P ACP} {B : NodeBlock P ACP}
    (h : st.onBlock B = some st') :
    ∃ (pr : Nat) (σ' : FG.ChainState P.n), st.blocks B.root = none ∧ (st.blocks pr).isSome ∧
      B.parent = some pr ∧
      P.fg.stateTransition (st.σ pr) B.fgView = some σ' ∧
      st'.blocks = Function.update st.blocks B.root (some B) ∧
      st'.σ = Function.update st.σ B.root σ' ∧ ∀ a ∈ st'.atts, a ∈ st.atts ∨ a ∈ B.fgPayload := by
  obtain ⟨pr, σ', hp, hn, hs, -, ht, rfl⟩ := onBlock_eq_some h
  let st₁ : Store P ACP :=
    { st with blocks := Function.update st.blocks B.root (some B),
              σ := Function.update st.σ B.root σ' }
  obtain ⟨hb, hσ, ha, -⟩ := updateFinality_spec st₁ σ'
  obtain ⟨h1, h2, h3⟩ := addAtts_fields (updateFinality st₁ σ') B.fgPayload
  refine ⟨pr, σ', hn, hs, hp, ht, h1.trans hb, h2.trans hσ, fun a h => ?_⟩
  rw [ha] at h3
  exact h3 a h

end Consensus.Goldilocks.Store

end

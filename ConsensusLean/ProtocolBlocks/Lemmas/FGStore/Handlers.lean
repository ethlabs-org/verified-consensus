module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers

public section

/-! # Goldilocks FG store: what the handlers write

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

theorem updateFinality_kept (st : Store P ACP) (σ : FG.ChainState P.n) :
    (st.updateFinality σ).kept = st.kept ∧ (st.updateFinality σ).keptσ = st.keptσ := by
  unfold updateFinality
  dsimp only
  split <;> (try split_ifs) <;> split <;> (try split_ifs) <;> exact ⟨rfl, rfl⟩

theorem onBlock_eq_some {st st' : Store P ACP} {B : NodeBlock P ACP}
    (h : st.onBlock B = some st') :
    ∃ pr, ∃ σ' : FG.ChainState P.n, B.parent = some pr ∧ st.blocks B.root = none ∧
      (st.blocks pr).isSome ∧
      Goldilocks.Anc (insert B st.tree) st.F B ∧
      P.fg.stateTransition (st.σ pr) B.fgView = some σ' ∧
      st' = (updateFinality { st with blocks := Function.update st.blocks B.root (some B),
                                      σ := Function.update st.σ B.root σ',
                                      kept := Function.update st.kept B.root (some B),
                                      keptσ := Function.update st.keptσ B.root σ' } σ').addAtts
                B.fgPayload := by
  unfold onBlock at h
  split at h
  · cases h
  rename_i pr hpr
  split_ifs at h with hc
  split at h
  · cases h
  rename_i σ' hσ'
  simp only [not_or, not_not, not_exists, not_and, Bool.not_eq_true, Option.isSome_eq_false_iff,
    Option.isNone_iff_eq_none] at hc
  exact ⟨pr, σ', hpr, hc.1, Option.isSome_iff_ne_none.2 hc.2.1, hc.2.2.1, hσ',
    (Option.some.inj h).symm⟩

/-- The `K` tests that an accepting `fg_on_block` passed: the root is new to `K`, the parent is
kept, and every root that the gate names is kept. -/
theorem onBlock_kept_guards {st st' : Store P ACP} {B : NodeBlock P ACP} {pr : Nat}
    (h : st.onBlock B = some st') (hp : B.parent = some pr) :
    st.kept B.root = none ∧ (st.kept pr).isSome ∧
      ∀ w ∈ gated (st.σ pr) B.fgView, (st.kept w).isSome := by
  unfold onBlock at h
  rw [hp] at h
  dsimp only at h
  split_ifs at h with hc
  simp only [not_or, not_not, not_exists, not_and, Bool.not_eq_true, Option.isSome_eq_false_iff,
    Option.isNone_iff_eq_none] at hc
  exact ⟨hc.2.2.2.1, Option.isSome_iff_ne_none.2 hc.2.2.2.2.1,
    fun w hw => Option.isSome_iff_ne_none.2 (hc.2.2.2.2.2 w hw)⟩

/-- What an accepting `fg_on_block` writes to `K` and `keptσ`. -/
theorem onBlock_kept {st st' : Store P ACP} {B : NodeBlock P ACP} (h : st.onBlock B = some st') :
    st'.kept = Function.update st.kept B.root (some B) ∧
      st'.keptσ = Function.update st.keptσ B.root (st'.σ B.root) := by
  obtain ⟨pr, σ', -, -, -, -, -, rfl⟩ := onBlock_eq_some h
  obtain ⟨atts, he⟩ := addAtts_eq (updateFinality { st with
    blocks := Function.update st.blocks B.root (some B), σ := Function.update st.σ B.root σ',
    kept := Function.update st.kept B.root (some B),
    keptσ := Function.update st.keptσ B.root σ' } σ') B.fgPayload
  rw [he]
  obtain ⟨-, hσ, -⟩ := updateFinality_spec { st with
    blocks := Function.update st.blocks B.root (some B), σ := Function.update st.σ B.root σ',
    kept := Function.update st.kept B.root (some B),
    keptσ := Function.update st.keptσ B.root σ' } σ'
  refine ⟨(updateFinality_kept _ _).1, ?_⟩
  change (updateFinality _ σ').keptσ = Function.update st.keptσ B.root
    ((updateFinality _ σ').σ B.root)
  rw [(updateFinality_kept _ _).2, hσ]
  change Function.update st.keptσ B.root σ' =
    Function.update st.keptσ B.root (Function.update st.σ B.root σ' B.root)
  rw [Function.update_self]

/-- A `K` admission. -/
theorem keep_eq_some {st st' : Store P ACP} {B : NodeBlock P ACP} (h : st.keep B = some st') :
    ∃ pr, ∃ σ' : FG.ChainState P.n, B.parent = some pr ∧ st.kept B.root = none ∧
      (st.kept pr).isSome ∧ (∀ w ∈ gated (st.keptσ pr) B.fgView, (st.kept w).isSome) ∧
      P.fg.stateTransition (st.keptσ pr) B.fgView = some σ' ∧
      st' = { st with kept := Function.update st.kept B.root (some B),
                      keptσ := Function.update st.keptσ B.root σ' } := by
  unfold keep at h
  split at h
  · cases h
  rename_i pr hpr
  split_ifs at h with hc
  split at h
  · cases h
  rename_i σ' hσ'
  simp only [not_or, not_exists, not_and, Bool.not_eq_true, Option.isSome_eq_false_iff,
    Option.isNone_iff_eq_none] at hc
  exact ⟨pr, σ', hpr, hc.1, Option.isSome_iff_ne_none.2 hc.2.1,
    fun w hw => Option.isSome_iff_ne_none.2 (hc.2.2 w hw), hσ', (Option.some.inj h).symm⟩

/-- A `K` admission writes only `K` and `Σ.σ`. -/
theorem keep_fields {st st' : Store P ACP} {B : NodeBlock P ACP} (h : st.keep B = some st') :
    st'.blocks = st.blocks ∧ st'.F = st.F ∧ st'.J = st.J ∧ st'.hj = st.hj ∧
      st'.hmax = st.hmax ∧ st'.atts = st.atts ∧ st'.σ = st.σ := by
  obtain ⟨-, -, -, -, -, -, -, rfl⟩ := keep_eq_some h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A `K` admission succeeds when its tests pass and the transition from the kept parent's
state succeeds. -/
theorem keep_isSome_of_guards {st : Store P ACP} {B : NodeBlock P ACP} {pr : Nat}
    {σ' : FG.ChainState P.n} (hparent : B.parent = some pr) (hknew : st.kept B.root = none)
    (hkheld : (st.kept pr).isSome) (hgate : ∀ w ∈ gated (st.keptσ pr) B.fgView, (st.kept w).isSome)
    (hσ : P.fg.stateTransition (st.keptσ pr) B.fgView = some σ') : (st.keep B).isSome := by
  obtain ⟨kp, hkp⟩ := Option.isSome_iff_exists.mp hkheld
  have hg : ¬ ∃ w ∈ gated (st.keptσ pr) B.fgView, (st.kept w).isNone := by
    rintro ⟨w, hw, hn⟩
    rw [Option.isNone_iff_eq_none] at hn
    have := hgate w hw
    rw [hn] at this
    cases this
  unfold keep
  simp only [hparent, hknew, hkp, Option.isSome_none, Option.isNone_some, Bool.false_eq_true,
    hg, or_self, ↓reduceIte, hσ]
  rfl

/-- `K` with a block added under a root new to `K`. -/
theorem keptSet_update {st st' : Store P ACP} {B : NodeBlock P ACP}
    (hnew : st.kept B.root = none)
    (hk : st'.kept = Function.update st.kept B.root (some B)) :
    st'.keptSet = insert B st.keptSet := by
  ext Y
  change st'.kept Y.root = some Y ↔ Y = B ∨ st.kept Y.root = some Y
  rw [hk, Function.update_apply]
  split_ifs with hY
  · refine ⟨fun e => Or.inl (Option.some.inj e).symm, ?_⟩
    rintro (rfl | e)
    · rfl
    · rw [hY, hnew] at e
      cases e
  · refine ⟨Or.inr, ?_⟩
    rintro (rfl | e)
    · exact absurd rfl hY
    · exact e

/-- An accepting `fg_on_block` adds its block to `K`. -/
theorem onBlock_keptSet {st st' : Store P ACP} {B : NodeBlock P ACP}
    (h : st.onBlock B = some st') : st'.keptSet = insert B st.keptSet := by
  obtain ⟨pr, -, hp, -, -, -, -, -⟩ := onBlock_eq_some h
  exact keptSet_update (onBlock_kept_guards h hp).1 (onBlock_kept h).1

/-- A `K` admission adds its block to `K`. -/
theorem keep_keptSet {st st' : Store P ACP} {B : NodeBlock P ACP}
    (h : st.keep B = some st') : st'.keptSet = insert B st.keptSet := by
  obtain ⟨-, -, -, hnew, -, -, -, rfl⟩ := keep_eq_some h
  exact keptSet_update hnew rfl

/-- `fg_on_attestation` leaves `K`. -/
theorem onAttestation_keptSet (st : Store P ACP) (a : FG.Att P.n) :
    (st.onAttestation a).keptSet = st.keptSet := by
  obtain ⟨atts, he⟩ := st.onAttestation_eq a
  rw [he]
  rfl

/-- The initial `K` is genesis. -/
theorem mem_init_keptSet {acp₀ : ACP} {B : NodeBlock P ACP} :
    B ∈ (init (P := P) acp₀).keptSet ↔ B = P.genesisBlock acp₀ := by
  change (if B.root = P.genesisRoot then some (P.genesisBlock acp₀) else none) = some B ↔ _
  split_ifs with h
  · exact ⟨fun e => (Option.some.inj e).symm, fun e => e ▸ rfl⟩
  · exact ⟨fun e => (nomatch e), fun e => absurd (by rw [e]; rfl) h⟩

/-- A `K` admission is the old state with new `K` and `keptσ`. -/
theorem keep_eq_with {st st' : Store P ACP} {B : NodeBlock P ACP} (h : st.keep B = some st') :
    st' = { st with kept := st'.kept, keptσ := st'.keptσ } := by
  obtain ⟨-, -, -, -, -, -, -, rfl⟩ := keep_eq_some h
  rfl

/-- The frame reads neither `K` nor `keptσ`. -/
theorem toFrame_kept (st : Store P ACP) (k : Nat → Option (NodeBlock P ACP))
    (kσ : Nat → FG.ChainState P.n) : ({ st with kept := k, keptσ := kσ } : Store P ACP).toFrame =
      st.toFrame := by
  rfl

/-- The store after an `fg_on_block` that does not accept: the `K` admission, if any. It writes
only `K` and `keptSigma`. -/
theorem keep_getD_fields (st : Store P ACP) (B : NodeBlock P ACP) :
    ((st.keep B).getD st).blocks = st.blocks ∧ ((st.keep B).getD st).F = st.F ∧
      ((st.keep B).getD st).J = st.J ∧ ((st.keep B).getD st).hj = st.hj ∧
      ((st.keep B).getD st).hmax = st.hmax ∧ ((st.keep B).getD st).atts = st.atts ∧
      ((st.keep B).getD st).σ = st.σ := by
  cases h : st.keep B with
  | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | some st' => exact keep_fields h

theorem keep_getD_tree (st : Store P ACP) (B : NodeBlock P ACP) :
    ((st.keep B).getD st).tree = st.tree :=
  tree_congr (keep_getD_fields st B).1

/-- The frame after an `fg_on_block` that does not accept is the frame before. -/
theorem toFrame_keep_getD (st : Store P ACP) (B : NodeBlock P ACP) :
    ((st.keep B).getD st).toFrame = st.toFrame := by
  cases h : st.keep B with
  | none => rfl
  | some st' =>
    change st'.toFrame = _
    rw [keep_eq_with h, toFrame_kept]

/-- A `K` admission leaves `Σ.T` unchanged. -/
theorem keep_tree {st st' : Store P ACP} {B : NodeBlock P ACP} (h : st.keep B = some st') :
    st'.tree = st.tree :=
  tree_congr (keep_fields h).1

theorem mem_gated {n : Nat} {σ : FG.ChainState n} {B : FG.FGBlock n} {w : Nat} :
    w ∈ gated σ B ↔ ∃ a ∈ B.atts, a.timeout = true ∧ a.h = σ.h ∧ a.T = w := by
  unfold gated
  simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨a, ⟨ha, ht, hh⟩, rfl⟩
    exact ⟨a, ha, ht, hh, rfl⟩
  · rintro ⟨a, ha, ht, hh, rfl⟩
    exact ⟨a, ⟨ha, ht, hh⟩, rfl⟩

/-- Under today's chain rules the gate names only the parent state's entry: a block that the
transition accepts names, in each timeout at its parent state's height, that state's entry. -/
theorem gated_eq_Th_of_stateTransition {σ σ' : FG.ChainState P.n} {B : FG.FGBlock P.n}
    (h : P.fg.stateTransition σ B = some σ') {w : Nat} (hw : w ∈ gated σ B) : w = σ.Th := by
  obtain ⟨a, ha, -, hh, rfl⟩ := mem_gated.1 hw
  unfold FG.FGParams.stateTransition at h
  split_ifs at h with hc
  rcases (hc.2 a ha).2 with ⟨-, hT⟩ | ⟨_, _, _, _, hlt⟩
  · exact hT
  · omega

/-- `fg_on_block` accepts when every test passes. -/
theorem onBlock_isSome_of_guards {st : Store P ACP} {B : NodeBlock P ACP} {pr : Nat}
    {σ' : FG.ChainState P.n} (hparent : B.parent = some pr)
    (hnew : st.blocks B.root = none) (hheld : (st.blocks pr).isSome)
    (hanc : Goldilocks.Anc (insert B st.tree) st.F B)
    (hknew : st.kept B.root = none) (hkheld : (st.kept pr).isSome)
    (hgate : ∀ w ∈ gated (st.σ pr) B.fgView, (st.kept w).isSome)
    (hσ : P.fg.stateTransition (st.σ pr) B.fgView = some σ') :
    (st.onBlock B).isSome := by
  obtain ⟨parent, hparentHeld⟩ := Option.isSome_iff_exists.mp hheld
  obtain ⟨kp, hkp⟩ := Option.isSome_iff_exists.mp hkheld
  have hg : ¬ ∃ w ∈ gated (st.σ pr) B.fgView, (st.kept w).isNone := by
    rintro ⟨w, hw, hn⟩
    rw [Option.isNone_iff_eq_none] at hn
    have := hgate w hw
    rw [hn] at this
    cases this
  unfold onBlock
  simp only [hparent, hnew, hparentHeld, hknew, hkp, Option.isSome_none, Option.isNone_some,
    Bool.false_eq_true, hanc, not_true_eq_false, hg, or_self, ↓reduceIte, hσ]
  rfl

/-- A successful source transition also succeeds at a receiver with the same parent
state, provided its own new-root, held-parent and finalized-ancestry guards hold, and its `K`
guards (new root, kept parent, kept gated roots). Establishing those guards at a historical
receipt is a separate obligation. -/
theorem onBlock_transfer {src src' dst : Store P ACP} {B : NodeBlock P ACP} {pr : Nat}
    (hsrc : src.onBlock B = some src') (hparent : B.parent = some pr)
    (hnew : dst.blocks B.root = none) (hheld : (dst.blocks pr).isSome)
    (hstate : dst.σ pr = src.σ pr)
    (hanc : Goldilocks.Anc (insert B dst.tree) dst.F B)
    (hknew : dst.kept B.root = none) (hkheld : (dst.kept pr).isSome)
    (hgate : ∀ w ∈ gated (dst.σ pr) B.fgView, (dst.kept w).isSome) :
    ∃ dst', dst.onBlock B = some dst' := by
  obtain ⟨root, σ', hp, _, _, _, hσ, _⟩ := onBlock_eq_some hsrc
  have heq : root = pr := Option.some.inj (hp.symm.trans hparent)
  subst root
  exact Option.isSome_iff_exists.1 (onBlock_isSome_of_guards hparent hnew hheld hanc hknew hkheld
    hgate (hstate ▸ hσ))

end Consensus.Goldilocks.Store

end

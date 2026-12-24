module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers
public import ConsensusLean.Instances.Goldilocks.Spec.Common.Attestation
public import ConsensusLean.Instances.Goldilocks.Spec.Common.Block
public import ConsensusLean.Instances.Goldilocks.Spec.FG.State
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Store.Sigma
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Certificates
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Steps

public section

/-! # The stored justification

The justification that a store keeps is a held entry, lies below the maximal height, and is the
highest one that the store could take. -/

/-! ## The justification that a reachable store caches

`Σ.J` is genesis or its own entry at height `h_j` (`J_self_entry`), and `h_j < h_max`. -/

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

section

open Consensus.Goldilocks.Store

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}

/-- The cached justification is genesis at height zero, or its own entry at the cached height. -/
theorem J_self_entry (hr : st.Reachable acp₀) :
    (st.J = P.genesisBlock acp₀ ∧ st.hj = 0) ∨
      ((st.σ st.J.root).h = st.hj ∧ (st.σ st.J.root).Th = st.J.root) := by
  obtain ⟨-, hJ, -, ⟨W, hW, hWJ, hWj⟩, -⟩ := cache_invariants _ _ _ _ hr
  obtain ⟨E, hE, hEr, -, hcase⟩ := J_entry_hj _ _ hr hW
  obtain rfl : E = st.J := (accepted_tree _ _ _ _ hr).2.1.1 hE hJ (hEr.trans hWJ)
  rw [hWj] at hcase
  exact hcase

end

section

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}

/-- `h_j < h_max` in a reachable store. -/
theorem hj_lt_hmax_of_reachable {st : Store P ACP} (hR : st.Reachable acp₀) :
    st.hj < st.hmax := by
  obtain ⟨-, -, -, ⟨Bj, hBj, -, hBjhj⟩, hge, -, -⟩ := Goldilocks.Store.cache_invariants _ _ _ _ hR
  obtain ⟨c, -, -, -, hc⟩ := Goldilocks.Store.chain_state_of_chain P ACP acp₀ _ hR Bj hBj
  exact hBjhj ▸ ((FG.chain_invariants P.fg _ _ hc).2.2.1).trans_le (hge Bj hBj)

end

end Consensus.ProtocolBlocks

/-! The store-level `h_j` bounds of held blocks (`hj_lt_h`, `J_entry_of_reachable`, `J_height_le`),
and how the justification moves along ancestry (`J_hj_of_anc`, `J_hj_eq_of_anc`). -/

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

section

section

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}

/-- The state of a held block is above its justification: `h_j < h`. -/
theorem hj_lt_h (hr : st.Reachable acp₀) {B : NodeBlock P ACP} (hB : B ∈ st.tree) :
    (st.σ B.root).hj < (st.σ B.root).h := by
  obtain ⟨c, -, -, -, hc⟩ := Goldilocks.Store.chain_state_of_chain P ACP acp₀ _ hr B hB
  exact (FG.chain_invariants P.fg _ _ hc).2.2.1

/-- **The justification along ancestry**: a held descendant has the same justification, or one at
least as high as the ancestor's height. -/
theorem J_hj_of_anc (hr : st.Reachable acp₀) {A W : NodeBlock P ACP} (h : st.Anc A W) :
    ((st.σ W.root).J = (st.σ A.root).J ∧ (st.σ W.root).hj = (st.σ A.root).hj) ∨
      (st.σ A.root).h ≤ (st.σ W.root).hj := by
  induction h with
  | refl => exact Or.inl ⟨rfl, rfl⟩
  | tail hAW' hp ih =>
    obtain ⟨-, -, -, hst⟩ := hr.step_σ hp.2.1 hp.2.2
    have hle := Goldilocks.Healing.h_le_of_store_anc hr hAW'
    have hjh := hj_lt_h hr hp.1
    rcases (Store.step_fields hst).2 with ⟨e2, e1⟩ | ⟨-, e1⟩
    · exact ih.imp (fun f => ⟨e2.trans f.1, e1.trans f.2⟩) fun f => by omega
    · exact Or.inr (by omega)

/-- **Along ancestry at one height, `J` and `h_j` stay.** -/
theorem J_hj_eq_of_anc (hr : st.Reachable acp₀) {A W : NodeBlock P ACP} (h : st.Anc A W)
    (hh : (st.σ W.root).h = (st.σ A.root).h) :
    (st.σ W.root).J = (st.σ A.root).J ∧ (st.σ W.root).hj = (st.σ A.root).hj := by
  rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨_, -, hp⟩
  · exact ⟨rfl, rfl⟩
  · have := hj_lt_h hr hp.2.1
    exact (J_hj_of_anc hr h).resolve_right (by omega)

/-- The justification of a held block's state names a held ancestor: genesis, or the entry of
the justified height. -/
theorem J_entry_of_reachable (hr : st.Reachable acp₀) {W : NodeBlock P ACP} (hW : W ∈ st.tree) :
    ∃ E ∈ st.tree, E.root = (st.σ W.root).J ∧ st.Anc E W ∧ (E = P.genesisBlock acp₀ ∨
      ((st.σ E.root).h = (st.σ W.root).hj ∧ (st.σ E.root).Th = E.root)) := by
  obtain ⟨E, hE, hEr, hEW, hcase⟩ := Goldilocks.Store.J_entry_hj P ACP hr hW
  exact ⟨E, hE, hEr, hEW, hcase.imp And.left id⟩

/-- The block named by a justification has at least its recorded height, including genesis. -/
theorem J_height_le (hr : st.Reachable acp₀) {W J : NodeBlock P ACP}
    (hW : W ∈ st.tree) (hJ : J ∈ st.tree) (hJr : J.root = (st.σ W.root).J) :
    (st.σ W.root).hj ≤ (st.σ J.root).h := by
  obtain ⟨E, hE, hEr, -, hcase⟩ := Goldilocks.Store.J_entry_hj P ACP hr hW
  obtain rfl : E = J := (Goldilocks.Store.accepted_tree P ACP acp₀ _ hr).2.1.1
    hE hJ (hEr.trans hJr.symm)
  rcases hcase with ⟨-, hh⟩ | ⟨hh, -⟩
  · rw [hh]; exact Nat.zero_le _
  · exact hh.ge

end

end

end Consensus.ProtocolBlocks

/-! ## Goldilocks Obligations: the finality pair of an entry state (the fin-pair link)

The premise `hsig` of `window_justifies_of_lock` asks that each honest target attestation for
`(h, T)` carries, as its finality pair, `(σ.h_j, σ.J)` of every held honest state `σ` with
`σ.T_h = T` that has its previous height justified with that pair pending. The attestation from
`awake_signs_target` carries `Λ.finality_pair(σe)` of the entry state `σe = σ[T]`. These agree
exactly when the record permits `(σ.h_j, σ.J)`:

* `J_hj_eq_of_anc` (Healing/FG/Quorum): along ancestry at one height, `J` and `h_j` stay.
  `pending` is not constant within a height (the prune of `finalize` drops pairs), but
  `finality_pair` at an entry whose previous height is justified does not read it.
* `entry_J_hj`: the entry block of a held block has the same `h`, `T_h`, `J`, `h_j`. -/

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

/-- **The entry block of a held block** has its height, entry, `J` and `h_j`. -/
theorem entry_J_hj {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}
    (hr : st.Reachable acp₀) {W : NodeBlock P ACP} (hW : W ∈ st.tree) :
    ∃ E ∈ st.tree, E.root = (st.σ W.root).Th ∧ st.Anc E W ∧
      (st.σ E.root).h = (st.σ W.root).h ∧ (st.σ E.root).Th = (st.σ W.root).Th ∧
      (st.σ E.root).J = (st.σ W.root).J ∧ (st.σ E.root).hj = (st.σ W.root).hj := by
  obtain ⟨⟨E, hE, hEr, hEW, hEh, hET⟩, -⟩ := Store.entry_state_of_source _ _ _ _ hr _ hW
  obtain ⟨hJ, hj⟩ := J_hj_eq_of_anc hr hEW hEh.symm
  exact ⟨E, hE, hEr, hEW, hEh, hET, hJ.symm, hj.symm⟩

end Consensus.ProtocolBlocks

/-! ## The cached justification is maximal

No held state whose justification extends `Σ.F` has a justified height above `Σ.h_j` (`JMax`), in
every reachable store (`jMax_of_reachable`). -/

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

open Goldilocks.Healing (h_le_of_store_anc Th_eq_of_anc)

section Stores

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}

/-- **The justification cache is maximal**: `Σ.h_j` is at least the justified height of every
held state whose justification is a held block extending `Σ.F` (`update_finality` takes the
lex-greatest such justification, and `Σ.F` only moves up). -/
def JMax (st : Store P ACP) : Prop :=
  ∀ B ∈ st.tree, ∀ X ∈ st.tree, X.root = (st.σ B.root).J → st.Anc st.F X →
    (st.σ B.root).hj ≤ st.hj

theorem jMax_iff (st : Store P ACP) : JMax st ↔ ∀ B ∈ st.tree, ∀ X ∈ st.tree,
    X.root = (st.σ B.root).J → st.Anc st.F X → (st.σ B.root).hj ≤ st.hj := Iff.rfl

open Classical in
/-- `update_finality` reaches the justified height of a state whose justification is held and
extends `Σ.F`. If that height already fits under the cache, monotonicity suffices. -/
private theorem hj_updateFinality (st : Store P ACP) (σ : FG.ChainState P.n) :
    ∀ X ∈ st.tree, X.root = σ.J → st.Anc st.F X → σ.hj ≤ (st.updateFinality σ).hj := by
  intro X hX hXr hFX
  by_cases hle : σ.hj ≤ st.hj
  · exact hle.trans (updateFinality_hj_le st σ)
  change st.blocks X.root = some X at hX
  rw [hXr] at hX
  have htake : ({ st with hmax := max st.hmax σ.h } : Store P ACP).Anc st.F X ∧
      Store.LexLt (st.hj, st.J.root) (σ.hj, σ.J) := ⟨hFX, Or.inl (Nat.lt_of_not_ge hle)⟩
  unfold Store.updateFinality
  dsimp only
  simp only [hX]
  simp only [eq_true htake, ite_true]
  split <;> (first | exact le_rfl | split_ifs <;> exact le_rfl)

/-- Ancestry in a tree with a new block, ending in an old block, is ancestry in the old tree
(the old tree is closed under parents). -/
private theorem anc_of_anc_insert {st : Store P ACP} (hr : st.Reachable acp₀)
    {B : NodeBlock P ACP} (hn : st.blocks B.root = none) {A X : NodeBlock P ACP}
    (h : Goldilocks.Anc (insert B st.tree) A X) (hX : X ∈ st.tree) : st.Anc A X := by
  induction h with
  | refl => exact .refl
  | tail _ hYX ih =>
    obtain ⟨Z, hZ, hZr, -⟩ := Store.Reachable.step_σ hr hX hYX.2.2
    rcases hYX.1 with rfl | hY
    · change st.blocks Z.root = some Z at hZ
      rw [hZr, hn] at hZ
      cases hZ
    · exact (ih hY).tail ⟨hY, hX, hYX.2.2⟩

private theorem jMax_init : JMax (Store.init (P := P) acp₀) := by
  intro B _ _ _ _ _
  change (FG.ChainState.init P.fg).hj ≤ 0
  rfl

private theorem jMax_congr {st st' : Store P ACP} (hb : st'.blocks = st.blocks)
    (hσ : st'.σ = st.σ) (hF : st'.F = st.F) (hj : st'.hj = st.hj) (h : JMax st) : JMax st' := by
  have ht : st'.tree = st.tree := by
    ext Y
    change st'.blocks Y.root = some Y ↔ st.blocks Y.root = some Y
    rw [hb]
  intro B hB X hX hXr hFX
  simp only [Store.Anc, ht] at hB hX hFX
  rw [hσ] at hXr ⊢
  rw [hj]
  exact h B hB X hX hXr (hF ▸ hFX)

private theorem jMax_updateFinality {st : Store P ACP} (hr : st.Reachable acp₀) (hJ : JMax st)
    {B : NodeBlock P ACP} {σ' : FG.ChainState P.n} (hn : st.blocks B.root = none)
    (st₁ : Store P ACP) (hb₁ : st₁.blocks = Function.update st.blocks B.root (some B))
    (hσ₁ : st₁.σ = Function.update st.σ B.root σ') (hFe : st₁.F = st.F) (hj₁ : st₁.hj = st.hj) :
    JMax (st₁.updateFinality σ') := by
  obtain ⟨hb, hσ, -, -, -, hF⟩ := Store.updateFinality_spec st₁ σ'
  have hmem : ∀ Y, Y ∈ st₁.tree ↔ Y = B ∨ Y ∈ st.tree := by
    intro Y
    change st₁.blocks Y.root = some Y ↔ Y = B ∨ st.blocks Y.root = some Y
    rw [hb₁, Function.update_apply]
    split_ifs with hY
    · refine ⟨fun e => Or.inl (Option.some.inj e).symm, ?_⟩
      rintro (rfl | e)
      · rfl
      · rw [hY, hn] at e
        cases e
    · refine ⟨Or.inr, ?_⟩
      rintro (rfl | e)
      · exact absurd rfl hY
      · exact e
  have htree : st₁.tree = insert B st.tree := Set.ext fun Y => hmem Y
  have ht : (st₁.updateFinality σ').tree = st₁.tree := by
    ext Y
    change (st₁.updateFinality σ').blocks Y.root = some Y ↔ st₁.blocks Y.root = some Y
    rw [hb]
  intro B₀ hB₀ X hX hXr hFX
  simp only [Store.Anc, ht] at hB₀ hX hFX
  rw [hσ] at hXr ⊢
  have hF₁ : st₁.Anc st.F X := by
    rcases hF with h | ⟨-, h, -, -⟩
    · rwa [h, hFe] at hFX
    · exact (hFe ▸ h).trans hFX
  rcases (hmem B₀).1 hB₀ with rfl | hB₀s
  · have : st₁.σ B₀.root = σ' := by rw [hσ₁]; exact Function.update_self _ _ _
    rw [this] at hXr ⊢
    exact hj_updateFinality st₁ σ' X hX hXr (hFe ▸ hF₁)
  · have hne : B₀.root ≠ B.root := fun e => by
      change st.blocks B₀.root = some B₀ at hB₀s
      rw [e, hn] at hB₀s
      cases hB₀s
    have hσ₀ : st₁.σ B₀.root = st.σ B₀.root := by rw [hσ₁]; exact Function.update_of_ne hne _ _
    rw [hσ₀] at hXr ⊢
    obtain ⟨-, -, ⟨X', hX', hX'r, -⟩⟩ :=
      Goldilocks.Store.entry_state_of_source P ACP acp₀ _ hr B₀ hB₀s
    have hXs : X ∈ st.tree := by
      rcases (hmem X).1 hX with rfl | h
      · change st.blocks X'.root = some X' at hX'
        rw [hX'r, ← hXr, hn] at hX'
        cases hX'
      · exact h
    have hF₀ : st.Anc st.F X := anc_of_anc_insert hr hn (htree ▸ hF₁) hXs
    exact (hJ B₀ hB₀s X hXs hXr hF₀).trans (hj₁ ▸ updateFinality_hj_le st₁ σ')

private theorem jMax_step {st st' : Store P ACP} (hr : st.Reachable acp₀) (hJ : JMax st)
    (hs : Store.Step st st') : JMax st' := by
  rcases hs with ⟨B, hB⟩ | ⟨a, rfl⟩
  · obtain ⟨pr, σ', -, hn, -, -, -, rfl⟩ := Store.onBlock_eq_some hB
    obtain ⟨atts, he⟩ := Store.addAtts_eq (Store.updateFinality
      { st with blocks := Function.update st.blocks B.root (some B),
                σ := Function.update st.σ B.root σ' } σ') B.fgPayload
    rw [he]
    exact jMax_congr rfl rfl rfl rfl (jMax_updateFinality hr hJ hn _ rfl rfl rfl rfl)
  · obtain ⟨atts, he⟩ := Store.onAttestation_eq st a
    rw [he]
    exact jMax_congr rfl rfl rfl rfl hJ

/-- **`JMax` holds at every reachable FG state.** -/
theorem jMax_of_reachable {st : Store P ACP} (hr : st.Reachable acp₀) : JMax st := by
  induction hr with
  | refl => exact jMax_init
  | tail hr hs ih => exact jMax_step hr ih hs

end Stores

end Consensus.ProtocolBlocks

end

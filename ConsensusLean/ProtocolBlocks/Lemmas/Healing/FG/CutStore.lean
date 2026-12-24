module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.HeldCertificates
public import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Transition
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.StepBits
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Live

/-! # Chain states and entries in a reachable store

Which states a reachable store gives to genesis and to unheld roots, that a held block has one
state, the entry that a signed attestation names, and the slot of an entry along a held chain. -/

public section

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks
open Goldilocks.Healing (stateTransition_bits h_le_of_store_anc)
open Goldilocks.Healing.Store (createAtt_eq)

section

open FG

/-! ## A reachable store -/

section

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}

private theorem mem_tree_update {st' : Store P ACP} {B Y : NodeBlock P ACP}
    (hb : st'.blocks = Function.update st.blocks B.root (some B)) :
    Y ∈ st'.tree ↔ Y = B ∨ (Y.root ≠ B.root ∧ Y ∈ st.tree) := by
  change st'.blocks Y.root = some Y ↔ _
  rw [hb, Function.update_apply]
  split_ifs with h
  · exact ⟨fun e => Or.inl (Option.some.inj e).symm, fun e => by
      rcases e with rfl | ⟨h', -⟩
      · rfl
      · exact absurd h h'⟩
  · exact ⟨fun e => Or.inr ⟨h, e⟩, fun e => by
      rcases e with rfl | ⟨-, e⟩
      · exact absurd rfl h
      · exact e⟩

/-- An unheld root has the initial chain state. -/
theorem σ_of_blocks_none (hr : st.Reachable acp₀) {r : Nat} (hn : st.blocks r = none) :
    st.σ r = ChainState.init P.fg := by
  induction hr generalizing r with
  | refl => rfl
  | tail _ hs ih =>
    rcases hs with ⟨B, hB⟩ | ⟨a, rfl⟩
    · obtain ⟨-, σ', -, -, -, -, hb, hσ, -⟩ := Goldilocks.Store.onBlock_fields hB
      have hne : r ≠ B.root := fun e => by simp [hb, e] at hn
      rw [hb, Function.update_of_ne hne] at hn
      rw [hσ, Function.update_of_ne hne]
      exact ih hn
    · obtain ⟨h1, h2, -⟩ := Goldilocks.Store.onAttestation_fields _ a
      rw [h1] at hn
      rw [h2]
      exact ih hn

/-- Genesis is held. -/
theorem genesis_mem (hr : st.Reachable acp₀) : P.genesisBlock acp₀ ∈ st.tree :=
  (Goldilocks.Store.accepted_tree P ACP acp₀ st hr).2.2.1

/-- A report from a held source preserves its entry ancestor, self-entry and
source-height witnesses, not only the height pair that is signed. -/
theorem entry_of_createAtt (hr : st.Reachable acp₀) {Λ Λ' : FG.Record} {v : Fin P.n}
    {src : NodeBlock P ACP} {a : Att P.n} (hsrc : src ∈ st.tree)
    (h : Λ.createAtt v (st.σ (st.σ src.root).Th) = some (a, Λ')) :
    ∃ E ∈ st.tree, E.root = a.T ∧ st.Anc E src ∧
      (st.σ src.root).Th = E.root ∧ (st.σ E.root).Th = E.root ∧
      (st.σ E.root).h = (st.σ src.root).h ∧ (st.σ src.root).h = a.h := by
  obtain ⟨hh, hT⟩ := createAtt_eq h
  obtain ⟨⟨E, hE, hEr, hEC, hEh, hET⟩, _⟩ :=
    Goldilocks.Store.entry_state_of_source P ACP acp₀ st hr src hsrc
  refine ⟨E, hE, ?_, hEC, hEr.symm, hET.trans hEr.symm, hEh, ?_⟩
  · rw [hT, ← hEr, hET]
    exact hEr
  · rw [hh, ← hEr, hEh]

/-- **The height pair that `fg_attest` signs names a held block**: its root is the pair's
`T` and its state has the pair's height. -/
theorem exists_entry_of_createAtt (hr : st.Reachable acp₀) {Λ Λ' : FG.Record} {v : Fin P.n}
    {src : NodeBlock P ACP} {a : Att P.n}
    (h : Λ.createAtt v (st.σ (st.σ src.root).Th) = some (a, Λ')) :
    ∃ E ∈ st.tree, E.root = a.T ∧ (st.σ E.root).h = a.h := by
  obtain ⟨hh, hT⟩ := createAtt_eq h
  rcases hs : st.blocks src.root with _ | X
  · have hg : (st.σ src.root).Th = P.genesisRoot := by rw [σ_of_blocks_none hr hs]; rfl
    rw [hg, Store.Reachable.σ_genesis hr] at hh hT
    refine ⟨_, genesis_mem hr, ?_, ?_⟩
    · rw [hT]; rfl
    · rw [hh]; exact congrArg ChainState.h (Store.Reachable.σ_genesis hr)
  · have hXr : X.root = src.root := Goldilocks.Store.Reachable.blocks_root hr hs
    have hX : X ∈ st.tree := by change st.blocks X.root = some X; rw [hXr]; exact hs
    obtain ⟨⟨E, hE, hEr, -, hEh, hET⟩, -⟩ :=
      Goldilocks.Store.entry_state_of_source P ACP acp₀ st hr X hX
    rw [hXr] at hEr hEh hET
    refine ⟨E, hE, ?_, ?_⟩
    · rw [hT, ← hEr, hET]
      exact hEr
    · rw [hh, ← hEr]

/-- **One state per block across stores**: two reachable stores whose trees lie in a set with
injective roots give a block they both hold the same state. -/
theorem σ_eq_of_mem {st₁ st₂ : Store P ACP} (hr₁ : st₁.Reachable acp₀) (hr₂ : st₂.Reachable acp₀)
    {U : Set (NodeBlock P ACP)} (hU : Set.InjOn Block.root U) (h₁ : st₁.tree ⊆ U)
    (h₂ : st₂.tree ⊆ U) {B : NodeBlock P ACP} (hB₁ : B ∈ st₁.tree) (hB₂ : B ∈ st₂.tree) :
    st₁.σ B.root = st₂.σ B.root := by
  have hg := (Goldilocks.Store.accepted_tree P ACP acp₀ _ hr₁).2.2.2 B hB₁
  clear hB₁
  induction hg with
  | refl =>
    change st₁.σ P.genesisRoot = st₂.σ P.genesisRoot
    rw [Store.Reachable.σ_genesis hr₁, Store.Reachable.σ_genesis hr₂]
  | @tail W' W _ hpar ih =>
    obtain ⟨hW'₁, hW₁, hp⟩ := hpar
    obtain ⟨X, hX, hXr, ht₂⟩ := Store.Reachable.step_σ hr₂ hB₂ hp
    obtain rfl : X = W' := hU (h₂ hX) (h₁ hW'₁) hXr
    obtain ⟨-, -, -, ht₁⟩ := Store.Reachable.step_σ hr₁ hW₁ hp
    rw [ih hX] at ht₁
    exact Option.some.inj (ht₁.symm.trans ht₂)

end

/-! ## Along the store's ancestry -/

section Anc

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}

/-- **Entry-slot constancy:** while the height stays along ancestry, the entry slot stays. -/
theorem ThSlot_eq_of_anc (hr : st.Reachable acp₀) {A W : NodeBlock P ACP} (h : st.Anc A W)
    (hh : (st.σ W.root).h = (st.σ A.root).h) :
    (st.σ W.root).ThSlot = (st.σ A.root).ThSlot := by
  induction h with
  | refl => rfl
  | @tail Y Y' hAY hYY' ih =>
    obtain ⟨-, hY', hp⟩ := hYY'
    obtain ⟨-, -, -, ht⟩ := Store.Reachable.step_σ hr hY' hp
    have h₁ := h_le_of_store_anc hr hAY
    rcases P.fg.stateTransition_ThSlot ht with ⟨e, e', -⟩ | ⟨e, -, -⟩
    · rw [e']; exact ih (by rw [← e]; exact hh)
    · omega

/-- **The entry slot is at most the slot.** In a reachable store, a held `Z` has
`σ[Z].ThSlot ≤ Z.slot`. -/
theorem ThSlot_le_slot (hr : st.Reachable acp₀) {Z : NodeBlock P ACP} (hZ : Z ∈ st.tree) :
    (st.σ Z.root).ThSlot ≤ Z.slot := by
  obtain ⟨hcoh, -, hg⟩ := (Goldilocks.Store.accepted_tree P ACP acp₀ st hr).2
  induction hg Z hZ with
  | refl =>
    rw [show (P.genesisBlock acp₀).root = P.genesisRoot from rfl, Store.Reachable.σ_genesis hr]
    exact Nat.zero_le _
  | @tail Y Y' hGY hYY' ih =>
    obtain ⟨hY, hY', hp⟩ := hYY'
    obtain ⟨-, -, -, ht⟩ := Store.Reachable.step_σ hr hY' hp
    have hsl : Y.slot < Y'.slot := hcoh.2 Y hY Y' hY' hp
    have := ih hY
    rcases P.fg.stateTransition_ThSlot ht with ⟨-, e, -⟩ | ⟨-, e, -⟩
    · rw [e]; omega
    · rw [e]; rfl

end Anc

end

end Consensus.ProtocolBlocks

end

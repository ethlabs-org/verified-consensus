module
public import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
public import ConsensusLean.ProtocolBlocks.Milestones.Statements.FGStore.Service
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Progress
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Transition
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Frame
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Steps
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Handlers

public section

/-! # The chain of a held block

Every held block has its whole chain held. States, entries and ancestry can be read along it. -/

/-! ## The chain of a held block

A held block has a chain from genesis whose blocks are all held (`held_chain`). Ancestry among the
blocks of a run, below a held block, is ancestry in the store (`anc_of_anc_universe`). Two stores
give a block they both hold the same state (`σ_eq_of_mem`). -/

namespace Consensus.Goldilocks.Store

variable {P : Params} {ACP : Type}

/-- **The chain state of a shared block is the same in two reachable stores** whose blocks
agree on shared roots. -/
theorem σ_eq_of_shared {acp₀ : ACP} {st st' : Store P ACP} (hr : st.Reachable acp₀)
    (hr' : st'.Reachable acp₀) (hSame : ∀ X ∈ st.tree, ∀ Y ∈ st'.tree, X.root = Y.root → X = Y)
    {B : NodeBlock P ACP} (hB : B ∈ st.tree) (hB' : B ∈ st'.tree) :
    st.σ B.root = st'.σ B.root := by
  have hg := (accepted_tree P ACP acp₀ _ hr).2.2.2
  have hg' := (accepted_tree P ACP acp₀ _ hr').2.2.2
  have hchain := hg B hB
  clear hB
  induction hchain with
  | refl =>
    rw [show (P.genesisBlock acp₀).root = P.genesisRoot from rfl, hr.σ_genesis, hr'.σ_genesis]
  | @tail W' W _ hpar ih =>
    obtain ⟨h1, h2, hp⟩ := hpar
    have hW' : W' ∈ st'.tree := by
      rcases Relation.ReflTransGen.cases_tail (hg' W hB') with heq | ⟨Z, -, hZ, -, hZp⟩
      · rw [heq] at hp
        cases hp
      · obtain rfl : W' = Z := hSame W' h1 Z hZ (Option.some.inj (hp.symm.trans hZp))
        exact hZ
    obtain ⟨X, hX, hXr, hs⟩ := hr.step_σ h2 hp
    obtain ⟨X', hX', hX'r, hs'⟩ := hr'.step_σ hB' hp
    rw [← (show W'.root = _ from rfl), ← ih hW'] at hs'
    rw [hs] at hs'
    exact Option.some.inj hs'

end Consensus.Goldilocks.Store

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

section

open Consensus.Goldilocks.Store

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}

/-- **One state per block across stores**: two reachable stores whose trees lie in a set with
injective roots give a block they both hold the same state. -/
theorem σ_eq_of_mem {st₁ st₂ : Store P ACP} (hr₁ : st₁.Reachable acp₀) (hr₂ : st₂.Reachable acp₀)
    {U : Set (NodeBlock P ACP)} (hU : Set.InjOn Block.root U) (h₁ : st₁.tree ⊆ U)
    (h₂ : st₂.tree ⊆ U) {B : NodeBlock P ACP} (hB₁ : B ∈ st₁.tree) (hB₂ : B ∈ st₂.tree) :
    st₁.σ B.root = st₂.σ B.root :=
  σ_eq_of_shared hr₁ hr₂ (fun _ hX _ hY e => hU (h₁ hX) (h₂ hY) e) hB₁ hB₂

/-- Ancestry in a coherent universe containing the tree of a reachable store, down to a held
block, is ancestry in the tree (the tree extends genesis). -/
theorem anc_of_anc_universe {st : Store P ACP} (hreach : st.Reachable acp₀)
    {U : Set (NodeBlock P ACP)} (hU : Coherent U) (hsub : st.tree ⊆ U) {A C : NodeBlock P ACP}
    (h : Goldilocks.Anc U A C) (hC : C ∈ st.tree) : st.Anc A C := by
  induction h with
  | refl => exact .refl
  | tail _ hYC ih =>
    rcases ((accepted_tree _ _ _ _ hreach).2.2.2 _ hC).cases_tail with hg | ⟨Z, -, hZ⟩
    · exact absurd hYC.2.2 (by rw [hg]; simp [Goldilocks.Params.genesisBlock])
    obtain rfl : Z = _ := hU.1 (hsub hZ.1) hYC.1 (Option.some.inj (hZ.2.2.symm.trans hYC.2.2))
    exact (ih hZ.1).tail hZ

/-- **The chain of a held block.** A block `B` of a reachable store has a chain from genesis
whose state is `B`'s, every block of which (and genesis) is at or below `B` in the store, and
whose attestations are on blocks at or below `B`. -/
theorem held_chain {st : Store P ACP} (hR : st.Reachable acp₀) {B : NodeBlock P ACP}
    (hB : B ∈ st.tree) :
    ∃ c : List (NodeBlock P ACP), P.fg.chainState (c.map Block.fgView) = some (st.σ B.root) ∧
      (∀ X ∈ P.genesisBlock acp₀ :: c, X ∈ st.tree ∧ st.Anc X B) ∧
      ∀ a ∈ P.fg.chainAtts (c.map Block.fgView), ∃ Y ∈ st.tree, st.Anc Y B ∧ a ∈ Y.fgPayload := by
  obtain ⟨-, -, hg, -⟩ := accepted_tree P ACP acp₀ _ hR
  obtain ⟨c, hc, hl, ht, hs⟩ := chain_state_of_chain P ACP acp₀ _ hR B hB
  have hanc := anc_of_linked c _ hg hc hl B (by
    rcases ht with ⟨he, rfl⟩ | he
    · simp [he]
    · simp [List.getLast?_cons, he])
  refine ⟨c, hs, fun X hX => ⟨?_, hanc X hX⟩, fun a ha => ?_⟩
  · rcases List.mem_cons.1 hX with rfl | h
    exacts [hg, hc _ h]
  · obtain ⟨_, hX, haX⟩ := List.mem_flatMap.1 ha
    obtain ⟨X, hXc, rfl⟩ := List.mem_map.1 hX
    exact ⟨X, hc X hXc, hanc X (List.mem_cons_of_mem _ hXc), haX⟩

end

end Consensus.ProtocolBlocks

/-! ## Chain states and entries in a reachable store

Which states a reachable store gives to genesis and to unheld roots, the entry that a signed
attestation names, and the slot of an entry along a held chain. -/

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

/-! ## Goldilocks Obligations: the finality pair of an entry state (the fin-pair link)

The premise `hsig` of `window_justifies_of_lock` asks that each honest target attestation for
`(h, T)` carries, as its finality pair, `(σ.h_j, σ.J)` of every held honest state `σ` with
`σ.T_h = T` that has its previous height justified with that pair pending. The attestation from
`awake_signs_target` carries `Λ.finality_pair(σe)` of the entry state `σe = σ[T]`. These agree
exactly when the record permits `(σ.h_j, σ.J)`:

* `J_hj_eq_of_anc`: along ancestry at one height, `J` and `h_j` stay (only a justification, which
  advances the height, sets them). `pending` is not constant within a height (the prune of
  `finalize` drops pairs), but `finality_pair` at an entry whose previous height is justified does
  not read it.
* `entry_J_hj`: the entry block of a held block has the same `h`, `T_h`, `J`, `h_j`. -/

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

open Goldilocks.Healing (h_le_of_store_anc Th_eq_of_anc stateTransition_bits)

/-- One accepted block that keeps the height keeps `J` and `h_j`. -/
private theorem step_J_of_h {gp : FG.FGParams} {σ σ' : FG.ChainState gp.n}
    {B : FG.FGBlock gp.n} (h : gp.stateTransition σ B = some σ') (hh : σ'.h = σ.h) :
    σ'.J = σ.J ∧ σ'.hj = σ.hj := by
  obtain ⟨-, rfl⟩ := gp.stateTransition_eq_some.1 h
  obtain ⟨f, p, t, he⟩ := FG.ChainState.foldl_processAtt_eq { σ with s := B.slot } B.atts
  rw [he] at hh ⊢
  dsimp only at hh ⊢
  obtain ⟨F, hF, σ₁, rfl, -, hcase⟩ := FG.QuorumStep.heightEvents_cases
    (gp.quorum.On σ.chain) gp.δt
    { σ with s := B.slot, L := B.root, fin := f, prog := p, target := t,
             chain := σ.chain ++ [B] }
  rcases hcase with ⟨-, he'⟩ | ⟨-, -, he'⟩ | ⟨-, -, he'⟩ <;> rw [he'] at hh ⊢
  · simp [FG.ChainState.advance] at hh
  · simp [FG.ChainState.advance] at hh
  · exact ⟨rfl, rfl⟩

/-- **Along ancestry at one height, `J` and `h_j` stay.** -/
theorem J_hj_eq_of_anc {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}
    (hr : st.Reachable acp₀) {A W : NodeBlock P ACP} (h : st.Anc A W)
    (hh : (st.σ W.root).h = (st.σ A.root).h) :
    (st.σ W.root).J = (st.σ A.root).J ∧ (st.σ W.root).hj = (st.σ A.root).hj := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | tail hAY hYW ih =>
    obtain ⟨-, -, -, ht⟩ := hr.step_σ hYW.2.1 hYW.2.2
    have h₁ := h_le_of_store_anc hr hAY
    rcases stateTransition_bits ht with ⟨hh', -⟩ | ⟨hh', -⟩
    · obtain ⟨hJ, hj⟩ := step_J_of_h ht hh'
      rw [hJ, hj]
      exact ih (by omega)
    · omega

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

namespace Consensus.Goldilocks.Store

variable {P : Params} {ACP : Type} {acp₀ : ACP} {H : Set (Fin P.n)} {U : Set (NodeBlock P ACP)}
  {tr : FGTrace P ACP}

/-- An ancestor of a block is the block itself or an ancestor of its parent. -/
theorem anc_parent {st : Store P ACP} {X W W' : NodeBlock P ACP} (hW' : W' ∈ st.tree)
    (hp : W.parent = some W'.root) (h : st.Anc X W) : X = W ∨ st.Anc X W' := by
  rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨Z, hXZ, hZ, -, hZp⟩
  · exact Or.inl rfl
  · have hZ : st.blocks Z.root = some Z := hZ
    have hW' : st.blocks W'.root = some W' := hW'
    have hr : Z.root = W'.root := Option.some.inj (hZp.symm.trans hp)
    obtain rfl : Z = W' := Option.some.inj (hZ.symm.trans (hr ▸ hW'))
    exact Or.inr hXZ

end Consensus.Goldilocks.Store

end

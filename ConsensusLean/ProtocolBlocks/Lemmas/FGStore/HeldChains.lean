module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Run
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Safety
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant

/-! # The chain of a held block

A held block has a chain from genesis whose blocks are all held (`held_chain`). Ancestry among the
blocks of a run, below a held block, is ancestry in the store (`anc_of_anc_universe`). Two stores
give a block they both hold the same state (`σ_eq_of_mem`). -/

public section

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

end

module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Run
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Safety
public import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Accountable.Results
public import ConsensusLean.ProtocolBlocks.Lemmas.Quorum.Execution
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant

/-! Mirrors reusable declarations from the Goldilocks `Lemmas` tree:
* `FGStore/HeldChains.lean`
-/

public section

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

section

open Consensus.Goldilocks.Store

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}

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

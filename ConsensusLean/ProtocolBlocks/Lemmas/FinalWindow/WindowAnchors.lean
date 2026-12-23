module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
public import ConsensusLean.ProtocolBlocks.Lemmas.Quorum.Execution
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Live

/-! Mirrors reusable declarations from the Goldilocks `Lemmas` tree:
* `Obligations/WindowAnchors.lean`
-/

public section

/-! # Goldilocks Obligations: the first crossing after an anchor

The first crossing, structural part: `Store.first_crossing_of_anc`. On `A ⪯ B₃` with a higher
height at `B₃`, the first crossing `T_B` after `A` is held, `A ⪯ T_B ⪯ B₃`, it is at height
`σ[A].h + 1`, and it is its own entry block. So `A ⪯` the entry block of `T_B`
(`Store.entry_anc_of_self`). -/

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

section

open Goldilocks.Store

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}

/-- **The first crossing above a held block**: the entry of the next height on the chain. -/
theorem first_crossing_of_anc (hr : st.Reachable acp₀) {A B : NodeBlock P ACP}
    (hAB : st.Anc A B) (hh : (st.σ A.root).h < (st.σ B.root).h) :
    ∃ X ∈ st.tree, st.Anc A X ∧ st.Anc X B ∧ (st.σ X.root).h = (st.σ A.root).h + 1 ∧
      (st.σ X.root).Th = X.root := by
  have hne : A ≠ B := by rintro rfl; exact lt_irrefl _ hh
  obtain ⟨X, hX, hXB, hXh, hXT⟩ :=
    entry_at_height P ACP hr (Goldilocks.Anc.mem hAB hne).2 (Nat.le_add_left 1 _) hh
  refine ⟨X, hX, ?_, hXB, hXh, hXT⟩
  rcases Goldilocks.Anc.total (accepted_tree P ACP acp₀ st hr).2.1 hAB hXB with h | h
  · exact h
  · have := Healing.h_le_of_store_anc hr h
    omega

/-- The entry block of a self entry, at a reachable store. -/
theorem entry_anc_of_self (hr : st.Reachable acp₀) {B₀ X : NodeBlock P ACP} (hX : X ∈ st.tree)
    (hXT : (st.σ X.root).Th = X.root) (hB : st.Anc B₀ X) :
    ∀ T ∈ st.tree, T.root = (st.σ X.root).Th → st.Anc B₀ T := by
  intro T hT he
  obtain rfl : T = X := (accepted_tree P ACP acp₀ st hr).2.1.1 hT hX (he.trans hXT)
  exact hB

end

end Consensus.ProtocolBlocks

end

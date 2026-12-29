module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers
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

A window that justifies an entry asks that each honest target attestation for
`(h, T)` carries, as its finality pair, `(σ.h_j, σ.J)` of every held honest state `σ` with
`σ.T_h = T` that has its previous height justified. The attestation that
an awake validator signs for the target carries `Λ.finality_pair(σe)` of the entry state `σe =
σ[T]`. These agree exactly when the record permits `(σ.h_j, σ.J)`:

* `J_hj_eq_of_anc` (FG/Store/Cache): along ancestry at one height, `J` and `h_j` stay.
* `entry_J_hj`: the entry block of a held block has the same `h`, `T_h`, `J`, `h_j`. -/

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

end Consensus.ProtocolBlocks

/-! ## The cached justification is maximal

No held state whose justification extends `Σ.F` has a justified height above `Σ.h_j` (`JMax`), in
every reachable store (`jMax_of_reachable`). -/

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

open Goldilocks.Healing (h_le_of_store_anc Th_eq_of_anc)

end Consensus.ProtocolBlocks

end

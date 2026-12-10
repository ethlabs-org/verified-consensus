module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Cut.Store
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.HeldChains

public section

/-! # Goldilocks Healing, HR.4: the prefix-local quorum-free core

The core of `Store.quorum_free_entries` (G1.10) at one reachable FG store, with the time bounds
replaced by a premise on the store itself: if no attestation of an
honest signer on a block of the store names the entry `E`, then the progress set of every state
with entry `E` holds faulty validators only (fewer than `q`), so no block above an ancestor with
entry `E` leaves its height or entry (`entry_kept`). A store's `Σ.J` has a quorum of target votes
for it on the chain of the block that justifies it, so an entry without honest target votes is not
`Σ.J` (`J_compatible_of_rows`). -/

namespace Consensus.Goldilocks.Healing

namespace Store

variable {P : Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}

/-- The state of a held block is above its justification: `h_j < h`. -/
theorem hj_lt_h (hr : st.Reachable acp₀) {B : NodeBlock P ACP} (hB : B ∈ st.tree) :
    (st.σ B.root).hj < (st.σ B.root).h := by
  obtain ⟨c, -, -, -, hc⟩ := Goldilocks.Store.chain_state_of_chain P ACP acp₀ _ hr B hB
  exact (FG.chain_invariants P.fg _ _ hc).2.2.1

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

/-- **The prefix-local quorum-free core** (the counting of
`Store.quorum_free_entries` at one store). If no honest signer has an attestation naming `E` on a
block of the store and the faulty validators are fewer than `q`, then every block above an
ancestor with entry `E` keeps that ancestor's height and the entry `E`, when no honest signer has
a timeout at that height either. -/
theorem entry_kept (hr : st.Reachable acp₀) {H : Set (Fin P.n)} (hq : Hᶜ.ncard < P.fg.q)
    {E : NodeBlock P ACP} {A X : NodeBlock P ACP}
    (hE : ∀ W ∈ st.tree, ∀ a ∈ W.fgPayload,
      (a.T = E.root ∨ (a.timeout = true ∧ a.h = (st.σ A.root).h)) → a.val ∉ H)
    (hAX : st.Anc A X) (hATh : (st.σ A.root).Th = E.root) :
    (st.σ X.root).h = (st.σ A.root).h ∧ (st.σ X.root).Th = E.root :=
  Goldilocks.Store.entry_kept P ACP hr hq hE hAX hATh

/-- **A high `Σ.J` is compatible with `B`** when, for every high entry of the store that
conflicts with `B`, no honest signer has a target vote naming it on a block of the store. The
block whose state justifies `Σ.J` holds a quorum of target votes for it on its chain
(`justification_quorum`); one has an honest signer, so `Σ.J` is not such an entry. Timeouts need
no premise: they set no target bit. A genesis `Σ.J` is below `B`. -/
theorem J_compatible_of_rows (hr : st.Reachable acp₀) {H : Set (Fin P.n)}
    (hq : Hᶜ.ncard < P.fg.q) {U : Set (NodeBlock P ACP)} (hU : Coherent U) (hsub : st.tree ⊆ U)
    {B : NodeBlock P ACP} (hgB : Goldilocks.Anc U (P.genesisBlock acp₀) B) {Hz : Nat}
    (hrow : ∀ E ∈ st.tree, Hz + 1 ≤ (st.σ E.root).h → (st.σ E.root).Th = E.root →
      ¬ Compatible U E B → ∀ W ∈ st.tree, ∀ a ∈ W.fgPayload,
        a.T = E.root → a.timeout = false → a.val ∉ H)
    (hj : Hz + 1 ≤ st.hj) : Compatible U st.J B := by
  obtain ⟨-, hJ, -, ⟨Bj, hBj, hBjJ, hBjhj⟩, -⟩ :=
    Goldilocks.Store.cache_invariants P ACP acp₀ st hr
  obtain ⟨E, hE, hEr, -, hcase⟩ := J_entry_of_reachable hr hBj
  obtain rfl : E = st.J := hU.1 (hsub hE) (hsub hJ) (hEr.trans hBjJ)
  rcases hcase with he | ⟨hEh, hETh⟩
  · rw [he]
    exact Or.inl hgB
  · by_contra hc
    obtain ⟨c, hσ, -, hatts⟩ := Goldilocks.Store.held_chain hr hBj
    obtain ⟨Q, hQ, hv⟩ : ∃ Q : Finset (Fin P.n), P.fg.q ≤ Q.card ∧ ∀ v ∈ Q,
        ∃ a ∈ P.fg.chainAtts (c.map Block.fgView), a.val = v ∧
          a.h = (st.σ Bj.root).hj ∧ a.T = (st.σ Bj.root).J ∧ a.timeout = false :=
      (Goldilocks.Store.justification_quorum P.fg hσ).2 (by omega)
    have : ∃ v ∈ Q, v ∈ H := by
      by_contra hno
      have hsub' : (↑Q : Set (Fin P.n)) ⊆ Hᶜ := fun v hv hvH => hno ⟨v, hv, hvH⟩
      have := Set.ncard_le_ncard hsub' (Set.toFinite _)
      rw [Set.ncard_coe_finset] at this
      omega
    obtain ⟨v, hvQ, hvH⟩ := this
    obtain ⟨a, ha, rfl, -, haT, hto⟩ := hv v hvQ
    obtain ⟨Y, hY, -, haY⟩ := hatts a ha
    exact hrow _ hE (by omega) hETh hc Y hY a haY (haT.trans hBjJ) hto hvH

end Store

end Consensus.Goldilocks.Healing

end

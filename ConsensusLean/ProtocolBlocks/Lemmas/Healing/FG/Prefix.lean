module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.HeldCertificates

/-! Mirrors reusable declarations from the Goldilocks `Lemmas` tree:
* `Healing/Retention/Prefix.lean`
-/

public section

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

/-- **The entry of every height of a chain**: for a held `C` and `1 ≤ h ≤ σ[C].h`, an ancestor of
`C` has state height `h` and is its own entry. -/
theorem entry_at_height {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}
    (hr : st.Reachable acp₀) {C : NodeBlock P ACP} (hC : C ∈ st.tree) {h : Nat} (h1 : 1 ≤ h)
    (hle : h ≤ (st.σ C.root).h) :
    ∃ Z ∈ st.tree, st.Anc Z C ∧ (st.σ Z.root).h = h ∧ (st.σ Z.root).Th = Z.root :=
  Goldilocks.Store.entry_at_height P ACP hr hC h1 hle

end Consensus.ProtocolBlocks

end

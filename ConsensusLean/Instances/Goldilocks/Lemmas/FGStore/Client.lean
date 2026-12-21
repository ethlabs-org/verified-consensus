module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Client

public section

/-! # Justifications and finality pairs of a reachable FG store -/

namespace Consensus.Goldilocks.Healing.Store

variable {P : Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}

/-- Every pending pair of a held state is the justification of a held state on
its own chain. -/
theorem pending_justified (hr : st.Reachable acp₀) {W : NodeBlock P ACP} (hW : W ∈ st.tree) :
    ∀ p ∈ (st.σ W.root).pending, ∃ B ∈ st.tree, st.Anc B W ∧ (st.σ B.root).hj = p.1 ∧
      (st.σ B.root).J = p.2 :=
  Consensus.ProtocolBlocks.pending_justified hr hW

/-- A finality pair of a held state is its own justification or one of its pending pairs;
in either case it is the justification of a held state. -/
theorem finalityPair_justified (hr : st.Reachable acp₀) {W : NodeBlock P ACP}
    (hW : W ∈ st.tree) {Λ : FG.Record} {p : Nat × Nat}
    (hp : Λ.finalityPair (st.σ W.root) = some p) :
    ∃ B ∈ st.tree, (st.σ B.root).hj = p.1 ∧ (st.σ B.root).J = p.2 :=
  Consensus.ProtocolBlocks.finalityPair_justified hr hW hp

end Consensus.Goldilocks.Healing.Store

end

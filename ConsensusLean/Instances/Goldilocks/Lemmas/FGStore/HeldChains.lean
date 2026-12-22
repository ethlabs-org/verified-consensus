module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.HeldChains

public section

/-! # Crossing sets on held chains, without a fault bound

The chain-level G1.1 and G1.2 arguments at two reachable FG stores, stopped before the step that
needs an honest validator: they return the crossing set of at least `2q − n` validators, each
with a slashable pair among the attestations on the chains of the two held blocks. A fault
bound, or any other premise that excludes such a set, completes the argument.

* `Store.held_chain`: the chain of a held block of a reachable store, its state, and its
  attestations on the blocks at or below it;
* `Store.justified_crossing`: two held blocks with the same `h_j ≥ 1` and different `J` (the
  E2 pairs of two justification quorums);
* `Store.finalized_crossing`: a block finalized by a held `X` at height `h_F`, not on the chain
  of a held `W` of state height above `h_F` (G1.2's finality and crossing quorums). -/

namespace Consensus.Goldilocks.Store

/-- A target bit after counting is old or set by a counted non-timeout attestation on the
entry. -/
theorem mem_foldl_target {n : Nat} {σ : FG.ChainState n} {atts : List (FG.Att n)}
    {v : Fin n} (h : v ∈ (atts.foldl FG.ChainState.processAtt σ).target) :
    v ∈ σ.target ∨ ∃ a ∈ atts, a.val = v ∧ a.h = σ.h ∧ a.T = σ.Th ∧ a.timeout = false :=
  Consensus.ProtocolBlocks.mem_foldl_target h

/-- A justification `(h_j, J)` with `h_j ≥ 1` has a quorum of non-timeout attestations on the
chain with height pair `(h_j, J)` (with each target bit's attestation, for the induction). -/
theorem justification_quorum (gp : FG.FGParams) [gp.StockRule] {c : List (FG.FGBlock gp.n)}
    {σ : FG.ChainState gp.n} (h : gp.chainState c = some σ) :
    (∀ v ∈ σ.target, ∃ a ∈ gp.chainAtts c,
      a.val = v ∧ a.h = σ.h ∧ a.T = σ.Th ∧ a.timeout = false) ∧
    (1 ≤ σ.hj → ∃ Q : Finset (Fin gp.n), gp.q ≤ Q.card ∧ ∀ v ∈ Q, ∃ a ∈ gp.chainAtts c,
      a.val = v ∧ a.h = σ.hj ∧ a.T = σ.J ∧ a.timeout = false) :=
  Consensus.ProtocolBlocks.justification_quorum gp h

variable {P : Params} {ACP : Type} {acp₀ : ACP}

/-- **The chain of a held block.** A block `B` of a reachable store has a chain from genesis
whose state is `B`'s, every block of which (and genesis) is at or below `B` in the store, and
whose attestations are on blocks at or below `B`. -/
theorem held_chain [P.fg.StockRule] {st : Store P ACP} (hR : st.Reachable acp₀)
    {B : NodeBlock P ACP}
    (hB : B ∈ st.tree) :
    ∃ c : List (NodeBlock P ACP), P.fg.chainState (c.map Block.fgView) = some (st.σ B.root) ∧
      (∀ X ∈ P.genesisBlock acp₀ :: c, X ∈ st.tree ∧ st.Anc X B) ∧
      ∀ a ∈ P.fg.chainAtts (c.map Block.fgView), ∃ Y ∈ st.tree, st.Anc Y B ∧ a ∈ Y.fgPayload :=
  Consensus.ProtocolBlocks.held_chain hR hB

/-- **Two justifications at one height cross.** Held blocks of two reachable stores with the
same `h_j` and different `J` give at least `2q − n` validators, each with an E2 pair among the
attestations on blocks at or below the two held blocks. -/
theorem justified_crossing [P.fg.StockRule] {st₁ st₂ : Store P ACP} (hR₁ : st₁.Reachable acp₀)
    (hR₂ : st₂.Reachable acp₀) {B B' : NodeBlock P ACP} (hB : B ∈ st₁.tree) (hB' : B' ∈ st₂.tree)
    (he : (st₁.σ B.root).hj = (st₂.σ B'.root).hj) (hne : (st₁.σ B.root).J ≠ (st₂.σ B'.root).J) :
    ∃ W : Finset (Fin P.n), 2 * P.fg.q - P.n ≤ W.card ∧ ∀ v ∈ W,
      ∃ a, (∃ Y ∈ st₁.tree, st₁.Anc Y B ∧ a ∈ Y.fgPayload) ∧
        ∃ b, (∃ Y ∈ st₂.tree, st₂.Anc Y B' ∧ b ∈ Y.fgPayload) ∧ a.val = v ∧ FG.slashable a b :=
  Consensus.ProtocolBlocks.justified_crossing hR₁ hR₂ hB hB' he hne

/-- **A finalization off a higher chain crosses it** (G1.2 at chain level). A block `F`
finalized by the state of a held `X` of one reachable store, whose root is not the root of any
block at or below a held `W` of another reachable store with a state height above the finalized
height, gives at least `2q − n` validators, each with a slashable pair among the attestations on
blocks at or below `X` and at or below `W`. -/
theorem finalized_crossing [P.fg.StockRule] {st₁ st₂ : Store P ACP} (hR₁ : st₁.Reachable acp₀)
    (hR₂ : st₂.Reachable acp₀) {X F W : NodeBlock P ACP} (hX : X ∈ st₁.tree)
    (hFr : F.root = (st₁.σ X.root).F) (hW : W ∈ st₂.tree)
    (hlt : (st₁.σ X.root).hF < (st₂.σ W.root).h)
    (hoff : ∀ Y ∈ st₂.tree, st₂.Anc Y W → Y.root ≠ F.root) :
    ∃ S : Finset (Fin P.n), 2 * P.fg.q - P.n ≤ S.card ∧ ∀ v ∈ S,
      ∃ a, (∃ Y ∈ st₁.tree, st₁.Anc Y X ∧ a ∈ Y.fgPayload) ∧
        ∃ b, (∃ Y ∈ st₂.tree, st₂.Anc Y W ∧ b ∈ Y.fgPayload) ∧ a.val = v ∧ FG.slashable a b :=
  Consensus.ProtocolBlocks.finalized_crossing hR₁ hR₂ hX hFr hW hlt hoff

end Consensus.Goldilocks.Store

end

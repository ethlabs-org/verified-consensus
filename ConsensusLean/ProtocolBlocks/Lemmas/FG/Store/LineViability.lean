module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Common.Tree
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Certificates
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Store.View
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Progress
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Certificates
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.Instances.Goldilocks.Spec.Node.State
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Frame

public section

/-! # Viability along a line of blocks

If honest votes name only entries on one line of blocks, the blocks of that line stay viable, also
in an earlier or smaller store. -/

/-! ## A line whose high entries are honestly targeted stays viable

A chain leaves a height `h` only with a quorum of attestations at height `h` naming the entry of
`h`; one of them is in `G` (`Store.CertRows G`: in a run, its signer signed it while honest). If
every attestation in `G` above height `H` names a block compatible with
`P`, then the store's top height is reached through `P`'s line: a block `W ⪯ P` above the
finalized tip at height `≥ H + 1` has a viable descendant, at the top height, or `W` itself at
the top height less one under the justification (`mem_viableTree_of_line`). -/

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

end Consensus.ProtocolBlocks

/-! ## A line's top block is itself viable when no block is two slots above it

`mem_viableTree_of_line` gives a block `P` of an honestly targeted line a viable descendant. When
the store holds no block more than one slot above `P`, `P` itself is a viable head: a block
raises the state height by at most one and has a later slot than its parent, so `P`'s line
reaches at most `h(P) + 1`; the top height's entry is honestly targeted, hence on `P`'s line, so
`h_max ≤ h(P) + 1`; and a justification at `h(P)` is honestly targeted, so it is `P`'s own entry
of that height, an ancestor of `P`. Stock Goldilocks needs no status-level viability; ePBS reads a
payload status `⟨P, FULL⟩` only at a viable head `P` without a binding child. -/

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

variable {P : Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}

end Consensus.ProtocolBlocks

/-! ## Viability passes back along a relay when honest targets agree

Two FG stores `st₁` (earlier) and `st₂` (later) over one coherent universe. Each certificate of
either store has a good row (`CertRows`), such as a row signed while its signer was honest. Every
block of `st₁` above `st₂`'s finalized tip is relayed into `st₂`, and the blocks named by good rows
of either store above a height `H` ("honestly targeted") are compatible with each other and with
`st₂`'s finalized tip. Then a block of `st₁`'s frame above height `H` that is a viable head of `st₂`
is a viable head of `st₁` (`isViable_of_relay_targets`). A block of height `H` need not be: the
stores may justify different blocks at height `H`, where nothing is said about the rows. This
replaces FG safety (quorum intersection) by agreement of honest targets, for every quorum rule:

* `st₂`'s top height is at least `st₁`'s: the entry of the height below `st₁`'s top is honestly
  targeted, so compatible with `st₂`'s finalized tip; above it, the top block is relayed; below it,
  the finalized tip is a self entry of a higher height.
* At equal top heights `h + 1` with `st₁`'s justified height `h`, `st₁`'s justification is
  honestly targeted; it is relayed (with the block justifying it) or below `st₂`'s finalized tip,
  so `st₂`'s justified height is `h` too, and two compatible self entries of one height coincide. -/

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

variable {P : Params} {ACP : Type} {acp₀ : ACP}

end Consensus.ProtocolBlocks

/-! ## Certificate facts of a smaller store

The rows and the agreement of certificates pass to a smaller store
(`CertRows.of_subset`, `CertsAgreeWith.of_subset`). -/

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

variable {P : Params} {ACP : Type} {acp₀ : ACP} {st st' st₁ st₂ : Store P ACP}

/-- A block of the smaller store has the same state in both. -/
private theorem σ_sub (hR : st.Reachable acp₀) (hR' : st'.Reachable acp₀) (h : st.tree ⊆ st'.tree)
    {X : NodeBlock P ACP} (hX : X ∈ st.tree) : st.σ X.root = st'.σ X.root :=
  σ_eq_of_mem hR hR' (Store.accepted_tree _ _ _ _ hR').2.1.1 h subset_rfl hX (h hX)

/-- The rows of a store are rows of every smaller store of the same run. -/
theorem _root_.Consensus.Goldilocks.Store.CertRows.of_subset {G : FG.Att P.n → Prop}
    (hG : st'.CertRows G) (hR : st.Reachable acp₀) (hR' : st'.Reachable acp₀)
    (h : st.tree ⊆ st'.tree) : st.CertRows G := by
  intro W hW d D S R hd hQ hS
  rw [σ_sub hR hR' h hW] at hd
  obtain ⟨Z, hZ, hZW, a, ha, hRa, hGa⟩ := hG (h hW) hd hQ hS
  have hZW' := anc_of_anc_universe hR (Store.accepted_tree _ _ _ _ hR').2.1 h hZW hW
  refine ⟨Z, ?_, hZW', a, ha, hRa, hGa⟩
  by_cases e : Z = W
  · exact e ▸ hW
  · exact (Anc.mem hZW' e).1

/-- The certificates of smaller stores agree too. -/
theorem _root_.Consensus.Goldilocks.Store.CertsAgreeWith.of_subset (hA : st₁.CertsAgreeWith st₂)
    (hR : st.Reachable acp₀) (hR' : st'.Reachable acp₀) (hR₁ : st₁.Reachable acp₀)
    (hR₂ : st₂.Reachable acp₀) (h : st.tree ⊆ st₁.tree) (h' : st'.tree ⊆ st₂.tree) :
    st.CertsAgreeWith st' where
  final hX hW hc hd := hA.final (h hX) (h' hW) (σ_sub hR hR₁ h hX ▸ hc) (σ_sub hR' hR₂ h' hW ▸ hd)
  justified hX hW hc hd :=
    hA.justified (h hX) (h' hW) (σ_sub hR hR₁ h hX ▸ hc) (σ_sub hR' hR₂ h' hW ▸ hd)

end Consensus.ProtocolBlocks

end

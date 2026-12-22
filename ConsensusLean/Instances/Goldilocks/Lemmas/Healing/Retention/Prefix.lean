module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Relay
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.High
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Quorum
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Rows
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Projection.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.PrefixSteps
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Committee
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Prefix
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Arith

public section

/-! # Goldilocks Healing, HR.4: left entries

**The entries of a chain** (`entry_at_height`): every height `1 ≤ h ≤ σ[C].h` has its entry on
`C`'s chain; a chain that left an entry carries an attestation in `G` naming it, when every
certificate has one (`honest_att_of_left`). -/

namespace Consensus.Goldilocks.Healing

open AC (ACParams Payload gbar)

/-- **The entry of every height of a chain**: for a held `C` and `1 ≤ h ≤ σ[C].h`, an ancestor of
`C` has state height `h` and is its own entry. -/
theorem entry_at_height {P : Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}
    (hr : st.Reachable acp₀) {C : NodeBlock P ACP} (hC : C ∈ st.tree) {h : Nat} (h1 : 1 ≤ h)
    (hle : h ≤ (st.σ C.root).h) :
    ∃ Z ∈ st.tree, st.Anc Z C ∧ (st.σ Z.root).h = h ∧ (st.σ Z.root).Th = Z.root := by
  exact Consensus.ProtocolBlocks.entry_at_height hr hC h1 hle

/-- **A chain that left an entry carries an attestation in `G` naming it** (G0.2 (f)), when every
certificate has one. -/
theorem honest_att_of_left {P : Params} {ACP : Type} {acp₀ : ACP}
    {st : Store P ACP}
    (hr : st.Reachable acp₀) {G : FG.Att P.n → Prop} (hG : st.CertRows G)
    {E C : NodeBlock P ACP} (hET : (st.σ E.root).Th = E.root) (hEC : st.Anc E C)
    (hlt : (st.σ E.root).h < (st.σ C.root).h) :
    ∃ W ∈ st.tree, ∃ att ∈ W.fgPayload, att.T = E.root ∧ G att := by
  exact Consensus.ProtocolBlocks.honest_att_of_left hr hG hET hEC hlt

end Consensus.Goldilocks.Healing

end

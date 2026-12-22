module
public import ConsensusLean.ProtocolBlocks.Lemmas.Growing.FG.State
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Safety
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.ViableEntry

public section

/-! # FG viability of a delivered proposal

At a single cut, the witness is a proposal-line block in the actual walk domain. It need
not be an entry, and can be one height below the maximum if it extends the justification.

For bounded-window transfer, the observer may be behind the proposer but not ahead. If it has
reached a top justification at the same maximum, that justification must already have been top at
the proposal cut with the same root. These are window hypotheses, not consequences of delivery
or of the FG local execution contract.
-/

namespace Consensus.Goldilocks.Store.Growing

variable {P : Params} {ACP : Type} {acp₀ : ACP}

/-- A viable held descendant `W` of `b` in the actual walk domain `S` puts every block of `S`
between `F` and `b` in the viable tree of `S`. -/
private theorem line_mem_viableTree_of_viable {st : Store P ACP}
    {S : Set (NodeBlock P ACP)} {b W : NodeBlock P ACP}
    (hFb : st.Anc st.F b) (hW : W ∈ st.tree) (hWS : W ∈ S) (hbW : st.Anc b W)
    (hv : st.IsViable W) :
    ∀ B ∈ S, st.toFrame.Anc st.toFrame.F B → st.toFrame.Anc B b →
      B ∈ st.toFrame.viableTree S := by
  have hbW' : st.toFrame.Anc b W := by
    change Goldilocks.Anc st.toFrame.tree b W
    rw [toFrame_tree]
    exact Goldilocks.Anc.restrict hFb hbW
  intro B hBS hFB hBb
  have hWv : W ∈ st.toFrame.viableHeads := by
    rw [toFrame_viableHeads]
    exact ⟨hW, hFb.trans hbW, hv⟩
  exact ⟨hBS, hFB, W, hWS, hWv, hBb.trans hbW'⟩

/-- **(H1) The proposal line is above the reset height**: the line witness `W` has a state of
height at least `hz + 1`, where `hz` is the reset snapshot height (`H_z`). -/
def LineAboveReset (st : Store P ACP) (hz : Nat) (W : NodeBlock P ACP) : Prop :=
  hz + 1 ≤ (st.σ W.root).h

theorem lineAboveReset_iff {st : Store P ACP} {hz : Nat} {W : NodeBlock P ACP} :
    LineAboveReset st hz W ↔ hz + 1 ≤ (st.σ W.root).h := Iff.rfl

/-- **(H2) High left entries are below the line**: every held entry of height at least
`hz + 1` that a held descendant has left (an FG crossing) is a store ancestor of `W`. -/
def HighEntriesBelow (st : Store P ACP) (hz : Nat) (W : NodeBlock P ACP) : Prop :=
  ∀ E ∈ st.tree, ∀ C, (st.σ E.root).Th = E.root → hz + 1 ≤ (st.σ E.root).h →
    st.Anc E C → (st.σ E.root).h < (st.σ C.root).h → st.Anc E W

/-- **(H2) from comparability at the top of the line.** If every high left entry is comparable
with `W`, and no held block strictly above `W` has a strict descendant (at a store whose blocks
are at most one slot past `W`'s), then every high left entry is below `W`. -/
theorem highEntriesBelow_of_comparable {st : Store P ACP} {hz : Nat} {W : NodeBlock P ACP}
    (hcmp : ∀ E ∈ st.tree, ∀ C, (st.σ E.root).Th = E.root → hz + 1 ≤ (st.σ E.root).h →
      st.Anc E C → (st.σ E.root).h < (st.σ C.root).h → st.Anc E W ∨ st.Anc W E)
    (htop : ∀ E C, st.Anc W E → E ≠ W → st.Anc E C → C = E) :
    HighEntriesBelow st hz W := by
  intro E hE C hT hh hEC hlt
  rcases hcmp E hE C hT hh hEC hlt with h | h
  · exact h
  by_cases hEW : E = W
  · exact hEW ▸ .refl
  obtain rfl := htop E C h hEW hEC
  exact absurd hlt (lt_irrefl _)

/-- **Proposal-line viability after an FG reset.** At a reachable store, a held descendant `W`
of `b` in the actual walk domain that satisfies (H1) and (H2) for the reset height `hz` puts
every block of the domain between `F` and `b` in its viable tree. The obligations are those of
the stock reset outcome; their discharge from the drain premises is separate. -/
theorem proposal_line_mem_viableTree_of_entries_below {st : Store P ACP}
    (hr : st.Reachable acp₀) {S : Set (NodeBlock P ACP)} {b W : NodeBlock P ACP}
    (hFb : st.Anc st.F b) (hW : W ∈ st.tree) (hWS : W ∈ S) (hbW : st.Anc b W) {hz : Nat}
    (hHigh : LineAboveReset st hz W) (hCross : HighEntriesBelow st hz W) :
    ∀ B ∈ S, st.toFrame.Anc st.toFrame.F B → st.toFrame.Anc B b →
      B ∈ st.toFrame.viableTree S :=
  line_mem_viableTree_of_viable hFb hW hWS hbW
    (Healing.isViable_of_entries_below hr hW hHigh hCross)

variable {H : Time → Set (Fin P.n)} {U : Set (NodeBlock P ACP)} {tr : FGTrace P ACP}

end Consensus.Goldilocks.Store.Growing

end

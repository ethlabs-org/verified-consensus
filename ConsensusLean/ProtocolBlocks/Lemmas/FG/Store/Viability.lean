module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers
public import ConsensusLean.Instances.Goldilocks.Spec.Common.Attestation
public import ConsensusLean.Instances.Goldilocks.Spec.Common.Tree
public import ConsensusLean.Instances.Goldilocks.Spec.FG.State
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Store.Sigma
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Store.View
public import ConsensusLean.Instances.Goldilocks.Spec.Frame
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Frame
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

public section

/-! # When a held block is viable

Conditions under which a block of a store can still be the head: it is high enough, and it lies
above every high entry that the chain left. -/

/-! ## FG store: a high block above every high left entry is viable

Protocol-generic: one reachable FG store, no run. Used by the Goldilocks reset outcome and by the
ePBS proposal-line viability. -/

namespace Consensus.Goldilocks.Healing

variable {P : Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}

/-- **A high block above every high left entry is viable.** A held block `B` above the snapshot
height that is a store descendant of every high left entry is viable:
it reaches `h_max − 1` (the entry at `h_max − 1` of a maximal block is such a left entry); at
`h_max − 1` in a top frame, `Σ.J` is genesis or a high left entry (`h_j = h_max − 1 ≥ hz + 1`),
so `Σ.J ⪯ B`. -/
theorem isViable_of_entries_below (hr : st.Reachable acp₀) {hz : Nat}
    {B : NodeBlock P ACP} (hB : B ∈ st.tree)
    -- Highness: `B` is above the snapshot height.
    (hBh : hz + 1 ≤ (st.σ B.root).h)
    -- Crossings: a high left entry (an entry below a higher block) is a store ancestor of `B`.
    (hcross : ∀ E ∈ st.tree, ∀ C, (st.σ E.root).Th = E.root → hz + 1 ≤ (st.σ E.root).h →
      st.Anc E C → (st.σ E.root).h < (st.σ C.root).h → st.Anc E B) :
    st.IsViable B := by
  obtain ⟨-, hJm, -, ⟨W, hW, hWJ, hWj⟩, hmax, ⟨C, hC, hCh⟩, -⟩ :=
    Store.cache_invariants _ _ _ _ hr
  have hpred : st.hmax - 1 ≤ (st.σ B.root).h := by
    by_contra hn
    obtain ⟨E, hE, hEC, hEh, hET⟩ := Store.entry_at_height P ACP hr hC (h := st.hmax - 1)
      (by clear * - hn hBh; omega) (by clear * - hCh; omega)
    have := h_le_of_store_anc hr (hcross E hE C hET (by clear * - hBh hn hEh; omega) hEC
      (by clear * - hn hCh hEh; omega))
    clear * - hn hEh this; omega
  by_cases hm : st.hmax ≤ (st.σ B.root).h
  · exact Or.inl hm
  refine Or.inr ⟨by clear * - hpred hm; omega, ?_⟩
  by_cases hgap : st.hj + 1 < st.hmax
  · exact Or.inl hgap
  right
  have hjW : (st.σ W.root).hj < (st.σ W.root).h := by
    obtain ⟨c, -, -, -, hc⟩ := Store.chain_state_of_chain P ACP acp₀ _ hr W hW
    exact (FG.chain_invariants P.fg _ _ hc).2.2.1
  obtain ⟨E, hE, hEr, hEW, hcase⟩ := Store.J_entry_hj P ACP hr hW
  have hEJ : E = st.J := (Store.accepted_tree _ _ _ _ hr).2.1.1 hE hJm (hEr.trans hWJ)
  subst hEJ
  rcases hcase with ⟨hg, -⟩ | ⟨hJh, hJT⟩
  · rw [hg]
    exact (Store.accepted_tree _ _ _ _ hr).2.2.2 B hB
  · have hjm := hmax W hW
    exact hcross _ hE W hJT (by clear * - hJh hWj hjW hBh hpred hm hgap hjm; omega) hEW
      (by clear * - hJh hWj hjW; omega)

end Consensus.Goldilocks.Healing

/-! ## A comparable seed supplies candidacy in the frame of a reachable store

`guarded_seed_ancestor_candidate`: in the frame `fg_to_ac(Σ)` of a reachable store (root `Σ.F`), a
held target `P` is an ancestor candidate when it is comparable with a seed `S` of height above `z`,
held once it is above `Σ.F` (and above it when `h_j ≤ z`), with every block of a set of origins,
one of which lies above a held entry at or past `h_max − 1` whenever the seed is below it, and,
in a top frame with `h_j > z`, with `Σ.J`.

The store geometry is all that is used: honesty, the run and the sources are the callers'
premises
(`Healing.Growing.ResetPremisesUpTo.guarded_seed_ancestor_candidate_at_state_covered_at`). -/

namespace Consensus.Goldilocks.Store

variable {p : Params} {ACP : Type} {acp₀ : ACP} {st : Store p ACP}

/-- **A comparable seed, held whenever it is above finalization, supplies candidacy**, in the
frame of a reachable store. Gap frames (`h_j + 1 < h_max`): the target, the seed or an origin's
entry is a descendant at height at least `h_max − 1`, viable by the gap. Top frames with a low
`h_j ≤ z` below the seed's height: the seed, held above `Σ.F`, has height `h_max`, so it or the
target above it is viable. Top frames with a high `h_j`: the target compares with `Σ.J`, and is
viable on the `J` side or below the viable head `Σ.J`. -/
theorem guarded_seed_ancestor_candidate (hreach : st.Reachable acp₀)
    {P S : NodeBlock p ACP} (hPt : P ∈ st.toFrame.tree) {s z : Nat}
    (hSh : S ∈ st.tree → (st.σ S.root).h = s)
    (hhigh : z + 1 ≤ s)
    (hhold : st.Anc st.F S → S ∈ st.tree)
    (hlowF : st.hj ≤ z → st.Anc st.F S)
    (hPS : Compatible st.tree P S)
    (hhighroot : st.hj + 1 ≥ st.hmax → ¬ st.hj ≤ z → Compatible st.tree st.J P)
    {Origin : NodeBlock p ACP → Prop}
    (hcompare : ∀ O, Origin O → Compatible st.tree P O)
    (hsource : s < st.hmax - 1 →
      ∃ O, Origin O ∧ ∃ E ∈ st.tree, st.Anc E O ∧ st.hmax - 1 ≤ (st.σ E.root).h) :
    st.toFrame.AncestorCandidate P := by
  have hmono : ∀ {A B : NodeBlock p ACP}, st.Anc A B → (st.σ A.root).h ≤ (st.σ B.root).h :=
    fun h => Healing.h_le_of_store_anc hreach h
  obtain ⟨hfin, hcoh, -, -⟩ := accepted_tree _ _ _ _ hreach
  obtain ⟨-, hJm, -, -, hbound, -⟩ :=
    cache_invariants _ _ _ _ hreach
  have hjm := ProtocolBlocks.hj_lt_hmax_of_reachable hreach
  obtain ⟨hPy, hFP⟩ : P ∈ st.tree ∧ st.Anc st.F P := hPt
  have finish : ∀ W ∈ st.tree, st.Anc P W → st.IsViable W → st.toFrame.AncestorCandidate P := by
    intro W hW hPW hv
    exact Or.inr ⟨⟨hPy, hFP⟩, Anc.restrict .refl hFP, W, ⟨hW, hFP.trans hPW⟩,
      ⟨hW, hFP.trans hPW, hv⟩, Anc.restrict hFP hPW⟩
  by_cases hgap : st.hj + 1 < st.hmax
  · have witness : ∃ E ∈ st.tree, st.Anc P E ∧ st.hmax - 1 ≤ (st.σ E.root).h := by
      by_cases hfloor : st.hmax - 1 ≤ (st.σ P.root).h
      · exact ⟨P, hPy, .refl, hfloor⟩
      by_cases hSf : st.hmax - 1 ≤ s
      · have hPS' : st.Anc P S := by
          rcases hPS with hPS | hSP
          · exact hPS
          · have hSy : S ∈ st.tree := by
              by_cases he : S = P
              · exact he ▸ hPy
              · exact (Anc.mem hSP he).1
            have := hmono hSP
            rw [hSh hSy] at this
            omega
        have hSy := hhold (hFP.trans hPS')
        exact ⟨S, hSy, hPS', (hSh hSy).symm ▸ hSf⟩
      obtain ⟨O, hO, E, hE, hEO, hEf⟩ := hsource (by omega)
      have hPE : Compatible st.tree P E := by
        rcases hcompare O hO with hPO | hOP
        · exact Anc.total hcoh hPO hEO
        · exact Or.inr (hEO.trans hOP)
      rcases hPE with hPE | hEP
      · exact ⟨E, hE, hPE, hEf⟩
      · have := hmono hEP
        omega
    obtain ⟨E, hE, hPE, hEf⟩ := witness
    apply finish E hE hPE
    by_cases hh : st.hmax ≤ (st.σ E.root).h
    · exact Or.inl hh
    · exact Or.inr ⟨by omega, Or.inl hgap⟩
  by_cases hlow : st.hj ≤ z
  · have hSy := hhold (hlowF hlow)
    have hSm : (st.σ S.root).h = st.hmax := by
      have := hbound S hSy
      rw [hSh hSy] at this ⊢
      omega
    rcases hPS with hPS | hSP
    · exact finish S hSy hPS (Or.inl hSm.ge)
    · exact finish P hPy .refl (Or.inl (hSm.symm.trans_le (hmono hSP)))
  have hJh : (st.σ st.J.root).h = st.hj := by
    rcases ProtocolBlocks.J_self_entry hreach with ⟨-, h0⟩ | ⟨h, -⟩
    · omega
    · exact h
  rcases hhighroot (by omega) hlow with hJP | hPJ
  · apply finish P hPy .refl
    have hm := hmono hJP
    by_cases hh : st.hmax ≤ (st.σ P.root).h
    · exact Or.inl hh
    · exact Or.inr ⟨by omega, Or.inr hJP⟩
  · exact finish st.J hJm hPJ (Or.inr ⟨by omega, Or.inr .refl⟩)

end Consensus.Goldilocks.Store

/-! ## FG viability of a delivered proposal

At a single cut, the witness is a proposal-line block in the actual walk domain. It need
not be an entry, and can be one height below the maximum if it extends the justification.

For bounded-window transfer, the observer may be behind the proposer but not ahead. If it has
reached a top justification at the same maximum, that justification must already have been top at
the proposal cut with the same root. These are window hypotheses, not consequences of delivery
or of the FG local execution contract. -/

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

end Consensus.Goldilocks.Store.Growing

end

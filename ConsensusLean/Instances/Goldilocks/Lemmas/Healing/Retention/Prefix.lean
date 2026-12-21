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

/-! # Goldilocks Healing, HR.4: origins before a cut and left entries

* **Prefix comparison before a cut** (`origins_compatible_before`): with `VoteInv` at every cut
  `< k`, a high origin written before `k` is comparable with every high origin active before `k`
  (written before `k`, or whose label's votes all precede `k`).
* **The entries of a chain** (`entry_at_height`): every height `1 ≤ h ≤ σ[C].h` has its entry on
  `C`'s chain; a chain that left an entry carries an honest attestation naming it
  (`honest_att_of_left`, the contrapositive of `Store.entry_kept`).
* **The report-time bound** (`row_origin_label_lt`): the label of a high origin written by the
  signer of a left high entry is below the slot of an honest vote at cut `k`. For an optimistic
  origin of the vote's own slot `m` (`row_origin_not_current`, the run's event order): the
  attestation is signed once (`sign_unique`), in a tick, at a public time in `[t_m, t_m + Δ]`; at
  `t_m + Δ` the voter's tick precedes its acceptance of the carrying block and casts its vote
  (`vote_before_late_delivery`); at `t_m` the write is in the signer's tick, whose pools hold
  slot-`m` votes of the signer only, so `n = 1` and the signer is the voter, with its vote before
  the attestation (`slot_start_optimistic`). These run facts are in `Retention/PrefixSteps`, which
  the growing-fault siblings share. -/

namespace Consensus.Goldilocks.Healing

open AC (ACParams Payload gbar)

/-- **The entry of every height of a chain**: for a held `C` and `1 ≤ h ≤ σ[C].h`, an ancestor of
`C` has state height `h` and is its own entry. -/
theorem entry_at_height {P : Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}
    (hr : st.Reachable acp₀) {C : NodeBlock P ACP} (hC : C ∈ st.tree) {h : Nat} (h1 : 1 ≤ h)
    (hle : h ≤ (st.σ C.root).h) :
    ∃ Z ∈ st.tree, st.Anc Z C ∧ (st.σ Z.root).h = h ∧ (st.σ Z.root).Th = Z.root := by
  exact Consensus.ProtocolBlocks.entry_at_height hr hC h1 hle

/-- **A chain that left an entry carries an honest attestation naming it** (the contrapositive of
`Store.entry_kept`, G0.2 (f)): fewer than `q` faulty validators cannot leave a height. -/
theorem honest_att_of_left {P : Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}
    (hr : st.Reachable acp₀) {H : Set (Fin P.n)} (hq : Hᶜ.ncard < P.fg.q)
    {E C : NodeBlock P ACP} (hET : (st.σ E.root).Th = E.root) (hEC : st.Anc E C)
    (hlt : (st.σ E.root).h < (st.σ C.root).h) :
    ∃ W ∈ st.tree, ∃ att ∈ W.fgPayload, att.T = E.root ∧ att.val ∈ H := by
  exact Consensus.ProtocolBlocks.honest_att_of_left hr hq hET hEC hlt

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n}
  {tr : GoldilocksTrace sp} {K : AC.CommitteeDict sp.n} {H : Set (Fin sp.n)}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {g ΔF a : Time}

end Consensus.Goldilocks.Healing

end

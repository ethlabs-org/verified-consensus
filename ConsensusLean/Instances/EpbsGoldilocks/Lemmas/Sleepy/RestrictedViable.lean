module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ConfWalkDomain
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Certificates
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotViable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Certificates
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.FixedFaults
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.LineViability
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Cache
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Restricted FG viability at a sleepy cast

At an honest cast, a candidate `P` of the cast store whose line above the finalized tip lies in
the frozen voter set `S` has a frozen viable descendant `W`, and every frame block on `P`'s line
is in the frame's viable tree restricted to `S`. Only the rows signed while honest matter: each left
entry above the height `H` has one on its root (`CertRows.left_row`), and the row premise puts that
entry below `P` or below a frozen descendant of `P` (`castWalkDomain_supported`). `P` itself may be
low: a frozen block `T` of its line above `H` replaces it. -/

public section

namespace Consensus.EpbsGoldilocks

open FGProjection.RunCuts Goldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **Restricted FG viability of a candidate's line at a sleepy cast.** At an honest cast whose
frame is the erased cast store `st`, a candidate `P` above the finalized tip, whose line is in
the frozen set `S` (`hLine`), has a frozen viable descendant `W` in `S`, provided a frozen
descendant `T` of `P` is above the height `H` and every honest row above `H` whose target entry is
not below `P` names a target below a frozen descendant of `P` satisfying `good` (`hRow`; `P` and `T`
are good), the witness satisfies `good`;
and every frame block on `P`'s line is in the viable tree restricted to `S`. `G` holds of a row of
each certificate of the store (`hG`); the callers take the rows signed while honest. -/
theorem restricted_viable_line {v : V} {j : Nat}
    {q : Tally (Fintype.card V)}
    {st : Goldilocks.Store (Family.params (Reads.atCut r v (j + 1))).toParams
      (Header (Fintype.card V))}
    (hr : st.Reachable (epbsAC (Family.params (Reads.atCut r v (j + 1)))).genesisPayload)
    {G : FG.Att (Fintype.card V) → Prop} (hG : st.CertRows G)
    (hf : q.frame = eraseFrame st.toFrame)
    {P : Beacon (Fintype.card V)} (hP : P ∈ st.tree) (hFP : st.Anc st.F P)
    {good : Beacon (Fintype.card V) → Prop} (hGood : good P)
    {S : Set (Beacon (Fintype.card V))} {T : Beacon (Fintype.card V)} (hT : T ∈ st.tree)
    (hPT : st.Anc P T) (hTS : eraseBlock T ∈ S) (hGoodT : good T)
    {H : Nat} (hTh : H < (st.σ T.root).h)
    (hLine : ∀ B ∈ st.tree, st.Anc st.F B → st.Anc B P → eraseBlock B ∈ S)
    (hRow : ∀ Y ∈ st.tree, ∀ att ∈ Y.fgPayload,
      G att → H < att.h →
      ∀ E ∈ st.tree, E.root = att.T → ¬ st.Anc E P →
        ∃ W ∈ st.tree, eraseBlock W ∈ S ∧ good W ∧ st.Anc P W ∧ st.Anc E W) :
    ∃ W ∈ st.tree, eraseBlock W ∈ S ∧ good W ∧ st.Anc P W ∧
      eraseBlock W ∈ q.frame.viableHeads ∧
      ∀ B ∈ q.frame.tree, q.frame.Anc q.frame.F B →
        q.frame.Anc B (eraseBlock P) → B ∈ q.frame.viableTree S := by
  obtain ⟨W, hW, hWS, hgW, hPW, hWv⟩ := castWalkDomain_supported hr hP hFP
    (hLine P hP hFP .refl) hT hPT hTS hTh hGood hGoodT fun E hE C hC hET hEh hEC hlt => by
      obtain ⟨Y, hY, -, att, hatt, ⟨hah, haT⟩, hattG⟩ := hG.left_row hr hE hC hEC hlt
      by_cases hEP : st.Anc E P
      · exact Or.inl hEP
      · exact Or.inr (hRow Y hY att hatt hattG (by omega) E hE (haT.trans hET).symm hEP)
  refine ⟨W, hW, hWS, hgW, hPW, hf ▸ hWv, ?_⟩
  rw [hf]
  exact cast_frozen_line hr hP hFP hPW hWS hWv hLine

end Consensus.EpbsGoldilocks

end

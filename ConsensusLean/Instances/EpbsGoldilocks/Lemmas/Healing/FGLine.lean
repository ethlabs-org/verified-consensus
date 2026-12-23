module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.NetService
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Inclusion
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.LocalRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.TreeFrom
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Provenance
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViableHead
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FinalizedCases

public section

/-! # The FG viability step of a line after the reset

If every honest FG attestation released before cut `k` above the reset height names a block
compatible with `P`, the FG store of every node at cut `k` keeps every block `W ⪯ P` above its
finalized tip at height at least the reset height plus one in its viable tree
(`fg_line_viable_step`). The store-level step is `ProtocolBlocks.mem_viableTree_of_line`; the
run supplies reachability and, for every certificate above the reset height, a row that its signer
released before `k`. -/

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

open Goldilocks Model Consensus.EpbsGoldilocks.Family FGProjection FGProjection.RunCuts
  FGProjection.Calls

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- Every FG attestation above height `H` released before cut `k`, whose signer was
honest at the release and at `cut`, names, in every node's store at every cut, only blocks
compatible with `P`. -/
def HonestTargetsOnLineBefore (r : (epbsSystem ep V).Run) (cut : Time) (H : Nat)
    (P : Beacon (Fintype.card V)) (k : Nat) : Prop :=
  ∀ j < k, ∀ w t o, r.2.SendsAt w j t → o ∈ r.2.releasesAt j →
    r.2.point.HonestAt w (max cut t) →
    ∀ a : Goldilocks.FG.Att (Fintype.card V), o.msg = .data (.fg a) → H < a.h →
      ∀ z i, i ≤ r.2.events.length → let st := (Reads.atCut r z i).node.fg
        ∀ X ∈ st.tree, X.root = a.T → ∀ Y ∈ st.tree, Y.root = P.root → st.Anc X Y ∨ st.Anc Y X

theorem honestTargetsOnLineBefore_iff {r : (epbsSystem ep V).Run} {cut : Time} {H : Nat}
    {P : Beacon (Fintype.card V)} {k : Nat} : HonestTargetsOnLineBefore r cut H P k ↔
      ∀ j < k, ∀ w t o, r.2.SendsAt w j t → o ∈ r.2.releasesAt j →
        r.2.point.HonestAt w (max cut t) →
        ∀ a : Goldilocks.FG.Att (Fintype.card V), o.msg = .data (.fg a) → H < a.h →
          ∀ z i, i ≤ r.2.events.length → let st := (Reads.atCut r z i).node.fg
            ∀ X ∈ st.tree, X.root = a.T → ∀ Y ∈ st.tree, Y.root = P.root →
              st.Anc X Y ∨ st.Anc Y X := Iff.rfl

variable {r : (epbsSystem ep V).Run}

/-- In a drained run the reset cut is before the horizon: some event after it is no later than
`z ≤ horizon`. -/
theorem resetCut_le_horizon {g aR : Time} {u : Nat} {z : Time} (hD : DrainedFrom r g rh aR u z) :
    resetCut r g ≤ r.2.horizon := by
  obtain ⟨-, -, -, ⟨-, -, -, ⟨k, -, hk, hkz⟩, -⟩, -, hz⟩ := hD
  exact (hk.trans_le hkz).le.trans hz

/-- **The FG viability step.** If every honest FG attestation released before cut `k` above the
reset height names only blocks compatible with `P`, then at cut `k` the FG store of every node
honest then keeps every `W ⪯ P` above its finalized tip, at height at least the reset height plus
one, in its viable tree. -/
theorem fg_line_viable_step (hv : (epbsSystem ep V).Valid r) {g a : Time} {u : Nat}
    {z : Time}
    (hD : DrainedFrom r g rh a u z) {P : Beacon (Fintype.card V)} (_hP : P ∈ HonestBlocks r)
    (k : Nat) (hk : k ≤ r.2.events.length)
    (hT : HonestTargetsOnLineBefore r (resetCut r g) rh P k) :
    ∀ v, r.2.point.HonestAt v (r.2.cutTime k) →
      let st := (Reads.atCut r v k).node.fg
      ∀ W ∈ st.tree, st.Anc st.F W → st.Anc W P → rh + 1 ≤ (st.σ W.root).h →
        W ∈ st.toFrame.viableTree st.tree := by
  intro v hvh st W hW hF hWP hh
  have hn : 0 < (pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨v⟩
  -- the store is reachable
  have hr : (Reads.atCut r v k).node.fg.Reachable (epbsAC (sp ep r.1 hn)).genesisPayload := by
    have h := fg_reachable r.2 hn (r.2.ownKey v) (offs r.2 hn k)
    change ((runTrace r.2 hn).projFG.state (r.2.ownKey v) (offs r.2 hn k)).1.Reachable _ at h
    rw [state_offs r.2 hn hk, show r.2.key (r.2.ownKey v) = v from
      r.2.key.apply_symm_apply v] at h
    exact h
  have hPt : P ∈ (Reads.atCut r v k).node.fg.tree := by
    rcases Relation.ReflTransGen.cases_tail hWP with he | ⟨_, _, hp⟩
    · exact he ▸ hW
    · exact hp.2.1
  refine ProtocolBlocks.mem_viableTree_of_line hr
      (hD.bound.certRows_atCut hv ⟨hk, hvh⟩) rh (Pb := P)
    (fun Y hY a ha hGa hH E hE hEr => ?_) hW hF hWP hh
  obtain ⟨j, hj, t, x, hs, hx, hxm, hw⟩ := hGa hH
  exact hT j hj _ t x hs hx hw a hxm hH v k hk E hE hEr P hPt rfl

end Consensus.EpbsGoldilocks

end

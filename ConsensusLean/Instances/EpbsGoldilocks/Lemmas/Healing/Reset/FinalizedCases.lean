module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.HeldAgree
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.StoreCache

public section

/-! # Where a finalized block comes from, above a height

A store that an honest node reads has its justified block named by a row above the height `h`, or
its finalized block is below every block higher than `h` of every such store. The proofs that put a
finalized block on a line start from these two cases. They hold for every quorum rule. -/

namespace Consensus.EpbsGoldilocks

open Goldilocks Model FGProjection.RunCuts

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

theorem HealthyFor.heldCertsAgree {g : Time} (h : HealthyFor r g) : HeldCertsAgree r :=
  heldCertsAgree_iff.2 fun hn => (h.quorum hn).agree

/-- **A row above `h` names the justified block, or the finalized block is below every higher
block** that an honest node reads. The certificates of the store have rows in `G`. -/
theorem HonestStore.finalized_cases (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) (hA : HeldCertsAgree r) {hn : 0 < (pubOf r.1).n}
    {st : Goldilocks.Store (sp ep r.1 hn).toParams (Header (Fintype.card V))}
    (hs : HonestStore r r.2.horizon st) {G : FG.Att (Fintype.card V) → Prop} (hG : st.CertRows G)
    (h : Nat) :
    (∃ Y ∈ st.tree, ∃ a ∈ Y.fgPayload, G a ∧ h < a.h ∧ a.T = st.J.root) ∨
      ∀ st' : Goldilocks.Store (sp ep r.1 hn).toParams (Header (Fintype.card V)),
        HonestStore r r.2.horizon st' → ∀ B ∈ st'.tree, h < (st'.σ B.root).h →
          st'.Anc st.F B := by
  by_cases hj : h + 1 ≤ st.hj
  · exact Or.inl (ProtocolBlocks.J_honest_att (honestStore_iff.1 hs).1 hG hj)
  refine Or.inr fun st' hs' B hB hh => ?_
  have held {S : Goldilocks.Store (sp ep r.1 hn).toParams (Header (Fintype.card V))}
      (hS : HonestStore r r.2.horizon S) : S.tree ⊆ HeldBlocks r := by
    obtain ⟨-, y, n, -, -, -, -, -, -, hsub⟩ := honestStore_iff.1 hS
    exact fun _ hX => mem_heldBlocks.2 ⟨y, n, hsub hX⟩
  exact ProtocolBlocks.F_anc_of_hj_lt_of_safe (honestStore_iff.1 hs).1 (honestStore_iff.1 hs').1
    (held_coherent r hv hnc subset_rfl) (held hs) (held hs') (hs.agree (heldCertsAgree_iff.1 hA hn) hs') hB (by omega)

/-- The store of a node honest at the cut. -/
theorem HonestCut.honestStore (hv : (epbsSystem ep V).Valid r) {hn : 0 < (pubOf r.1).n} {y : V}
    {n : Nat} (hy : HonestCut r y n) :
    HonestStore r r.2.horizon (hn := hn) (Reads.atCut r y n).node.fg := by
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  exact honestStore_atCut hy.1 (laws.cutTime_zero ▸ laws.cutTime_mono 0 n (Nat.zero_le _) hy.1)
    (laws.cutTime_le_horizon n hy.1) (fun k hk => laws.cutTime_mono (k + 1) n hk hy.1) hy.2

/-- **The two cases at a cut of an honest node**: an attestation above the reset height names the
justified block, and its signer released it before the cut, after the reset cut and while honest; or
the finalized block is below every block above the reset height that an honest node holds. -/
theorem ResetBound.finalized_cases (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) (hA : HeldCertsAgree r) {g : Time} {h : Nat}
    (hb : ResetBound r g h r.2.horizon) {y : V} {n : Nat} (hy : HonestCut r y n) :
    (∃ j < n, ∃ t o a, r.2.SendsAt (r.2.key a.val) j t ∧ o ∈ r.2.releasesAt j ∧
        o.msg = .data (.fg a) ∧ r.2.point.HonestAt (r.2.key a.val) (evtTime r j) ∧
        resetCut r g < evtTime r j ∧ h < a.h ∧ a.T = (Reads.atCut r y n).node.fg.J.root) ∨
      ∀ x i, HonestCut r x i → ∀ B ∈ (Reads.atCut r x i).node.fg.tree,
        h < ((Reads.atCut r x i).node.fg.σ B.root).h →
          (Reads.atCut r x i).node.fg.Anc (Reads.atCut r y n).node.fg.F B := by
  have hn : 0 < (pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨y⟩
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hG := lateRows_iff.1 hb.rows y n (r.2.cutTime n) hy.1
    (laws.cutTime_zero ▸ laws.cutTime_mono 0 n (Nat.zero_le _) hy.1)
    (laws.cutTime_le_horizon n hy.1) (fun k hk => laws.cutTime_mono (k + 1) n hk hy.1) hy.2
  rcases (hy.honestStore hv (hn := hn)).finalized_cases hv hnc hA hG h with
    ⟨Y, -, a, -, ha, hah, haT⟩ | hlow
  · obtain ⟨j, hj, hs, hjh, hjr⟩ := ha hah
    obtain ⟨t, o, h1, h2, h3⟩ := signAt_released hs
    exact Or.inl ⟨j, hj, t, o, a, h1, h2, h3, hjh, hjr, hah, haT⟩
  · exact Or.inr fun x i hx B hB hh => hlow _ (hx.honestStore hv) B hB hh

end Consensus.EpbsGoldilocks

end

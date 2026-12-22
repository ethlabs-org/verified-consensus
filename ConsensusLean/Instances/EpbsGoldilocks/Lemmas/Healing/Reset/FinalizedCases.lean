module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.HeldAgree
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.EventRows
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

theorem HealthyFor.certsAgree {g : Time} (h : HealthyFor r g) : HeldCertsAgree r :=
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

/-- A reachable part of the store of a node honest at the cut. -/
theorem HonestCut.honestStore_of_subset (hv : (epbsSystem ep V).Valid r) {hn : 0 < (pubOf r.1).n}
    {y : V} {n : Nat} (hy : HonestCut r y n)
    {st : Goldilocks.Store (sp ep r.1 hn).toParams (Header (Fintype.card V))}
    (hst : st.Reachable (epbsAC (sp ep r.1 hn)).genesisPayload)
    (hsub : st.tree ⊆ (Reads.atCut r y n).node.fg.tree) : HonestStore r r.2.horizon st := by
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  exact honestStore_iff.2 ⟨hst, y, n, r.2.cutTime n, hy.1,
    laws.cutTime_zero ▸ laws.cutTime_mono 0 n (Nat.zero_le _) hy.1,
    laws.cutTime_le_horizon n hy.1, fun k hk => laws.cutTime_mono (k + 1) n hk hy.1, hy.2, hsub⟩

/-- Some event before `n` releases the attestation `a`; its signer was honest then and at the reset
cut. -/
abbrev ReleasedBefore (r : (epbsSystem ep V).Run) (g : Time) (n : Nat)
    (a : FG.Att (Fintype.card V)) : Prop :=
  ∃ j < n, ∃ t o, r.2.SendsAt (r.2.key a.val) j t ∧ o ∈ r.2.releasesAt j ∧
    o.msg = .data (.fg a) ∧ r.2.point.HonestAt (r.2.key a.val) (max (resetCut r g) t)

/-- **The rows of a store at a cut** of an honest node: every certificate above the reset height has
a row that its signer released before the cut. -/
theorem ResetBound.certRows_atCut (hv : (epbsSystem ep V).Valid r) {g : Time} {h : Nat}
    (hb : ResetBound r g h r.2.horizon) {y : V} {n : Nat} (hy : HonestCut r y n) :
    (Reads.atCut r y n).node.fg.CertRows fun a => h < a.h → ReleasedBefore r g n a := by
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  refine (lateRows_iff.1 hb.rows y n (r.2.cutTime n) hy.1
    (laws.cutTime_zero ▸ laws.cutTime_mono 0 n (Nat.zero_le _) hy.1)
    (laws.cutTime_le_horizon n hy.1) (fun k hk => laws.cutTime_mono (k + 1) n hk hy.1)
    hy.2).mono fun _ _ a _ ha hah => ?_
  obtain ⟨j, hj, hs, hjh, hjr⟩ := ha hah
  obtain ⟨t, o, h1, h2, h3⟩ := signAt_released hs
  have ht : evtTime r j = t := by
    rcases h1 with he | ⟨_, he⟩ <;> (simp only [evtTime, Model.Run.cutTime, he]; rfl)
  exact ⟨j, hj, t, o, h1, h2, h3, by rwa [← ht, max_eq_right hjr.le]⟩

/-- `ResetBound.certRows_inEvent` for a height with its facts through the horizon. -/
theorem ResetBound.certRows_before (hv : (epbsSystem ep V).Valid r) {g : Time} {h : Nat}
    (hb : ResetBound r g h r.2.horizon) {y : V} {j : Nat} (hj : j < r.2.events.length)
    (hy : r.2.point.HonestAt y (r.2.cutTime (j + 1)))
    {st : Goldilocks.Store (Family.params (Reads.atCut r y (j + 1))).toParams
      (Header (Fintype.card V))}
    (hst : st.Reachable (epbsAC (Family.params (Reads.atCut r y (j + 1)))).genesisPayload)
    (hsub : st.tree ⊆ (Reads.atCut r y (j + 1)).node.fg.tree) :
    st.CertRows fun a => h < a.h → ReleasedBefore r g j a :=
  hb.certRows_inEvent hv hj (((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r
    hv).cutTime_le_horizon (j + 1) hj) hy hst hsub

/-- **The two cases of a finalized block**, for a part `st` of the store of a node honest at a cut
whose certificates above `h` have rows in `G`: such a row names the justified block; or the finalized
block is below every block above `h` that an honest node holds. -/
theorem finalized_cases (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) (hA : HeldCertsAgree r) {y : V}
    {k : Nat} (hy : HonestCut r y k)
    {st : Goldilocks.Store (Family.params (Reads.atCut r y k)).toParams (Header (Fintype.card V))}
    (hst : st.Reachable (epbsAC (Family.params (Reads.atCut r y k))).genesisPayload)
    (hsub : st.tree ⊆ (Reads.atCut r y k).node.fg.tree) {h : Nat}
    {G : FG.Att (Fintype.card V) → Prop} (hG : st.CertRows fun a => h < a.h → G a) :
    (∃ a, h < a.h ∧ a.T = st.J.root ∧ G a) ∨
      ∀ x i, HonestCut r x i → ∀ B ∈ (Reads.atCut r x i).node.fg.tree,
        h < ((Reads.atCut r x i).node.fg.σ B.root).h →
          (Reads.atCut r x i).node.fg.Anc st.F B := by
  have hn : 0 < (pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨y⟩
  rcases (hy.honestStore_of_subset hv (hn := hn) hst hsub).finalized_cases hv hnc hA hG h with
    ⟨_, -, a, -, ha, hah, haT⟩ | hlow
  · exact Or.inl ⟨a, hah, haT, ha hah⟩
  · exact Or.inr fun x i hx B hB hh =>
      hlow _ (hx.honestStore_of_subset hv (reachable_atCut x i) fun _ h => h) B hB hh

/-- `ResetBound.finalized_cases` at a cut. -/
theorem ResetBound.finalized_cases_atCut (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) (hA : HeldCertsAgree r) {g : Time} {h : Nat}
    (hb : ResetBound r g h r.2.horizon) {y : V} {n : Nat} (hy : HonestCut r y n) :
    (∃ a, h < a.h ∧ a.T = (Reads.atCut r y n).node.fg.J.root ∧ ReleasedBefore r g n a) ∨
      ∀ x i, HonestCut r x i → ∀ B ∈ (Reads.atCut r x i).node.fg.tree,
        h < ((Reads.atCut r x i).node.fg.σ B.root).h →
          (Reads.atCut r x i).node.fg.Anc (Reads.atCut r y n).node.fg.F B :=
  finalized_cases hv hnc hA hy (reachable_atCut y n) (fun _ h => h) (hb.certRows_atCut hv hy)

end Consensus.EpbsGoldilocks

end

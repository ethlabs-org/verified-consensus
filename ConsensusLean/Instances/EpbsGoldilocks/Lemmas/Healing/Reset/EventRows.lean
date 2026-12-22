module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.LocalRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Height
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.FinalizedComparable
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.HeldCertificates
import ConsensusLean.Lemmas.Model.Laws

public section

/-! # The rows of a store inside an event -/

namespace Consensus.EpbsGoldilocks

open Goldilocks Model FGProjection.RunCuts

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **The rows of a store inside event `j`** (a cast store, or a store before a call): it holds only
blocks that its node, honest at the event, holds after it. Every certificate above the reset height
has a row that its signer released before event `j`. The signer was honest at the release and at the
reset cut. -/
theorem ResetBound.certRows_inEvent (hv : (epbsSystem ep V).Valid r) {g : Time} {h : Nat} {b : Time}
    (hb : ResetBound r g h b) {y : V} {j : Nat} (hj : j < r.2.events.length)
    (hjb : r.2.cutTime (j + 1) ≤ b) (hy : r.2.point.HonestAt y (r.2.cutTime (j + 1)))
    {st : Goldilocks.Store (Family.params (Reads.atCut r y (j + 1))).toParams
      (Header (Fintype.card V))}
    (hst : st.Reachable (epbsAC (Family.params (Reads.atCut r y (j + 1)))).genesisPayload)
    (hsub : st.tree ⊆ (Reads.atCut r y (j + 1)).node.fg.tree) :
    st.CertRows fun a => h < a.h → ∃ j' < j, ∃ t o, r.2.SendsAt (r.2.key a.val) j' t ∧
      o ∈ r.2.releasesAt j' ∧ o.msg = .data (.fg a) ∧
        r.2.point.HonestAt (r.2.key a.val) (max (resetCut r g) t) := by
  have hn : 0 < (pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨y⟩
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have time {w : V} {k : Nat} {t : Time} (hs : r.2.SendsAt w k t) : evtTime r k = t := by
    rcases hs with he | ⟨_, he⟩ <;> (simp only [evtTime, Model.Run.cutTime, he]; rfl)
  have mono {m n : Nat} (hmn : m ≤ n) (hn : n ≤ r.2.events.length) :
      r.2.cutTime m ≤ r.2.cutTime n := laws.cutTime_mono m n hmn hn
  have hG := lateRows_iff.1 hb.rows y (j + 1) (r.2.cutTime (j + 1)) hj
    (laws.cutTime_zero ▸ mono (Nat.zero_le _) hj) hjb (fun k hk => mono hk hj) hy
  refine (hG.of_subset hst (reachable_atCut y (j + 1)) hsub).mono fun Z hZ a ha hGa hah => ?_
  obtain ⟨i, hi, hs, hih, hir⟩ := hGa hah
  obtain ⟨t, o, h1, h2, h3⟩ := signAt_released hs
  have ht : t = evtTime r i := (time h1).symm
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
  · exact ⟨i, hi, t, o, h1, h2, h3, by rwa [ht, max_eq_right hir.le]⟩
  · obtain ⟨j', hj', t', o', h1', h2', h3'⟩ :=
      held_att_released_before_of_cut hv hn hj (hsub hZ) ha hih
    refine ⟨j', hj', t', o', h1', h2', h3', fun hf => hih (r.2.point.faultyAt_mono ?_ hf)⟩
    exact max_le hir.le (time h1' ▸ mono (Nat.succ_le_succ hj'.le) hj)

end Consensus.EpbsGoldilocks
end

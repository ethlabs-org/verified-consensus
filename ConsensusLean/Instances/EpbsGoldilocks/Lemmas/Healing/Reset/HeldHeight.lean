module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Height
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.LocalRun
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.QuorumFacts
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedRows
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.HeldCertificates

public section

/-! # The held height under any quorum rule

`FaultyFail` on the FG projection of an ePBS run gives each certificate a row that its signer signed
while honest. A signer honest at the signing cannot sign above `heldHeight` by the reset cut, so the
row is signed after it. The signer may turn faulty later, also before the reset cut's relay ends. -/

namespace Consensus.EpbsGoldilocks

open Goldilocks Model Family FGProjection FGProjection.RunCuts FGProjection.Calls

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

variable {r : (epbsSystem ep V).Run} {g : Time}

/-- **The held height under any quorum rule**: `FaultyFail` through `b`, and one node honest at the
reset cut. -/
theorem resetBound_heldHeight (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) (hn : 0 < (pubOf r.1).n) {b : Time}
    (hfail : FaultyFail (runTrace r.2 hn) (honestAt r.2) b)
    (hne : ∃ v, r.2.point.HonestAt v (resetCut r g)) :
    ResetBound r g (heldHeight r g) b where
  attained := heldHeight_attained hne
  held := heldBelow_iff.2 fun _ hx => hmax_le_heldHeight resetCut_nonneg le_rfl le_rfl hx
  rows := by
    refine lateRows_iff.2 fun y n t hnl ht0 htb hle hy =>
      (certRows_atCut_of_time hv hnc hfail hnl ht0 htb hle hy).mono fun Z _ a _ hs hh => ?_
    obtain ⟨e, hen, hS, hSH⟩ := honestRow_iff.1 hs
    have hel := hen.trans_le hnl
    have laws := (sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
    have h0 : 0 ≤ evtTime r e :=
      laws.cutTime_zero ▸ laws.cutTime_mono 0 (e + 1) (Nat.zero_le _) hel
    refine ⟨e, hen, hS, hSH, lt_of_not_ge fun hle' => absurd ?_ (not_le.2 hh)⟩
    exact (signAt_height_le_post hS).trans (hmax_le_heldHeight
      h0 hle' (Nat.le_findGreatest hel le_rfl) hSH)

/-- The heal point is after the reset cut. -/
theorem resetCut_le_heal (hT : 3 * ep.fgSlots ≤ ep.timeout) (X : ℕ+) (cap : Capability) :
    resetCut r g ≤ (epbsSystem ep V).heal (epbsContract ep) cap X g r := by
  have h := resetCoeff_fits ep X cap hT
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have h4 : 0 < 4 * r.1.ΔAC := mul_pos (by decide) hΔ
  have hd : (max g 0) / (4 * r.1.ΔAC) * (4 * r.1.ΔAC) ≤ max g 0 :=
    Int.ediv_mul_le _ h4.ne'
  have h0 : 0 ≤ (max g 0) / (4 * r.1.ΔAC) := Int.ediv_nonneg (le_max_right _ _) h4.le
  have hc : (12 : Time) ≤ ((epbsContract ep).params.heal cap X : Time) := by
    exact_mod_cast (by omega : 12 ≤ (epbsContract ep).params.heal cap X)
  have hm := mul_le_mul_of_nonneg_right hc hΔ.le
  change 4 * r.1.ΔAC * (((max g 0) / (4 * r.1.ΔAC)).toNat + 3 : Nat) ≤
    max g 0 + ((epbsContract ep).params.heal cap X : Time) * r.1.ΔAC
  push_cast
  rw [Int.toNat_of_nonneg h0]
  linarith

/-- **A healthy run has the facts of the reset proofs at the held height**, once a node is honest
at a time after the reset cut. -/
theorem HealthyFor.resetBound (h : HealthyFor r g) (hc : CleanRun r) {v : V} {t : Time}
    (ht : resetCut r g ≤ t) (hv : r.2.point.HonestAt v t) :
    ResetBound r g (heldHeight r g) r.2.horizon :=
  have hn : 0 < (pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨v⟩
  resetBound_heldHeight hc.1 hc.2 hn (h.quorum hn).faulty
    ⟨v, fun hf => hv (r.2.faultyAt_mono ht hf)⟩

end Consensus.EpbsGoldilocks

end

module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Pivot.ProposalReceipt
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.HeldRoots
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC

public section

/-! # Root comparison for independently honest held targets -/

namespace Consensus.Goldilocks.Healing.Growing.ProposalImpl

open AC (ACParams Payload)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {g ΔF a b : Time}
variable {hold : Time}

set_option linter.unusedVariables false in
/-- The held-target proposal root for a target compatible with the earlier high origins
and, under the high-source cover, the healed members up to the slot of the call. -/
theorem held_target_proposal_root_before_covered_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {p : Fin sp.n} {i u : Nat} (hpH : p ∈ H (tr.time i))
    {B : AC.Blk sp.n (List (FG.Att sp.n))}
    {ell : ACLabel (goldilocksNode sp)}
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hci : tr.projAC.CallAt p i ell) (hcall : ell.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ell.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts u) (hib : tr.time i ≤ b)
    (hheld : Anc (tr.HonestBlocksAt H) ell.frame.F B → B ∈ ell.frame.tree)
    (hseed : ∃ v q m S, HighOrigin tr H g v q m S ∧ tr.time q < sp.ts u ∧
      Compatible (tr.HonestBlocksAt H) B S)
    (hcompare : ResetPremisesUpTo.CompatibleWithOrigins tr H g a b i (sp.slot (tr.time i)) B) :
    Compatible (tr.HonestBlocksAt H) ell.frame.F B := by
  by_cases hlow : (tr.state p i).fg.hj ≤ HZ tr H g
  · obtain ⟨v, q, m, S, hS, hqt, hBS⟩ := hseed
    rw [Outcome.frame_of_call hp.run hpH hci]
    exact Compose.Growing.compatible_of_anc_left
      (Compose.Growing.honest_blocks_coherent hp.run hp.noColl)
      (hp.low_finalized_below_origin_at (hp.run.time_nonneg i)
        (fun _ hk => hp.run.time_mono hk.le) hpH hib hlow hS (hqt.le.trans (hti ▸ hib))) hBS.symm
  · exact hp.high_J_root_at_call_before_covered_at hpH hib hci (by omega) hcompare

end Consensus.Goldilocks.Healing.Growing.ProposalImpl

end

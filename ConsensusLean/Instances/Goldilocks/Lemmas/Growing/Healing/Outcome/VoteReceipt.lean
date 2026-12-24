module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.HighOriginSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.OriginLabel
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Pivot.VoterReceipt
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.HealingCut

public section

/-! # A high origin reaches a later voter

A high origin is below a raw fast lock of its writer, honest at the write; the ancestors of a raw
write are in the later voter's frozen tree (`raw_writer_voterBlockTree_before_at`).
-/

namespace Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo

open AC (ACParams Payload)
open ProposalImpl

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {g ΔF a b : Time}
variable {hold : Time}

set_option linter.unusedVariables false in
/-- A high origin is in a later honest cast's voter tree whenever its finalized cache
is below that origin. There is no retained-vote induction dependency. -/
theorem high_origin_held_at_vote_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {x y : Fin sp.n} {i j k : Nat} {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (ho : HighOrigin tr H g x i j B) (hib : tr.time i ≤ b)
    (hy : y ∈ H (tr.time k))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y k ell e) (hkb : tr.time k ≤ b)
    (hj : j < e.msg.slot) (hF : Anc (tr.HonestBlocksAt H) ell.frame.F B) :
    B ∈ AC.voterBlockTree sp e.readPoint ell.frame e.msg.slot := by
  have hlab := hp.cutZ_le_ts_of_highOrigin_at ho
  obtain ⟨_, D, _, _, hfl, hBD⟩ := highOrigin_raw_head_at hp.run hp.noColl ho
  exact raw_writer_voterBlockTree_before_at hp (hp.run.antitone (le_max_right _ _) ho.1) hy
    (Or.inr hfl) hBD (by linarith [ProtocolBlocks.lt_cutZ sp g, sp.toParams.hΔ]) hc hj hF

end Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo

end

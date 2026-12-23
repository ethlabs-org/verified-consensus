module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.VoteRelay
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.HighOriginSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.OriginLabel
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Pivot.VoterReceipt
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Arith

public section

/-! # A high origin reaches the vote freeze

A high origin is below a raw fast lock of its writer, honest at the write; the ancestors of a raw
write are in the later voter's frozen tree (`raw_writer_voterBlockTree_before_at`).
-/

namespace Consensus.Goldilocks.Healing.Growing.KernelProof

open AC (ACParams Payload)
open ProposalImpl

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {g ΔF a b : Time}
variable {hold : Time}

set_option linter.unusedVariables false in
/-- A block above a high origin is held at the later vote's freeze. -/
theorem high_origin_frozen_head_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {x y : Fin sp.n} {r l k : Nat} {O : AC.Blk sp.n (List (FG.Att sp.n))}
    (ho : HighOrigin tr H g x r l O) (hrb : tr.time r ≤ b)
    (hy : y ∈ H (tr.time k))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y k ell e) (hl : l < e.msg.slot)
    (hFO : Anc (tr.HonestBlocksAt H) ell.frame.F O) :
    ∃ D ∈ AC.voterBlockTree sp e.readPoint ell.frame e.msg.slot,
      Anc (tr.HonestBlocksAt H) O D := by
  have hlab := hp.cutZ_le_ts_of_highOrigin_at ho
  obtain ⟨_, D, _, _, hfl, hOD⟩ := highOrigin_raw_head_at hp.run hp.noColl ho
  exact ⟨O, raw_writer_voterBlockTree_before_at hp (hp.run.antitone (le_max_right _ _) ho.1) hy
    (Or.inr hfl) hOD (by linarith [ProtocolBlocks.lt_cutZ sp g, sp.toParams.hΔ]) hc hl hFO, .refl⟩

end Consensus.Goldilocks.Healing.Growing.KernelProof

end

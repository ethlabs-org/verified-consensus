module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Pivot.OldSources
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Pivot.Relay
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.Frames
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.OriginLabel
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.HighOriginSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Pivot.RawReceipt
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Arith

public section

/-! # Receipt of historical high origins at proposals

A high origin is below a raw fast lock of its writer, honest at the write; the ancestors of a raw
write are held at a later slot's proposal (`raw_writer_held_at_slot_start_at`).
-/

namespace Consensus.Goldilocks.Healing.Growing.ProposalImpl

open AC (ACParams Payload)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {g ΔF a b : Time}
variable {hold : Time}

set_option linter.unusedVariables false in
/-- Earlier high origins are held at an actual proposal, or below its finalized cache. -/
theorem proposal_holds_old_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {p : Fin sp.n} {i u : Nat} (hpH : p ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)}
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hci : tr.projAC.CallAt p i ell) (hcall : ell.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ell.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts u) (hib : tr.time i ≤ b)
    {x : Fin sp.n} {r l : Nat} {O : AC.Blk sp.n (List (FG.Att sp.n))}
    (ho : HighOrigin tr H g x r l O) (hrt : tr.time r < sp.ts u) :
    O ∈ ell.frame.tree ∨ Anc (tr.HonestBlocksAt H) O ell.frame.F := by
  have hrb : tr.time r ≤ b := hrt.le.trans (hti ▸ hib)
  have hcmp := finalized_compatible_high_origin_at hp hpH hib ho hrb
  rw [show (tr.state p i).fg.F = ell.frame.F by rw [Outcome.frame_of_call hp.run hpH hci]; rfl]
    at hcmp
  refine hcmp.imp_left fun hFO => ?_
  have hlab := hp.cutZ_le_ts_of_highOrigin_at ho
  obtain ⟨_, D, _, _, hfl, hOD⟩ := highOrigin_raw_head_at hp.run hp.noColl ho
  exact raw_writer_held_at_slot_start_at hp (hp.run.antitone (le_max_right _ _) ho.1) hpH
    (Or.inr hfl) hOD
    (by linarith [ProtocolBlocks.lt_cutZ sp g, sp.toParams.hΔ])
    (label_lt_of_old_at hp.run ho hrt) hci hti hib hFO

end Consensus.Goldilocks.Healing.Growing.ProposalImpl

end

module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Pivot.Relay
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.VoteFrozen
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.VoteFrame
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Relay
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Historical acceptance reaches an honest voter's freeze

The sender is honest only at acceptance. The recipient's prefix supplies its
restart and block-stamp laws; the growing service supplies the cross-node relay.
-/

namespace Consensus.Goldilocks.Healing.Growing.KernelProof

open AC (ACParams Payload)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {g ΔF a b : Time}
variable {hold : Time}

/-- A historical acceptance before `t_s + 2Δ` reaches every later-slot honest vote's freeze. -/
theorem relay_mem_voterBlockTree_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {w y : Fin sp.n} {kw i s : Nat} {W : AC.Blk sp.n (List (FG.Att sp.n))}
    (hw : w ∈ H (tr.time kw)) (hkw : tr.projAC.AcceptAt w kw W)
    (hg : g ≤ tr.time kw) (hkwt : tr.time kw < sp.ts s + 2 * sp.Δ)
    (hy : y ∈ H (tr.time i)) {ell : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hc : AC.CastAt tr.projAC y i ell e)
    (hs : s + 1 ≤ e.msg.slot) (hF : Anc (tr.HonestBlocksAt H) ell.frame.F W) :
    W ∈ AC.voterBlockTree sp e.readPoint ell.frame e.msg.slot := by
  have hac := Compose.Growing.goldilocks_ac_projection_from hp.run hp.noColl
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  obtain ⟨u, hu⟩ : ∃ u, e.msg.slot = u + 1 := ⟨e.msg.slot - 1, by omega⟩
  obtain ⟨hrs, hti⟩ := Compose.Growing.honest_vote_restarts_at hp.run hp.noColl hy hc hu
  have hsu : sp.ts s ≤ sp.ts u := (AC.ts_le_iff sp).2 (by omega)
  have hdl : ∀ k ≤ i, tr.projAC.deadline y k (tr.time kw) < sp.ts u + 3 * sp.Δ := by
    intro k hk
    have h₁ := Compose.ac_deadline_le_of_restarts
      (fun k' hk' hr' => hrs k' (hk'.trans hk) hr') (tr.time kw)
    have h₂ : max (tr.time kw) (sp.ts u) < sp.ts u + 2 * sp.Δ := max_lt (by linarith) (by linarith)
    change tr.projAC.deadline y k (tr.time kw) ≤ max (tr.time kw) (sp.ts u) + sp.Δ at h₁
    linarith
  obtain ⟨k, hk, hacc, hkt⟩ := hp.frame_relay_at hw hkw hg hy hc.1
    (by linarith [hdl i le_rfl]) hF
  rw [hu]
  exact Compose.Growing.SleepyKernel.accepted_voter_tree_at hac hy hc hu
    ((Compose.Growing.frameIn_at hp.run hp.noColl hy hc.1).2
      (Compose.Growing.mem_tree_of_acceptAt_at hp.run hp.noColl hy hacc hk hc.1 hF))
    (Or.inr ⟨k, hacc, hkt.trans (hdl k hk)⟩) hF

end Consensus.Goldilocks.Healing.Growing.KernelProof

end

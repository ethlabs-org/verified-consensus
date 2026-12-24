module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.FrozenFrame
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.Relay
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.ResetSuppliers
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Agree
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FreshVotesRelay
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Local

public section

/-! # The operational proposal's view agrees with the voter's, under growing faults

`reset_views_agree_at`: the proposal's view and a slot-`(s+1)` voter's merged view
agree on common held targets, for a proposer honest through `t_{s+1} + hold` and a voter honest
at its cast. -/

namespace Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo

open AC (ACParams Payload)
open Regimes.Growing (hold)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n} {g ΔF a b : Time}
variable {fgHold : Time}

/-- The operational proposal's view and a slot-`(s+1)` voter's merged view agree on common held
targets, for a proposer honest through `t_{s+1} + hold` and a voter honest at its cast. -/
theorem reset_views_agree_at {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK fgHold)
    {p y : Fin sp.n} {k i j s : Nat} {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hpH : p ∈ H (sp.ts (s + 1 : Nat) + hold sp)) (hdesignated : p = proposer (s + 1))
    (_hactual : tr.ProposesAt p k P) (hPs : P.slot = s + 1)
    {ellp elly : ACLabel (goldilocksNode sp)}
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hci : tr.projAC.CallAt p i ellp) (hcall : ellp.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ellp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts (s + 1 : Nat)) (hpay : P.acPayload = pay)
    (hy : y ∈ H (tr.time j)) {e : AC.Em sp (List (FG.Att sp.n))}
    (hcy : AC.CastAt tr.projAC y j elly e) (hes : e.msg.slot = s + 1)
    (hdeadline : tr.time j = sp.ts (s + 1 : Nat) + sp.Δ)
    (hib : tr.time i ≤ b) (hjb : tr.time j ≤ b)
    (hPy : P ∈ elly.frame.tree) (hg : AC.gbar g ≤ sp.ts s)
    (hgi : AC.gbar g + 2 * sp.Δ ≤ tr.time i)
    (hgj : AC.gbar g + 2 * sp.Δ ≤ tr.time j)
    (hjoi : sp.ts (sp.slot (AC.gbar g) + 1 : Nat) + sp.Δ ≤ tr.time i)
    (hjoj : sp.ts (sp.slot (AC.gbar g) + 1 : Nat) + sp.Δ ≤ tr.time j) :
    AC.equivocators (AC.View.ofLists pay).votes =
        AC.equivocators (AC.mergedVoteView sp e.readPoint elly.frame (s + 1)).votes ∧
      AC.voters (AC.View.ofLists pay).votes =
        AC.voters (AC.mergedVoteView sp e.readPoint elly.frame (s + 1)).votes ∧
      ∀ X ∈ ellp.frame.tree, X ∈ elly.frame.tree →
        AC.supporters ellp.frame (AC.View.ofLists pay) s X =
          AC.supporters elly.frame (AC.mergedVoteView sp e.readPoint elly.frame (s + 1)) s X := by
  have hstep := le_add_of_nonneg_right (a := sp.ts (s + 1 : Nat)) sp.toParams.hΔ.le
  have hpi : p ∈ H (tr.time i) := hp.run.antitone (hti.trans_le hstep) hpH
  apply AC.Growing.view_agree (Compose.Growing.goldilocks_ac_projection_from hp.run hp.noColl)
    (hp.run.antitone (max_le (hti.trans_le hstep) hdeadline.le) hpH) hy hdesignated
    ⟨hci, hcall, d, hd⟩ hti hcy hes ⟨P, hPy, hPs, hpay⟩ hdeadline
    (KernelProof.reset_syncACAt hp ((AC.le_gbar g).trans hg))
  · intro B hB _ hstamp hF
    exact hp.reset_frozen_frame_at hpi hy hci hti hcy hib hgi hjoi hB hstamp hF
  · intro v hv B hB hBr hF
    rcases frame_block_acceptance_at hp.run hpi hci hB with rfl | ⟨q, hqi, hpq, hacc⟩
    · have hd := hp.run.time_nonneg j
      have hle : ∀ q < j, tr.time q ≤ tr.time j := fun q hq => hp.run.time_mono hq.le
      rw [Outcome.frame_of_call hp.run hy hcy.1] at hF ⊢
      exact Compose.Growing.frame_mem_of_tree_at hp.run hp.noColl hd hy hle
        (ProtocolBlocks.genesis_mem (fg_reachable_at hp.run hd hle hy)) hF
    · refine Outcome.accept_mem_frame hp hpq hy hacc hcy.1 hjb hgj hjoj ?_ hF
      linarith [hp.run.time_mono hqi.le]

end Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo

end

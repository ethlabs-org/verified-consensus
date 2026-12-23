module
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.UpdateReadAfter
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.ReportCover
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.OperationalUnanimous
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.UpdateCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectionCover
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.Seed
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Local
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.UpdateSlot
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Lemmas.Model.Constant
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.FloorUpdate

public section

/-! # The operational proposal's fresh locks and reads under growing faults

After the drain, the operational proposal of a slot reaches every honest reader's confirmed read:

* `operational_update_fresh_lock_at`: every update of the post-drain operational proposal `P` of
  slot `u`, by a node honest at it, writes the fresh fast lock `(P, u, true, e)`, `e ≥ u + 2`;
* `operational_proposal_read_after_at`: with those locks, every reader honest at `t_u + 6Δ` holds
  `P` under its confirmed read at the first cut after it (`operational_update_read_after_at`).

Each node is honest at its own cut or read; ancestry is in the blocks held while honest. -/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {g ΔF a b : Time}
variable {hold : Time}

/-- **The fresh fast lock at an actual update.** Every update of slot `u` after the drain, by a
node honest at it, writes `(P, u, true, e)` for the actual designated proposal `P` of slot `u`,
whose proposer is honest through `t_u + Δ`, with an expiry `e ≥ u + 2`. -/
theorem operational_update_fresh_lock_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {p : Fin sp.n} {k u : Nat} {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hhold : p ∈ H (sp.ts u + sp.Δ)) (hdesignated : p = proposer u)
    (hactual : tr.ProposesAt p k P) (hPs : P.slot = u) (hR : drainTime sp a ≤ sp.ts u)
    (hgu : AC.gbar g + 4 * sp.Δ ≤ sp.ts u) (hTb : sp.ts u + 6 * sp.Δ ≤ b)
    {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j)) {ell : ACLabel (goldilocksNode sp)}
    (hup : AC.UpdateAt tr.projAC y j u ell) :
    ∃ e, u + 2 ≤ e ∧ (⟨P.root, u, true, e⟩ : AC.Lock) ∈ (tr.projAC.post j).locks := by
  have hΔ := sp.toParams.hΔ
  have ht : tr.time j = sp.ts u + 6 * sp.Δ := hup.2.2.1
  obtain ⟨hPt, hconf, hnv, hfast, hpost, -⟩ :=
    operational_update_selection_proof_at hp hhold hdesignated hactual hPs hR hgu hTb hy hup
  have hrun := hp.run
  have hj0 := hrun.time_nonneg j
  have hle : ∀ q < j, tr.time q ≤ tr.time j := fun q hq => hrun.time_mono hq.le
  have hframe := Compose.Growing.frame_of_projAC_at hrun hy hup.1
  have hPj : P ∈ (Node.frame (tr.state y j)).tree := hframe ▸ hPt
  have hPU : P ∈ tr.HonestBlocksAt H := ⟨y, j, tr.time j, hj0, hle, hy, hPj.1⟩
  have hun : ∀ z q e, z ∈ H (tr.time q) → AC.VoteAt tr.projAC z q e → tr.time q ≤ b →
      e.msg.slot = u → e.msg.head = P.root := fun z q e hz hv hqb hs =>
    hp.operational_unanimous_at hhold hdesignated hactual hPs hR (by linarith) z q e hz hv hs hqb
  have hRnext := hR.trans ((AC.ts_le_iff sp).mpr
    (show (u : Int) ≤ (u + 1 : Nat) by exact_mod_cast Nat.le_succ u))
  have hu : 0 < u := by
    rw [drainTime_eq] at hR
    have := (AC.ts_le_iff sp).mp hR
    omega
  obtain ⟨v, r, m, S, hseed, hrb, -, hrt⟩ := hp.reset_seed_before_slot_at hRnext
  have hSP := high_origins_before_next_slot_below_at hp hPU hun hgu hRnext
    (by linarith) hseed hrt hrb
  have hslot : sp.slot (tr.time j) = u + 1 := ht ▸ AC.update_slot sp
  have hva : (Node.frame (tr.state y j)).viableAncestor P = P :=
    AC.viableAncestor_self (Compose.Growing.frameOK_at hrun hj0 hy hle) hPj
      (hp.held_target_ancestor_candidate_at_state_covered_at hj0 hle hy (ht ▸ hTb) hPj hseed hrb
        hSP (Healing.Growing.ResetPremisesUpTo.compatibleWithOrigins_iff.2
          ⟨fun x q l B hqe ho => (high_origin_compatible_before_update_at hp hPU hPs hu hun
            hgu hRnext hTb ho ((hle q hqe).trans ht.le)).symm,
          fun hc D l hD hl =>
            (Healing.Growing.healed_member_compatible_before_update_at hp hc hPU hPs hu hun
              hgu hRnext hTb D l hD.healedOrigin (by omega)).symm⟩)).symm
  have hwf := AC.locksWF_state (Compose.Growing.acRun_upTo hrun hp.noColl hj0).localRun
    hrun.vstart hy j
  rw [Compose.Growing.projAC_upTo_state hrun le_rfl] at hwf
  rw [hpost]
  exact AC.fastLock_mem_updateConfirmation_floor hPt (hframe ▸ hva) hconf hnv hfast
    (by omega) (fun l hl => hwf.cap hl) (by omega)

/-- **Every reader honest at `t_u + 6Δ` holds the operational proposal** under its confirmed read
at the first cut after `t_u + 6Δ`, when every update of slot `u` by a node honest at it writes the
fresh fast lock. -/
theorem operational_proposal_read_after_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {p : Fin sp.n} {k u : Nat} {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hhold : p ∈ H (sp.ts u + sp.Δ)) (hdesignated : p = proposer u)
    (hactual : tr.ProposesAt p k P) (hPs : P.slot = u) (hR : drainTime sp a ≤ sp.ts u)
    (hgu : AC.gbar g + 4 * sp.Δ ≤ sp.ts u) (hTb : sp.ts u + 6 * sp.Δ ≤ b)
    (hlocks : ∀ y j (ell : ACLabel (goldilocksNode sp)), y ∈ H (tr.time j) →
      AC.UpdateAt tr.projAC y j u ell →
      ∃ e, u + 2 ≤ e ∧ (⟨P.root, u, true, e⟩ : AC.Lock) ∈ (tr.projAC.post j).locks) :
    ∀ y J, y ∈ H (sp.ts u + 6 * sp.Δ) → Regimes.CutAfter tr J (sp.ts u + 6 * sp.Δ) →
      Anc (tr.HonestBlocksAt H) P (Regimes.readAfter tr y J (sp.ts u + 6 * sp.Δ)) := by
  intro y J hy hJ
  have hstart : sp.ts (sp.slot (AC.gbar g) + 1 : Nat) ≤ sp.ts u := by
    rw [AC.ts_succ]
    linarith [(AC.ts_le_iff_le_slot sp (AC.gbar_nonneg g) (sp.slot (AC.gbar g))).mpr le_rfl,
      sp.toParams.hΔ]
  obtain ⟨j, ell, hup⟩ := hp.update_call_of_awake hy hstart hTb
  have ht : tr.time j = sp.ts u + 6 * sp.Δ := hup.2.2.1
  exact operational_update_read_after_at hp hhold hdesignated hactual hPs hR hgu hTb hy hup
    (hlocks y j ell (ht ▸ hy) hup) hJ

end Consensus.Goldilocks.Healing.Growing

end

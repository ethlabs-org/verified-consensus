module
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Safety
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.HealedC4
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.OperationalReports
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectionProof
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ProposalPasses
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ResetFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.HighReports
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Rows
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SourceCover
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.ProposalMembers
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.HalfCommittee
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.Proposal
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.OptimisticParent
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.LocksWF
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Transition
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.StepBits
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Live
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.CutBase
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.HeldCertificates
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.ReportCover
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.OperationalReports
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.UnanimityWalk
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Arith

public section

/-! # Persistence of a bounded operational proposal, under growing faults

The persistence of a bounded operational proposal and the C4 wrappers:

* `UpTo.operational_proposal_below_later_parent_at`: a post-drain operational proposal of slot
  `u`, by its proposer honest through `t_u + hold`, is an honest ancestor of the duty head of every
  bounded proposal call at least two slots later by a node honest at that call;
* `honest_proposal_below_next_upTo_at`, `honest_proposal_below_later_upTo_at`: no reorg of honest
  proposals one slot on (with the service reserve `t_s + 6Δ ≤ b`) and two or more slots on (with
  `t_{s'} ≤ b`). -/

namespace Consensus.Goldilocks.Obligations.Growing

open AC (ACParams Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n} {g ΔF a b : Time}
variable {fgHold : Time}

/-- **A post-drain report is below every later proposal parent**: `C`, reported by a node honest at
its report, is below the duty head of every proposal call of a slot `v` with `t_r + Δ ≤ t_v ≤ b` by
a node honest at that call. Its source is below a live lock, whose write the call passes, or below
the finalized block. -/
theorem report_below_later_duty_head
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : Healing.Growing.ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK fgHold)
    {z : Fin sp.n} {r : Nat} (hz : z ∈ H (tr.time r))
    {ellr : ACLabel (goldilocksNode sp)} {C : AC.Blk sp.n (List (FG.Att sp.n))}
    (hto : AC.ToFGAt tr.projAC z r ellr C) (hR : Healing.drainTime sp a ≤ tr.time r)
    {y : Fin sp.n} {i v : Nat} (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)}
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hci : tr.projAC.CallAt y i ell) (hcall : ell.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state y i) ell.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts v) (hib : tr.time i ≤ b)
    (hs : tr.time r + sp.Δ ≤ sp.ts v) : Anc (tr.HonestBlocksAt H) C d.head := by
  have hrun := hp.run
  have hnc := hp.noColl
  have hΔ := sp.toParams.hΔ
  have hk0 := hrun.time_nonneg r
  have hleR : ∀ q < r, tr.time q ≤ tr.time r := fun _ hq => hrun.time_mono hq.le
  have hRv : Healing.drainTime sp a ≤ sp.ts v := by linarith
  obtain ⟨hΦ, hΦU⟩ := Compose.Growing.frameIn_at hrun hnc hz hto.1
  obtain ⟨-, ⟨A, ⟨hA, l, hlm, hlA⟩, hCA⟩ | ⟨-, _, -, hdeep⟩⟩ :=
    AC.toFG_source_below_lock_or_finalized hΦ hto.2.2
  swap
  · have hCF := hdeep.2.1.mono hΦU
    rw [Compose.Growing.frame_of_projAC_at hrun hz hto.1] at hCF
    have ha0 : 0 ≤ a := by
      linarith [ProtocolBlocks.lt_cutZ sp g, AC.gbar_nonneg g, hp.cutZ_lt_reset_at]
    exact hCF.trans (hp.finalized_below_later_proposal_head_at hz
      ((Healing.lt_drainTime (sp := sp) ha0).le.trans hR) hy hRv hci hcall hd hti hib (by linarith))
  have hwf := Compose.locksWF_state (hrun.upTo hk0) (hnc.upTo _) hz r
  rw [RunTrace.upTo_state_of_le hrun.time_mono le_rfl,
    ← Compose.Growing.projAC_state_at hrun hz] at hwf
  have hlab := Healing.drain_live_locks (a := a) hwf hR l hlm
  obtain ⟨l₀, hl₀, B, hB, hBr, -, rfl⟩ := hlm
  rw [Compose.Growing.projAC_state_at hrun hz] at hl₀
  -- the lock's write
  obtain ⟨L, hL, hLr, D, hD, hLD⟩ := Compose.Growing.lock_write_at hrun hnc hk0 hleR hz l₀ hl₀
  obtain rfl : A = ellr.frame.viableAncestor B :=
    hΦ.coherent.1 hA (AC.viableAncestor_anc hΦ hB).1 hlA.symm
  obtain rfl : B = L := (Compose.Growing.honest_blocks_coherent hrun hnc).1 (hΦU hB)
    ⟨z, r, _, hk0, hleR, hz, hL⟩ (hBr.trans hLr.symm)
  refine ((Anc.mono hΦU (hCA.trans (AC.anc_viableAncestor _ B))).trans hLD).trans ?_
  obtain ⟨x, r', hx, hrt, hsrc⟩ := Compose.Growing.lockWithin_iff.1 hD
  have hrb : tr.time r' ≤ b := by linarith
  have hclean : l₀.slot + 2 ≤ v → Anc (tr.HonestBlocksAt H) D d.head := fun h2 =>
    hp.clean_source_proposal_parent_before_at hx hy hsrc hlab h2 hrb hRv hci hcall hd hti hib
  -- a regular write (fast update or slow lock) is at `t_{s'} + 6Δ`, so before `t_{s'+2}`
  have hreg (ht' : tr.time r' = sp.ts l₀.slot + 6 * sp.Δ) : Anc (tr.HonestBlocksAt H) D d.head := by
    have := (AC.ts_lt_iff sp).1 (show sp.ts (l₀.slot + 1 : Nat) < sp.ts v by
      rw [AC.ts_succ]; linarith)
    exact hclean (by omega)
  rcases hsrc with ⟨CV, ⟨-, -, ⟨-, -, ht, -⟩, -⟩ | hop⟩ | ⟨-, -, ⟨-, -, ht, -⟩, -⟩
  · exact hreg ht
  · by_cases h2 : l₀.slot + 2 ≤ v
    · exact hclean h2
    have hsl : sp.slot (tr.time r') = l₀.slot := hop.choose_spec.choose_spec.2.1
    have := (AC.ts_le_iff_le_slot sp (hrun.time_nonneg r') v).not.1 (by linarith)
    obtain rfl : v = l₀.slot + 1 := by omega
    exact hp.clean_optimistic_proposal_parent_at hx hy hop hlab hrb hRv hci hcall hd hti hib
  · exact hreg ht

/-- **A post-drain operational proposal is below every bounded honest proposal parent at least
two slots later**, under growing faults. -/
theorem UpTo.operational_proposal_below_later_parent_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : Healing.Growing.ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK fgHold)
    {p : Fin sp.n} {k u : Nat} {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hpH : p ∈ H (sp.ts u + Regimes.Growing.hold sp)) (hdesignated : p = proposer u)
    (hactual : tr.ProposesAt p k P) (hPs : P.slot = u) (hR : Healing.drainTime sp a ≤ sp.ts u)
    (hTb : sp.ts u + 6 * sp.Δ ≤ b)
    {y : Fin sp.n} {i v : Nat} (hy : y ∈ H (tr.time i)) (huv : u + 2 ≤ v)
    {ell : ACLabel (goldilocksNode sp)}
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hci : tr.projAC.CallAt y i ell) (hcall : ell.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state y i) ell.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts v) (hib : tr.time i ≤ b) :
    Anc (tr.HonestBlocksAt H) P d.head := by
  have hDelta := sp.toParams.hΔ
  have hrun := hp.run
  have hnc := hp.noColl
  have hca := hp.cutZ_lt_reset_at
  obtain ⟨s, hus, hau, hgs, -, hjoin⟩ := Healing.post_drain_slot hca hR
  have hu : 0 < u := by omega
  have hgu : AC.gbar g + 4 * sp.Δ ≤ sp.ts u := by rw [hus, AC.ts_succ]; linarith
  have hjoin : sp.ts (sp.slot (AC.gbar g) + 1 : Nat) ≤ sp.ts u := by rw [hus]; linarith
  have hau : a < sp.ts u := (Healing.lt_drainTime
    (by linarith [ProtocolBlocks.lt_cutZ sp g, AC.gbar_nonneg g])).trans_le hR
  have htk : tr.time k = sp.ts u := by
    rw [hactual.2.2, ← hPs, sp.slotTime_eq]; rfl
  have hpk : p ∈ H (tr.time k) := hrun.antitone (by
    rw [htk]; exact le_add_of_nonneg_right hDelta.le) hpH
  have hPU : P ∈ tr.HonestBlocksAt H :=
    ⟨p, k + 1, tr.time k, hrun.time_nonneg k, fun _ hq => hrun.time_mono (by omega), hpk,
      (accept_of_proposesAt_at hrun hnc hpk hactual).2.1⟩
  have hun : ∀ z j e, z ∈ H (tr.time j) → AC.VoteAt tr.projAC z j e → tr.time j ≤ b →
      e.msg.slot = u → e.msg.head = P.root := fun z j e hz hv hjb hs =>
    hp.operational_unanimous_at hpH hdesignated hactual hPs hR (by linarith)
      z j e hz hv hs hjb
  have hRnext := hR.trans ((AC.ts_le_iff sp).2 (show (u : Int) ≤ (u + 1 : Nat) by omega))
  obtain ⟨x, q, m, S, ho, _, _, hqt⟩ := hp.reset_seed_before_slot_at hR
  have hSP := Healing.Growing.old_origin_below_unanimous_at hp hPU hun hgu hRnext
    (show sp.ts u + sp.Δ ≤ b by linarith) ho hqt
  have hTv : sp.ts u + 8 * sp.Δ ≤ sp.ts v := by
    have hle : sp.ts (u + 2 : Nat) ≤ sp.ts v := (AC.ts_le_iff sp).2 (by omega)
    rw [show u + 2 = (u + 1) + 1 by omega, AC.ts_succ, AC.ts_succ] at hle
    linarith
  have hRv : Healing.drainTime sp a ≤ sp.ts v := by linarith
  have passes {z io jo O} (hO : Healing.Growing.HighOrigin tr H g z io jo O)
      (hOt : tr.time io ≤ sp.ts u + 6 * sp.Δ) (hPO : Anc (tr.HonestBlocksAt H) P O) :
      Anc (tr.HonestBlocksAt H) P d.head :=
    hPO.trans (hp.reset_proposal_passes_at hy hRv hci hcall hd hti hib O
      ⟨z, io, jo, hO, by linarith⟩)
  have escape {z r ellr C} (hzz : z ∈ H (max (Healing.cutZ sp.toParams g) (tr.time r)))
      (hrep : AC.ToFGAt tr.projAC z r ellr C) (hrt : tr.time r ≤ sp.ts u + 6 * sp.Δ)
      (hPC : Anc (tr.HonestBlocksAt H) P C) : Anc (tr.HonestBlocksAt H) P d.head := by
    have hz := hrun.antitone (le_max_right _ _) hzz
    have hhigh := hp.high_of_anc_at ho (hrun.time_nonneg r)
      (fun _ hq => hrun.time_mono hq.le) hz
      (Healing.Growing.toFG_mem_tree_at hrun hz hrep) (hSP.trans hPC)
    by_cases hafter : Healing.drainTime sp a ≤ tr.time r
    · exact hPC.trans (report_below_later_duty_head hp hz hrep hafter hy hci hcall hd hti hib
        (by linarith))
    obtain ⟨io, hior, jo, O, D, CV, hO, _, _, hCO, _⟩ | ⟨hcover, -⟩ :=
      hp.high_source_cover_at hzz hrep (hrt.trans hTb) hhigh
    · exact passes hO ((hrun.time_mono hior.le).trans hrt) (hPC.trans hCO)
    · obtain ⟨io, hior, jo, O, D, CV, hO, _, _, hCO, _⟩ :=
        hp.high_report_origin_of_quarantine_at hzz hrep (hrt.trans hTb) hhigh
          fun D hD => by linarith [hcover.drain_le D hD]
      exact passes hO ((hrun.time_mono hior.le).trans hrt) (hPC.trans hCO)
  obtain ⟨w, -, hw⟩ := hp.committee_honest_nonempty_at (s := u) (by linarith) (by linarith)
    (d := sp.ts u + 6 * sp.Δ) (by linarith [AC.gbar_nonneg g]) hTb
  obtain ⟨j, ellj, hup⟩ := hp.update_call_of_awake hw hjoin hTb
  have htj : tr.time j = sp.ts u + 6 * sp.Δ := hup.2.2.1
  have hwj : w ∈ H (tr.time j) := htj ▸ hw
  rcases Healing.Growing.finality_alternative_before_update_at hp hPU hPs hu hun hgu
      hRnext hTb hwj (by linarith) htj.le with hFP | ⟨z, r, ellr, C, hz, _, hr, ht, hPC, _⟩
  swap
  · exact escape hz hr ht hPC
  rcases Healing.Growing.unanimous_viable_or_higher_report_at hp hPU hPs hu hun hgu
      hRnext hTb hwj hup.1 htj hFP with hPv | ⟨z, r, ellr, C, hz, _, hr, ht, hPC, _⟩
  swap
  · exact escape hz hr ht hPC
  -- the update confirms `P` and writes a fast lock on it, a high origin
  obtain ⟨hPt, hconf, hnv, hfast, _, _⟩ :=
    Healing.Growing.operational_update_selection_proof_at hp hpH hdesignated hactual hPs hR hgu
      hTb hwj hup
  obtain ⟨hPhi, hPsub⟩ := Healing.Growing.frame_tree_subset_at hrun hnc hwj hup.1
  have hD := Obligations.UpTo.deepest_of_subset
    (S := {X | X ∈ {X | X ∈ AC.confirmationPath sp ellj.frame P ∧
      ¬ AC.conflictsWithLock sp (tr.projAC.state w j).locks ellj.frame (tr.time j) X} ∧
      AC.FastTest sp (tr.projAC.state w j) ellj.frame u X}) hfast
    (fun X hX => ⟨hX.1.1, hX.2⟩)
    ⟨⟨(AC.deepest_mem hfast).1.1, hnv⟩, (AC.deepest_mem hfast).1.2⟩
  have hfl : AC.FastLockAt tr.projAC w j u P
      (AC.fastCounted sp (tr.projAC.state w j) ellj.frame u P) :=
    Or.inl ⟨ellj, P, hup, hconf, by
      simpa only [Set.mem_ofPred_eq, and_assoc, RunTrace.projAC] using hD, rfl⟩
  have hj0 := hrun.time_nonneg j
  have hjoined := (Healing.Growing.joinedAt_upTo_iff le_rfl).1 (Healing.joinedAt_of_fastLockAt
    (hrun.upTo hj0) (hnc.upTo _) hwj
    ((Healing.Growing.fastLockAt_upTo_iff hrun.time_mono le_rfl).2 hfl))
  exact passes ⟨by rwa [htj, max_eq_right (by linarith)], hjoined,
    ⟨_, ellj, P, hup.1, hfl, (AC.viableAncestor_self hPhi hPt (Or.inl hPv)).symm⟩,
    hp.high_of_anc_at ho hj0 (fun _ hq => hrun.time_mono hq.le) hwj (hPsub hPt) hSP⟩ htj.le .refl

/-- **No reorg two slots on, through the horizon**, under growing faults. -/
theorem honest_proposal_below_later_upTo_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : Healing.Growing.ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK fgHold)
    {s s' : Nat}
    {P P' : AC.Blk sp.n (List (FG.Att sp.n))}
    (hP : Healing.Growing.HonestProposalRun tr H proposer s P)
    (hR : Healing.drainTime sp a ≤ sp.ts s)
    (hP' : Healing.Growing.HonestProposalRun tr H proposer s' P') (hss : s + 2 ≤ s')
    (hb : sp.ts s' ≤ b) : Anc (tr.HonestBlocksAt H) P P' := by
  obtain ⟨k, hk⟩ := proposesAt_of_honestProposalRun_at hp.run hP
  have hPs := honestProposalRun_slot_at hP
  have hΔ := sp.toParams.hΔ
  have h2 : sp.ts (s + 2 : Nat) ≤ sp.ts s' := (AC.ts_le_iff sp).2 (by push_cast; omega)
  have he : sp.ts (s + 2 : Nat) = sp.ts s + 8 * sp.Δ := by
    simp only [AC.ACParams.ts]; push_cast; ring
  have hTb : sp.ts s + 6 * sp.Δ ≤ b := by linarith
  have hy' : proposer s' ∈ H (sp.ts s') := hp.run.antitone
    (le_add_of_nonneg_right hΔ.le) hP'.1
  exact honest_proposal_child_at hp hP' fun hci hcall hd hti =>
    UpTo.operational_proposal_below_later_parent_at hp hP.1 rfl hk hPs hR hTb
      (hti ▸ hy') hss hci hcall hd hti (hti ▸ hb)

/-- **No reorg one slot on, through the horizon**, under growing faults, with the service reserve
`t_s + 6Δ ≤ b`. -/
theorem honest_proposal_below_next_upTo_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : Healing.Growing.ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK fgHold)
    {s : Nat}
    {P P' : AC.Blk sp.n (List (FG.Att sp.n))}
    (hP : Healing.Growing.HonestProposalRun tr H proposer s P)
    (hR : Healing.drainTime sp a ≤ sp.ts s)
    (hP' : Healing.Growing.HonestProposalRun tr H proposer (s + 1) P')
    (hTb : sp.ts s + 6 * sp.Δ ≤ b) : Anc (tr.HonestBlocksAt H) P P' := by
  obtain ⟨k, hk⟩ := proposesAt_of_honestProposalRun_at hp.run hP
  have hPs := honestProposalRun_slot_at hP
  have hy' : proposer (s + 1) ∈ H (sp.ts (s + 1 : Nat)) := hp.run.antitone
    (le_add_of_nonneg_right sp.toParams.hΔ.le) hP'.1
  exact honest_proposal_child_at hp hP' fun hci hcall hd hti =>
    UpTo.operational_proposal_below_next_parent_at hp hP.1 rfl hk hPs hR hTb
      (hti ▸ hy') hci hcall hd hti

end Consensus.Goldilocks.Obligations.Growing

end

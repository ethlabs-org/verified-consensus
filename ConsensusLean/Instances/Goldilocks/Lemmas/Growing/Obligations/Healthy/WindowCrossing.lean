module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.Proposal
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.OptimisticParent
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SignedRows
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.RowService
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.HealedC4
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.FinalWindowDefs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Rows
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.ProposalMembers
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.WindowParents
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.LocksWF
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.OperationalPersistence
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.WindowAnchorsUpTo
import ConsensusLean.ProtocolBlocks.Lemmas.FinalWindow.DrainedAnchorSlot
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Arith
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Crossings of the route-A window, under growing faults

The trace lemmas of the route-A window on the canonical growing trace, which the seed height and
the anchor steps read. Each node is honest at its own cut:

* `proposal_parent_held_at`: an honest proposal's parent is held by its proposer at the cut;
* `drained_anchor_facts_at`, `later_anchor_parent_at`: a post-drain anchor and its place below the
  parent of a later anchor in that anchor's store;
* `report_slot_le_time_at`: a report above `P` is not before the slot of `P`;
* `parent_height_above_report_at`, `parent_height_above_crossing_at`: the parent of a later honest
  proposal is above the height of a report, at its proposer (C3 of the healed window, from the
  clean-source lemmas). -/

namespace Consensus.Goldilocks.Obligations.Growing
open AsChainShape Simulation

open AC (ACParams Payload gbar)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}
variable {hold : Time}

/-- **The parent of a proposal is held**: the parent of a block proposed at a cut of a node
honest at it is in the node's tree at the cut (the static `proposal_parent_held` on the prefix
through the cut). -/
theorem proposal_parent_held_at
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {p : Fin sp.n} {kX : Nat} (hp : p ∈ H (tr.time kX))
    {X : AC.Blk sp.n (List (FG.Att sp.n))} (hX : tr.ProposesAt p kX X) :
    ∃ Pr : AC.Blk sp.n (List (FG.Att sp.n)), X.parent = some Pr.root ∧
      Pr ∈ (tr.state p kX).fg.tree := by
  have hX' : (tr.upTo (tr.time kX)).ProposesAt p kX X :=
    ⟨(RunTrace.upTo_ownBlockAt _).mpr ⟨le_rfl, hX.1⟩, hX.2.1, hX.2.2⟩
  obtain ⟨Pr, hpar, hPr⟩ := Healing.proposal_parent_held (hrun.upTo (hrun.time_nonneg kX))
    (hnc.upTo _) hp hX'
  rw [RunTrace.upTo_state_of_le hrun.time_mono le_rfl] at hPr
  exact ⟨Pr, hpar, hPr⟩

/-- **A report above `P` is not before the slot of `P`**, for a reporter honest at its report. -/
theorem report_slot_le_time_at
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {z : Fin sp.n} {r : Nat} (hz : z ∈ H (tr.time r))
    {ell : ACLabel (goldilocksNode sp)} {P C : AC.Blk sp.n (List (FG.Att sp.n))}
    (hto : AC.ToFGAt tr.projAC z r ell C) (hPC : Anc (tr.HonestBlocksAt H) P C) :
    sp.ts (P.slot : Int) ≤ tr.time r := by
  have hd := hrun.time_nonneg r
  have hr := (Compose.goldilocks_ac_projection_from (hrun.upTo hd) (hnc.upTo _)).localRun
  have hto' := (Healing.Growing.toFGAt_upTo_iff hrun.time_mono le_rfl).mpr hto
  have hCs : C.slot ≤ sp.slot (tr.time r) :=
    AC.frame_slot_le sp hr hz hto'.1 C
      (toFG_live_fast_lock (AC.frameIn_of_callAt hr hz hto'.1).1 hto).1
  have hPs := Healing.slot_le_of_anc (Compose.Growing.honest_blocks_coherent hrun hnc) hPC
  exact (AC.ts_le_iff_le_slot sp hd _).2 (by omega)

/-- **The facts of a post-drain honest anchor**: it is held while honest, has its slot, is not
genesis, starts its slot after the healed margins, and is the head of every honest vote of its
slot. -/
theorem drained_anchor_facts_at {g ΔF a b : Time}
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : Healing.Growing.ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold) {s : Nat}
    {A : AC.Blk sp.n (List (FG.Att sp.n))}
    (hA : Healing.Growing.HonestProposalRun tr H proposer s A)
    (hR : Healing.drainTime sp a ≤ sp.ts s) (hb : sp.ts s ≤ b) :
    A ∈ tr.HonestBlocksAt H ∧ A.slot = s ∧ 0 < s ∧ A.root ≠ sp.genesisRoot ∧
      gbar g + 4 * sp.Δ ≤ sp.ts s ∧ Healing.cutZ sp.toParams g ≤ sp.ts s ∧
      ∀ y j e, y ∈ H (tr.time j) → AC.VoteAt tr.projAC y j e → tr.time j ≤ b →
        e.msg.slot = s → e.msg.head = A.root := by
  obtain ⟨k, hk, hm, -, hAm⟩ := proposal_held_at hp.run hp.noColl hA
  have h0 := hp.run.time_nonneg k
  have hle1 : ∀ q < k + 1, tr.time q ≤ tr.time k := fun _ hq => hp.run.time_mono (by omega)
  have hAH : A ∈ tr.HonestBlocksAt H := ⟨_, k + 1, tr.time k, h0, hle1, hm, hAm⟩
  have hAs := honestProposalRun_slot_at hA
  have hz := hp.cutZ_lt_reset_at
  obtain ⟨hau, hgu⟩ := ProtocolBlocks.drained_anchor_slot hz hR
  have ha := Healing.lt_drainTime (sp := sp) (a := a) (by
    linarith [ProtocolBlocks.lt_cutZ sp g, AC.gbar_nonneg g, sp.toParams.hΔ])
  refine ⟨hAH, hAs, by omega, fun he => ?_, hgu, by linarith, fun y j e hy hv hjb hs =>
    hp.operational_unanimous_at hA.1 rfl hk hAs hR hb y j e hy hv hs hjb⟩
  have heq := (Compose.Growing.honest_blocks_coherent hp.run hp.noColl).1 hAH
    ⟨_, k + 1, _, h0, hle1, hm,
      ProtocolBlocks.genesis_mem (Healing.Growing.fg_reachable_at hp.run h0 hle1 hm)⟩ he
  have : A.slot = 0 := by rw [heq]; rfl
  omega

/-- **The parent of a later anchor extends an earlier one in the proposer's store**: `A` and the
parent `Pr` of `X` are held at the proposal cut of `X`, with `A ⪯ Pr` there. -/
theorem later_anchor_parent_at {g ΔF a b : Time}
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : Healing.Growing.ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold) {s s' : Nat}
    {A X : AC.Blk sp.n (List (FG.Att sp.n))}
    (hA : Healing.Growing.HonestProposalRun tr H proposer s A)
    (hX : Healing.Growing.HonestProposalRun tr H proposer s' X)
    (hR : Healing.drainTime sp a ≤ sp.ts s) (hss : s + 2 ≤ s') (hb : sp.ts s' ≤ b) :
    ∃ k Pr, tr.ProposesAt (proposer s') k X ∧ proposer s' ∈ H (tr.time k) ∧
      tr.time k = sp.ts s' ∧ tr.time (k + 1) = tr.time k ∧
      X ∈ (tr.state (proposer s') (k + 1)).fg.tree ∧ X.parent = some Pr.root ∧
      Pr ∈ (tr.state (proposer s') k).fg.tree ∧ A ∈ (tr.state (proposer s') k).fg.tree ∧
      (tr.state (proposer s') k).fg.Anc A Pr := by
  have hrun := hp.run
  have hnc := hp.noColl
  obtain ⟨k, hk, hm, ht, hXm⟩ := proposal_held_at hrun hnc hX
  obtain ⟨Pr, hpar, hPr⟩ := proposal_parent_held_at hrun hnc hm hk
  have hXs := honestProposalRun_slot_at hX
  have h0 := hrun.time_nonneg k
  have hle : ∀ q < k, tr.time q ≤ tr.time k := fun _ hq => hrun.time_mono hq.le
  have hAPr := Compose.anc_parent (Compose.Growing.honest_blocks_coherent hrun hnc)
    (anchors_chain_upTo_at hp hA hR hX (by omega) hb (by omega))
    (by rintro rfl; have := honestProposalRun_slot_at hA; omega) hpar ⟨_, k, _, h0, hle, hm, hPr⟩
  exact ⟨k, Pr, hk, hm, by rw [hk.2.2, hXs, sp.slotTime_eq]; rfl, ht, hXm, hpar, hPr,
    Healing.Growing.mem_of_honest_anc_at hrun hnc h0 hle hm hAPr hPr,
    Healing.Growing.store_anc_of_honest_anc_at hrun hnc h0 hle hm hAPr hPr⟩

/-- **Parents above a report, through the horizon**, under growing faults. A post-drain report `C`,
of a node honest at it, of height above `h`, and an honest proposal `P` of a slot `s` with
`t_r + Δ ≤ t_s ≤ b`: the parent `Pr` of `P` has height above `h` at the proposer. -/
theorem parent_height_above_report_at {g ΔF a b : Time}
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : Healing.Growing.ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {s k : Nat} {P Pr : AC.Blk sp.n (List (FG.Att sp.n))}
    (hP : Healing.Growing.HonestProposalRun tr H proposer s P)
    (hpk : proposer s ∈ H (tr.time k)) (hpar : P.parent = some Pr.root)
    (hPr : Pr ∈ (tr.state (proposer s) k).fg.tree) (hsb : sp.ts s ≤ b)
    {z : Fin sp.n} {r : Nat} (hz : z ∈ H (tr.time r)) {ell : ACLabel (goldilocksNode sp)}
    {C : AC.Blk sp.n (List (FG.Att sp.n))} (hto : AC.ToFGAt tr.projAC z r ell C)
    (hR : Healing.drainTime sp a ≤ tr.time r) (hs : tr.time r + sp.Δ ≤ sp.ts s) {h : Nat}
    (hlt : h < ((tr.state z r).fg.σ C.root).h) :
    h < ((tr.state (proposer s) k).fg.σ Pr.root).h := by
  have hrun := hp.run
  have hnc := hp.noColl
  have h0 := hrun.time_nonneg k
  have hle : ∀ q < k, tr.time q ≤ tr.time k := fun _ hq => hrun.time_mono hq.le
  have hCP : Anc (tr.HonestBlocksAt H) C P := honest_proposal_child_at hp hP
    fun hci hcall hd hti => report_below_later_duty_head hp hz hto hR
      (hrun.antitone (hti.le.trans (le_add_of_nonneg_right sp.toParams.hΔ.le)) hP.1) hci hcall hd
      hti (hti ▸ hsb) hs
  have hCPr := Compose.anc_parent (Compose.Growing.honest_blocks_coherent hrun hnc) hCP (by
    rintro rfl
    have := report_slot_le_time_at hrun hnc hz hto .refl
    rw [honestProposalRun_slot_at hP] at this
    linarith [sp.toParams.hΔ]) hpar ⟨_, k, _, h0, hle, hpk, hPr⟩
  have hCk := Healing.Growing.mem_of_honest_anc_at hrun hnc h0 hle hpk hCPr hPr
  have hle' := Healing.h_le_of_store_anc (Healing.Growing.fg_reachable_at hrun h0 hle hpk)
    (Healing.Growing.store_anc_of_honest_anc_at hrun hnc h0 hle hpk hCPr hPr)
  rw [Healing.Growing.σ_eq_honest_at hrun hnc (hrun.time_nonneg r)
    (fun _ hq => hrun.time_mono hq.le) hz h0 hle hpk (Healing.Growing.toFG_mem_tree_at hrun hz hto)
    hCk] at hlt
  exact hlt.trans_le hle'

/-- **A crossing report lifts later parents**: when `C` extends the post-drain anchor `A` at a
greater height, the parent of a later proposal has a greater height than `A` at its proposer. -/
theorem parent_height_above_crossing_at {g ΔF a b : Time}
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : Healing.Growing.ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {s k : Nat} {A P Pr : AC.Blk sp.n (List (FG.Att sp.n))}
    (hP : Healing.Growing.HonestProposalRun tr H proposer s P)
    (hpk : proposer s ∈ H (tr.time k)) (hpar : P.parent = some Pr.root)
    (hPr : Pr ∈ (tr.state (proposer s) k).fg.tree) (hsb : sp.ts s ≤ b)
    (hAk : A ∈ (tr.state (proposer s) k).fg.tree)
    (hR : Healing.drainTime sp a ≤ sp.ts A.slot)
    {z : Fin sp.n} {r : Nat} (hz : z ∈ H (tr.time r)) {ell : ACLabel (goldilocksNode sp)}
    {C : AC.Blk sp.n (List (FG.Att sp.n))} (hto : AC.ToFGAt tr.projAC z r ell C)
    (hs : tr.time r + sp.Δ ≤ sp.ts s) (hAC : Anc (tr.HonestBlocksAt H) A C)
    (hlt : ((tr.state z r).fg.σ A.root).h < ((tr.state z r).fg.σ C.root).h) :
    ((tr.state (proposer s) k).fg.σ A.root).h < ((tr.state (proposer s) k).fg.σ Pr.root).h := by
  have hrun := hp.run
  have h0 := hrun.time_nonneg r
  have hle : ∀ q < r, tr.time q ≤ tr.time r := fun _ hq => hrun.time_mono hq.le
  rw [Healing.Growing.σ_eq_honest_at hrun hp.noColl h0 hle hz (hrun.time_nonneg k)
    (fun _ hq => hrun.time_mono hq.le) hpk (Healing.Growing.mem_of_honest_anc_at hrun hp.noColl h0
      hle hz hAC (Healing.Growing.toFG_mem_tree_at hrun hz hto)) hAk] at hlt
  exact parent_height_above_report_at hp hP hpk hpar hPr hsb hz hto
    (hR.trans (report_slot_le_time_at hrun hp.noColl hz hto hAC)) hs hlt

end Consensus.Goldilocks.Obligations.Growing

end

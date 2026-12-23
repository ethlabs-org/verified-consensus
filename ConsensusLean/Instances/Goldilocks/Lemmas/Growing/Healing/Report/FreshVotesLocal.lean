module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Locks
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FollowLocal
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC

public section

/-! # Local warm-vote walk geometry

These facts inspect one cast before its voter is compromised. Retaining that node's
execution through the cast suffices; no common honest cohort or frame invariant is used.
-/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {ini : Fin sp.n → (goldilocksNode sp).State}

/-- A cast anchored at its slot's proposal has no later eligible child. -/
theorem vote_head_eq_of_anchor_eq_at
    (rc : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {y : Fin sp.n} {i : Nat}
    (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ell e)
    {P : AC.Blk sp.n (List (FG.Att sp.n))} (hPs : P.slot = e.msg.slot)
    (hPt : P ∈ ell.frame.tree)
    (haP : AC.getAnchor sp e.readPoint ell.frame (tr.time i) = P) :
    e.msg.head = P.root := by
  have hPhi := (Compose.Growing.frameIn_at rc hnc hy hc.1).1
  obtain ⟨-, hs, -, hhead⟩ := Compose.Growing.castAt_spec_at rc hnc hy hc
  rw [hhead, AC.getHead_eq_ghost, haP]
  refine congrArg Block.root (AC.ghost_fuel_stable (Nat.zero_le _) ?_)
  rintro ⟨C, ⟨⟨hC, hCP, -⟩, -⟩⟩
  have hCt := AC.voteDomain_subset_tree hC.1
  have hlt := hPhi.coherent.2 P hPt C hCt hCP
  have hle := Compose.Growing.frame_slot_le_at rc hnc hy hc.1 C hCt
  omega

/-- Frozen viability is closed along the path from the cast anchor to a frozen viable block. -/
theorem frozen_viable_of_anchor_path_at
    (rc : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {y : Fin sp.n} {i : Nat}
    (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ell e)
    {X P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hP : P ∈ ell.frame.viableTree (AC.voterBlockTree sp e.readPoint ell.frame e.msg.slot))
    (haX : Anc (tr.HonestBlocksAt H) (AC.getAnchor sp e.readPoint ell.frame (tr.time i)) X)
    (hXP : Anc (tr.HonestBlocksAt H) X P) :
    X ∈ ell.frame.viableTree (AC.voterBlockTree sp e.readPoint ell.frame e.msg.slot) := by
  have hac := Compose.Growing.goldilocks_ac_projection_from rc hnc
  have hU := hac.localRun.coherent
  obtain ⟨hPhi, hsub⟩ := Compose.Growing.frameIn_at rc hnc hy hc.1
  have hPd := Frame.viableTree_subset hP
  have hrootX := (Anc.mono hsub
    (AC.finalized_anc_getAnchor hPhi e.readPoint (tr.time i))).trans haX
  have hXt := AC.frame_mem_of_between sp hU hPhi hsub hPd.1 hXP hrootX
  have hXPf := ProtocolBlocks.Frame.anc_tree_of_anc_U hU hPhi hsub hXt hXP hPd.1
  obtain ⟨Y, hY, hvY, hPY⟩ := Frame.viableTree_witness hP
  exact Frame.mem_viableTree_iff.mpr
    ⟨AC.voterBlockTree_anc (hac.upTo (rc.time_nonneg i)).localRun hac.vstart hy
      (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩) P hPd X hXPf, hPhi.rooted.2 X hXt, Y, hY, hvY,
      hXPf.trans hPY⟩

/-- The proposal's duty head is the end of its finite walk in the call frame. -/
theorem proposal_walk_end_at
    (rc : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {z : Fin sp.n} {ip : Nat}
    (hz : z ∈ H (tr.time ip))
    {ellp : ACLabel (goldilocksNode sp)} (hcp : tr.projAC.CallAt z ip ellp)
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hp : (AC.acProposal sp (tr.projAC.state z ip) ellp.frame (tr.time ip)).2 =
      some (d, pay)) :
    d.start ∈ ellp.frame.tree ∧
      ellp.frame.Anc ellp.frame.F d.start ∧
      AC.WalkEnd (sp := sp) (ellp.frame.viableTree ellp.frame.tree)
        (AC.headScore sp ellp.frame (AC.View.ofLists pay) ((sp.slot (tr.time ip) : Int) - 1))
        (AC.headEligible sp ellp.frame (tr.time ip) (AC.View.ofLists pay)
          ((sp.slot (tr.time ip) : Int) - 1)) d.start d.head := by
  have hPhi := (Compose.Growing.frameIn_at rc hnc hz hcp).1
  obtain ⟨rfl, rfl⟩ := AC.acProposal_data hp
  exact ⟨AC.getAnchor_mem hPhi.rooted.1 _ _, AC.finalized_anc_getAnchor hPhi _ _,
    AC.walkEnd_ghost hPhi.coherent (fun X hX => hX.1) (hPhi.finite.subset fun X hX => hX.1)
      (Set.ncard_le_ncard (fun X hX => hX.1) hPhi.finite) _⟩

end Consensus.Goldilocks.Healing.Growing

end

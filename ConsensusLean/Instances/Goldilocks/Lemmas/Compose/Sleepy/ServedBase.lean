module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolAt
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Chain
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Provenance
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Compare
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.FrameFrozen
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transfer
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.RecordWrites
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Regimes.Outputs
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Compose.Service

public section

/-! # Goldilocks under `Sleepy`: the latest view's votes at a read

The facts on the latest view that the served head (`Compose/Sleepy/Served`) and its steps
(`Compose/Sleepy/ServedSteps`) share: slot-pool votes appear in the latest view
(`mem_latest_votes`), the FG tree grows (`fg_grows`), and the latest view's votes and
support are characterized by their stamps (`latestView_mem`). -/

namespace Consensus.Goldilocks.Compose

open AC (ACParams Vote Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ΔF : Time} {proposer : Nat → Fin sp.n}

/-- The votes and the support of the latest view, of slot `L`. -/
theorem latestView_mem {A : AC.ACState sp.n} {Φ : AC.Frm sp.n (List (FG.Att sp.n))}
    {t : Time} {L : Nat} (hL : (L : Int) = (AC.latestView sp A Φ t).2) (v : Vote sp.n) :
    (v ∈ (AC.latestView sp A Φ t).1.votes ↔ v ∈ A.pool L ∧ A.voteStamp v < ⊤) ∧
      (v ∈ (AC.latestView sp A Φ t).1.support ↔
        (v ∈ A.pool L ∧ A.voteStamp v < ⊤) ∧ AC.resolutionTime A Φ v < ⊤) := by
  simp only [AC.latestView] at hL ⊢
  rw [← hL]
  simp only [AC.voteView, AC.voteViewList, AC.View.ofLists, AC.ACState.poolAt_natCast,
    Set.mem_ofPred_eq, List.mem_filter, decide_eq_true_eq, and_assoc, true_and]

/-- A vote of the slot-`L` pool of an honest node is a vote of its latest view, of slot `L`. -/
theorem mem_latest_votes {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr)
    {y : Fin sp.n} (hy : y ∈ H) {i L : Nat} {t : Time}
    (hL : (L : Int) = (AC.latestView sp (tr.state y i).ac (Node.frame (tr.state y i)) t).2)
    {u : Vote sp.n} (hu : u ∈ (tr.projAC.state y i).pool L) :
    u ∈ (AC.latestView sp (tr.state y i).ac (Node.frame (tr.state y i)) t).1.votes := by
  have hr := (goldilocks_ac_projection_from hrun hnc).localRun
  have hus : u.slot = L := AC.state_pool_slot sp hr hrun.vstart hy i L u hu
  obtain ⟨k, -, -, hst, -⟩ := AC.pool_origin_sent hr hrun.vstart hy i u (hus ▸ hu)
  rw [projAC_state hrun.toLocalRun hy] at hu hst
  exact (latestView_mem hL u).1.2 ⟨hu, hst ▸ WithBot.coe_lt_coe.2 (WithTop.coe_lt_top _)⟩

/-- The FG state of an honest node only grows: its tree, and its finalized tip, to a descendant. -/
theorem fg_grows {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    {y : Fin sp.n} (hy : y ∈ H) {j i : Nat}
    (h : j ≤ i) : (tr.state y j).fg.tree ⊆ (tr.state y i).fg.tree ∧
      Anc (tr.HonestBlocks H) (tr.state y j).fg.F (tr.state y i).fg.F := by
  exact ⟨tree_mono hrun.toLocalRun hy h,
    (Regimes.finalized_monotone_from hrun hy h).mono fun X hX => ⟨y, hy, i, hX⟩⟩

end Consensus.Goldilocks.Compose

end

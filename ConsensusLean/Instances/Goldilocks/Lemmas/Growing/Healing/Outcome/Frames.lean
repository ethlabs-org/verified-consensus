module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Rows
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.HonestProposal
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.SupplierFrames
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Ready
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FollowProposal
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift

public section

/-! # Outcome frames at their readers' honest cuts

Only the reader's local execution is retained. Historical ancestry is kept in the
growing honest-block universe, not reconstructed from a terminal cohort.
-/

namespace Consensus.Goldilocks.Healing.Growing.Outcome

open AC (ACParams Payload)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}

/-- An AC frame is the local store frame at its own honest call. -/
theorem frame_of_call
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    {y : Fin sp.n} {i : Nat} {ell : ACLabel (goldilocksNode sp)}
    (hy : y ∈ H (tr.time i)) (hc : tr.projAC.CallAt y i ell) :
    ell.frame = Node.frame (tr.state y i) :=
  Compose.Growing.frame_of_projAC_at hrun hy hc

/-- A frame's tree lies in the historical honest-block universe. -/
theorem frame_tree_subset
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    {y : Fin sp.n} {i : Nat} {ell : ACLabel (goldilocksNode sp)}
    (hy : y ∈ H (tr.time i)) (hc : tr.projAC.CallAt y i ell) :
    ell.frame.tree ⊆ tr.HonestBlocksAt H := by
  rw [frame_of_call hrun hy hc]
  intro B hB
  exact ⟨y, i, tr.time i, hrun.time_nonneg i, fun k hk => hrun.time_mono hk.le, hy, hB.1⟩

/-- Realization is node-local even when other holders were subsequently compromised. -/
theorem frame_realized
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    {y : Fin sp.n} {i : Nat} {ell : ACLabel (goldilocksNode sp)}
    (hy : y ∈ H (tr.time i)) (hc : tr.projAC.CallAt y i ell) :
    FrameOK ell.frame := by
  rw [frame_of_call hrun hy hc]
  exact Store.frame_realization _ _ _ _ (fg_reachable_at hrun (hrun.time_nonneg i)
    (fun k hk => hrun.time_mono hk.le) hy)

/-- An honest proposal is the only block of its slot in an honest frame before the proposer can be
compromised. -/
theorem proposal_unique_before_hold
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr)
    {p y : Fin sp.n} {k j u : Nat} {P Q : AC.Blk sp.n (List (FG.Att sp.n))}
    (hp : p ∈ H (sp.ts u + Regimes.Growing.hold sp))
    (hdesignated : p = proposer u) (hactual : tr.ProposesAt p k P) (hPs : P.slot = u)
    (hu : 0 < u) (hy : y ∈ H (tr.time j))
    {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y j ell)
    (hj : tr.time j ≤ sp.ts u + Regimes.Growing.hold sp)
    (hQ : Q ∈ ell.frame.tree) (hQs : Q.slot = u) : Q = P :=
  proposal_frame_unique_at hrun hnc hp hdesignated hactual hPs hu hy hc hj hQ hQs

/-- An early cast has the actual proposal in its frame before the hold expires, and names it. -/
private theorem early_cast_proposal
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr)
    {p y : Fin sp.n} {k j u : Nat} {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hp : p ∈ H (sp.ts u + Regimes.Growing.hold sp))
    (hdesignated : p = proposer u) (hactual : tr.ProposesAt p k P) (hPs : P.slot = u)
    (hu : 0 < u) (hy : y ∈ H (tr.time j))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y j ell e) (hes : e.msg.slot = u)
    (hj : tr.time j < sp.ts u + sp.Δ) : P ∈ ell.frame.tree ∧ e.msg.head = P.root := by
  have hr := (Compose.goldilocks_ac_projection_from (hrun.upTo (hrun.time_nonneg j))
    (hnc.upTo _)).localRun
  have hc' : AC.CastAt (tr.upTo (tr.time j)).projAC y j ell e := by
    rw [RunTrace.upTo_projAC]
    exact ⟨(Trace.upTo_callAt tr.projAC).mpr ⟨le_rfl, hc.1⟩, hc.2⟩
  obtain ⟨Q, hQ, hQs, hhead⟩ := AC.cast_proposal hr hy hc' (hes ▸ hj)
  obtain rfl := proposal_unique_before_hold hrun hnc hp hdesignated hactual hPs hu hy hc.1
    hj.le hQ (hQs.trans hes)
  exact ⟨hQ, hhead⟩

/-- An early cast has the actual proposal in its frame before the hold expires. -/
theorem proposal_mem_of_early_cast
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr)
    {p y : Fin sp.n} {k j u : Nat} {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hp : p ∈ H (sp.ts u + Regimes.Growing.hold sp))
    (hdesignated : p = proposer u) (hactual : tr.ProposesAt p k P) (hPs : P.slot = u)
    (hu : 0 < u) (hy : y ∈ H (tr.time j))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y j ell e) (hes : e.msg.slot = u)
    (hj : tr.time j < sp.ts u + sp.Δ) : P ∈ ell.frame.tree :=
  (early_cast_proposal hrun hnc hp hdesignated hactual hPs hu hy hc hes hj).1

/-- An early cast names the actual honest proposal, without requiring view agreement. -/
theorem early_cast_head_eq_proposal
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr)
    {p y : Fin sp.n} {k j u : Nat} {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hp : p ∈ H (sp.ts u + Regimes.Growing.hold sp))
    (hdesignated : p = proposer u) (hactual : tr.ProposesAt p k P) (hPs : P.slot = u)
    (hu : 0 < u) (hy : y ∈ H (tr.time j))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y j ell e) (hes : e.msg.slot = u)
    (hj : tr.time j < sp.ts u + sp.Δ) : e.msg.head = P.root :=
  (early_cast_proposal hrun hnc hp hdesignated hactual hPs hu hy hc hes hj).2

end Consensus.Goldilocks.Healing.Growing.Outcome

end

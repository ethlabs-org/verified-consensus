module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Correct
public import ConsensusLean.Spec.Correct
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.FinalAnc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LedgerPrefix
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Frame
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

public section

/-! # The finalized ledger does not roll back

This holds for every quorum rule, unlike accountable safety (`Proofs/Correct/Final.lean`). -/

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks Model FGProjection FGProjection.RunCuts

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **An honest node's final output never rolls back** (`AlwaysRun.finalMonotone`), on every run. -/
theorem epbs_finalMonotone {E : Env V} (rho : Model.Run (epbsFamily ep) E) (g : epbsSchema.Id)
    (hg : epbsSchema.output .final = some g) : (reads rho).Monotone g 0 := by
  intro v i j hi hij hj _ _
  change some Output.finalized = some g at hg
  obtain rfl := Option.some.inj hg
  let r : (epbsSystem ep V).Run := ⟨E, rho⟩
  have hn : 0 < (pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨v⟩
  have hj' : j ≤ r.2.events.length := hj.1
  have hr := fg_reachable r.2 hn (r.2.ownKey v) (offs r.2 hn j)
  rw [store_offs r.2 hn v hj'] at hr
  have hco := (Store.accepted_tree _ _ _ _ hr).2.1
  have sub := fg_tree_mono r.2 hn (r.2.ownKey v) (offs_mono r.2 hn hij)
  rw [store_offs r.2 hn v hi.1, store_offs r.2 hn v hj'] at sub
  have hF := F_mem_stateBefore r.2 hn hi.1 v
  exact finalized_ledger_prefix r v v i j hco sub (fun _ h => h) (sub hF)
    (final_anc r.2 hn v hij hj')

/-- The finalized ledger does not roll back on any valid run of the unrestricted system. -/
theorem finalMonotone_unrestricted : ∀ g, (epbsSystem ep V).schema.output .final = some g →
    (epbsSystem ep V).HoldsAlways (fun r => ((epbsSystem ep V).trace r).Monotone g 0) :=
  fun g hg r _ => epbs_finalMonotone r.2 g hg

theorem finalMonotone : FinalMonotone ep V :=
  fun g hg r hv => finalMonotone_unrestricted g hg r hv

end Consensus.EpbsGoldilocks.Correct

end

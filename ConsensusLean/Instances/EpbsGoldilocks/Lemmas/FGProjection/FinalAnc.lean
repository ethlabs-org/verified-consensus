module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.LocalRun
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Frame
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

public section

/-! # The finalized FG tip along a node's event cuts

The FG projection's store at a node's event cut is the node's FG store (`store_offs`). Every
node's FG store holds its finalized tip (`F_mem_stateBefore`), and across event cuts,
including restarts, the finalized tip only advances down the node's retained FG tree
(`final_anc`). Neither needs global coherence nor validity. -/

namespace Consensus.EpbsGoldilocks.FGProjection.RunCuts

open Goldilocks Model

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {E : Env V}
  (rho : Model.Run (epbsFamily ep) E) (hn : 0 < (pubOf E).n)

/-- The FG projection's store at a node's event cut is that node's FG store there. -/
theorem store_offs (v : V) {i : Nat} (hi : i ≤ rho.events.length) :
    ((runTrace rho hn).projFG.store (rho.ownKey v) (offs rho hn i)) =
      (rho.stateBefore i v).st.node.fg := by
  have h := congrArg Prod.fst (state_offs rho hn hi (rho.ownKey v))
  have hv : rho.key (rho.ownKey v) = v := rho.key.apply_symm_apply v
  rw [hv] at h
  exact h

/-- One FG step only advances the finalized tip down the stepping store's tree. -/
theorem fg_final_succ (y : Fin (Fintype.card V)) (i : Nat) :
    let tr := (runTrace rho hn).projFG
    (tr.store y (i+1)).Anc (tr.store y i).F (tr.store y (i+1)).F := by
  change ((runTrace rho hn).projFG.state y (i+1)).1.Anc
    ((runTrace rho hn).projFG.state y i).1.F ((runTrace rho hn).projFG.state y (i+1)).1.F
  erw [Trace.state.eq_2]
  split
  · rename_i hcall
    obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp hcall.2
    have hs := fg_exec rho hn i l hl
    rw [hcall.1] at hs
    cases l with
    | block B acc =>
      rcases hs with ⟨_, hb, _⟩ | ⟨_, _, he⟩
      · exact (Store.finalized_monotone _ _ _).1 B _ hb
      · rw [he]; exact .refl
    | attestation a =>
      rw [hs, (Store.finalized_monotone _ _ _).2 a]
      exact .refl
    | attest src signed =>
      rw [hs.1]
      exact .refl
  · exact .refl

include hn in
/-- Across event cuts, including restarts, the finalized beacon only advances down
the node's retained FG tree. This requires neither global coherence nor validity. -/
theorem final_anc (v : V) {i j : Nat} (hij : i ≤ j) (hj : j ≤ rho.events.length) :
    let A := (rho.stateBefore i v).st.node.fg
    let B := (rho.stateBefore j v).st.node.fg
    B.Anc A.F B.F := by
  let y := rho.ownKey v
  let tr := (runTrace rho hn).projFG
  have h (a b : Nat) (hab : a ≤ b) : (tr.store y b).Anc (tr.store y a).F (tr.store y b).F := by
    induction hab with
    | refl => exact .refl
    | step _ ih => exact (Anc.mono (fg_tree_succ rho hn y _) ih).trans (fg_final_succ rho hn y _)
  have ha := h _ _ (offs_mono rho hn hij)
  change (tr.state y (offs rho hn j)).1.Anc (tr.state y (offs rho hn i)).1.F
    (tr.state y (offs rho hn j)).1.F at ha
  rw [state_offs rho hn (hij.trans hj), state_offs rho hn hj] at ha
  have hy : rho.key y = v := rho.key.apply_symm_apply v
  rw [hy] at ha
  exact ha

include hn in
/-- Every node's FG store holds its finalized tip. -/
theorem F_mem_stateBefore {e : Nat} (he : e ≤ rho.events.length) (v : V) :
    (rho.stateBefore e v).st.node.fg.F ∈ (rho.stateBefore e v).st.node.fg.tree := by
  have hr := fg_reachable rho hn (rho.ownKey v) (offs rho hn e)
  have hs := congrArg Prod.fst (state_offs rho hn he (rho.ownKey v))
  change ((runTrace rho hn).projFG.state (rho.ownKey v) (offs rho hn e)).1.Reachable _ at hr
  rw [hs] at hr
  have hk : rho.key (rho.ownKey v) = v := rho.key.apply_symm_apply v
  rw [hk] at hr
  exact (Store.cache_invariants _ _ _ _ hr).1

end Consensus.EpbsGoldilocks.FGProjection.RunCuts

end

module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Read
import ConsensusLean.Lemmas.Model.Mempool
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.CatchUp

/-! # A ready node holds what was submitted a delay ago -/

public section

namespace Consensus.EpbsGoldilocks

open Blocks Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

set_option backward.isDefEq.respectTransparency false in
theorem tx_mem_mempool_of_ready {r : (epbsSystem ep V).Run} {g first t : Time} {x : Tx} {v : V}
    (hs : ((epbsSystem ep V).log r).PSync r.2.point g) (hx : r.2.point.SubmittedToSome x first)
    (hg : g ≤ first) (ht : first + r.1.ΔAC < t) (hready : ReadyRead ep r v t) :
    x ∈ mempool r.2.inbox v t := by
  obtain ⟨u, τ, hτ0, hτ, hu, hwu, hm⟩ := hx
  let a := max first (max 0 (t - (epbsSystem ep V).cDur (epbsContract ep) r - 1))
  have ha : first ≤ a := le_max_left ..
  have hga : g ≤ a := hg.trans ha
  have hd : a + r.1.ΔAC - 1 < t := by
    have hΔ := r.1.ΔAC_pos
    have hc := twelve_le_cDur (r := r)
    have hfirst : 0 ≤ first := hτ0.trans hτ
    change (0 : Int) < r.1.ΔAC at hΔ
    change (first : Int) + r.1.ΔAC < t at ht
    change (0 : Int) ≤ first at hfirst
    change max first (max (0 : Int) (t - (epbsSystem ep V).cDur (epbsContract ep) r - 1)) +
      r.1.ΔAC - 1 < t
    rcases le_total first (max 0 (t - (epbsSystem ep V).cDur (epbsContract ep) r - 1)) with h | h
    · rw [max_eq_right h, max_def]
      split <;> linarith [ht, hΔ, hfirst, hc]
    · rw [max_eq_left h]
      linarith only [ht]
  have hnet := hs.txs u x τ hτ0 hu hwu hm v a (hτ.trans ha)
  change max a g + r.1.ΔAC - 1 ≤ r.2.horizon → _ at hnet
  simp only [max_eq_left hga] at hnet
  exact r.2.txHeld_mem_mempool
    (hnet (hd.le.trans hready.2.1) (hd.le.trans hready.2.1)
      (fun hf => hready.2.2.1 (r.2.point.faultyAt_mono hd.le hf))
      (fun w hw hwd => hready.2.2.2 w ((le_max_right _ _).trans hw) (hwd.trans hd.le))) hd

end Consensus.EpbsGoldilocks

end

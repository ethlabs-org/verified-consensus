module
public import ConsensusLean.Instances.Goldilocks.DynastyRule.Host

public section

/-! # A fixed validator set does not meet the dynasty statement

The readers of the statement are the fields of the protocol's own node, so a protocol that never
changes its set has nothing to invent. Goldilocks with the stock rule fails at its own node. -/

namespace Consensus.Goldilocks.DynastyRule
open Model FG OneLayer Shape Goldilocks.AsChainShape

/-- The dynasty rule is never the stock rule: it passes nobody after a refused block. -/
theorem quorum_ne_stock (gp : FGParams) : quorum gp ≠ .stock gp.n gp.hn := by
  intro h
  let B : FGBlock gp.n := ⟨0, 0, ⟨0, gp.hn⟩, [], 0⟩
  have h1 : (quorum gp).pass [B] Finset.univ = false := by
    have hr : run gp [B] = none := by
      unfold run
      simp only [List.foldl_cons, List.foldl_nil, Option.bind_some, Option.map_eq_none_iff]
      exact ite_eq_right fun hc => Nat.lt_irrefl 0 hc.1
    unfold quorum
    simp only [hr]
  have h2 : (QuorumRule.stock gp.n gp.hn).pass [B] Finset.univ = true := by
    have := gp.hn
    simp only [QuorumRule.stock, Finset.card_univ, Fintype.card_fin, decide_eq_true_eq]
    omega
  rw [h, h2] at h1
  exact absurd h1 (by decide)

/-- **Stock Goldilocks is rejected**, for every leader schedule and advert. -/
theorem stock_rejected (S : Setup) (L : Leaders (compiled (goldilocks S))) (K : Advert) :
    ¬ Correct L K (goldilocksHost S) := by
  intro h
  exact quorum_ne_stock _ ((h.2.2.2.1 ⟨1, 1, by decide, 1, by decide⟩ le_rfl).2.symm.trans rfl)

end Consensus.Goldilocks.DynastyRule
end

module
public import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.HealthyFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Concrete.Endpoint
import ConsensusLean.Lemmas.Problem.Facts.Transfer
import ConsensusLean.Lemmas.Shape.Payload
import ConsensusLean.Lemmas.Shape.Trace
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Goldilocks with dynasties: the healed and the healthy row

`goldilocks_healedSafe` and `goldilocks_healthyLive` are the rows `healedSafe` and `healthyLive` of
`RunTable` for the weighted healthy regime, at the numbers of static Goldilocks. Both apply the row
that holds for any quorum rule to `compiled_healthyFacts`, and carry it from chains to ledgers. -/

namespace Consensus.Goldilocks.DynastyRule
open Model TableRule AsChainShape Shape Simulation

/-- The leader pattern on `[a, b]`, as the rows for any quorum rule read it. -/
private theorem prog_of_led {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V]
    [DecidableEq V] {E : Env V} {rho : Model.Run (compiled (goldilocks S)) E} {cap : Capability}
    {i : (goldilocksAdvert A).Idx} {a b : Time}
    (led : LedOn (shapeLeaders S) (goldilocksAdvert A) rho cap i a b) :
    (Sys (goldilocks S) V).prog (shapeProgress (goldilocks S) V) (Obligations.K S A) cap i a b
      ⟨E, rho⟩ := by
  have hp : (Sys (goldilocks S) V).prog ((shapeLeaders S).progress V) (Obligations.K S A) cap i a b
    ⟨E, rho⟩ := led
  rwa [shapeLeaders_progress] at hp

/-- **Healed safety** (`RunTable.healedSafe`), at the heal point of static Goldilocks. -/
theorem goldilocks_healedSafe (S : Setup) (A : ContractAssumptions (withDynasties S)) {V : Type}
    [Fintype V] [DecidableEq V] {E : Env V}
    (rho : Model.Run (goldilocksFamily (withDynasties S)) E) (hv : rho.ExecutionValid)
    (cap : Capability) (g : schema.Id) (hcap : cap ≠ .final) (hg : schema.output cap = some g)
    (i : (goldilocksAdvert A).Idx) (gst : Time)
    (healthy : (weighted (goldilocksLeaders (withDynasties S)) (goldilocksAdvert A) dynasty
      (goldilocksHost (withDynasties S))).healthy rho gst)
    (led : LedOn (goldilocksLeaders (withDynasties S)) (goldilocksAdvert A) rho cap i
      (readyFrom (goldilocksAdvert A) rho gst) (healFrom (goldilocksAdvert A) rho cap i gst)) :
    (reads rho).ReadySafe (delays rho (goldilocksAdvert A).params.catchUp) g
      (healFrom (goldilocksAdvert A) rho cap i gst) ∨ rho.HashCollision := by
  refine of_compiled_led (withDynasties S) (p := fun F L N => ∀ rho : Model.Run F E,
    rho.ExecutionValid → (weighted L (goldilocksAdvert A) dynasty N).healthy rho gst →
    LedOn L (goldilocksAdvert A) rho cap i (readyFrom (goldilocksAdvert A) rho gst)
      (healFrom (goldilocksAdvert A) rho cap i gst) →
    (reads rho).ReadySafe (delays rho (goldilocksAdvert A).params.catchUp) g
      (healFrom (goldilocksAdvert A) rho cap i gst) ∨ rho.HashCollision)
    (fun rho hv healthy led => ?_) rho hv healthy led
  by_cases hc : rho.HashCollision
  · exact Or.inr hc
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hn
  · -- without validators there is no reader
    have : IsEmpty V := Fintype.card_eq_zero_iff.1 h0
    exact Or.inl ⟨fun u => isEmptyElim u, fun u => isEmptyElim u⟩
  have hcap' : cap = .available ∨ cap = .stable := by cases cap <;> simp_all
  refine (Obligations.Growing.healedSafe_of_facts (withDynasties S) A rho hn hv cap g hcap' hg i gst
    (compiled_healthyFacts A rho hn hv hc healthy.1 (healthy.2 hn)) (prog_of_led led)).imp_left
    fun h => ?_
  have e : reads rho = (chainTrace rho).map Blocks.ledgerOf := ledgerTrace rho
  rw [e]
  exact h.map Blocks.ledgerOf_prefix

/-- **Healthy liveness** (`RunTable.healthyLive`), at the heal point and latency of static
Goldilocks, for every output. -/
theorem goldilocks_healthyLive (S : Setup) (A : ContractAssumptions (withDynasties S)) {V : Type}
    [Fintype V] [DecidableEq V] {E : Env V}
    (rho : Model.Run (goldilocksFamily (withDynasties S)) E) (hv : rho.ExecutionValid)
    (cap : Capability) (g : schema.Id) (hg : schema.output cap = some g)
    (i : (goldilocksAdvert A).Idx) (gst : Time)
    (healthy : (weighted (goldilocksLeaders (withDynasties S)) (goldilocksAdvert A) dynasty
      (goldilocksHost (withDynasties S))).healthy rho gst)
    (led : LedOn (goldilocksLeaders (withDynasties S)) (goldilocksAdvert A) rho cap i
      (readyFrom (goldilocksAdvert A) rho gst) rho.horizon) :
    (reads rho).TxLive (delays rho (goldilocksAdvert A).params.catchUp) g
      (healFrom (goldilocksAdvert A) rho cap i gst)
      (delays rho ((goldilocksAdvert A).params.latency cap i)) ∨ rho.HashCollision := by
  refine of_compiled_led (withDynasties S) (p := fun F L N => ∀ rho : Model.Run F E,
    rho.ExecutionValid → (weighted L (goldilocksAdvert A) dynasty N).healthy rho gst →
    LedOn L (goldilocksAdvert A) rho cap i (readyFrom (goldilocksAdvert A) rho gst) rho.horizon →
    (reads rho).TxLive (delays rho (goldilocksAdvert A).params.catchUp) g
      (healFrom (goldilocksAdvert A) rho cap i gst)
      (delays rho ((goldilocksAdvert A).params.latency cap i)) ∨ rho.HashCollision)
    (fun rho hv healthy led => ?_) rho hv healthy led
  by_cases hc : rho.HashCollision
  · exact Or.inr hc
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hn
  · -- without validators nothing is submitted
    have : IsEmpty V := Fintype.card_eq_zero_iff.1 h0
    exact Or.inl fun x t t' _ _ _ v => isEmptyElim v
  refine (Obligations.Growing.healthyLive_of_facts (withDynasties S) A rho hn hv cap g hg i gst
    (compiled_healthyFacts A rho hn hv hc healthy.1 (healthy.2 hn)) (prog_of_led led)).imp_left
    fun h => ?_
  have e : reads rho = (chainTrace rho).map Blocks.ledgerOf := ledgerTrace rho
  rw [e]
  exact proposalLive_txLive hv
    (Obligations.meetsObligations_admissible (withDynasties S) A).catchUp_pos healthy.1.1
    (gst_le_heal (Obligations.K (withDynasties S) A) rho cap i gst) h

end Consensus.Goldilocks.DynastyRule
end

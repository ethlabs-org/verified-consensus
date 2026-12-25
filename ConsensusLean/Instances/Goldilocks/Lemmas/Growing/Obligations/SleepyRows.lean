module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.RunMap
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.SleepyNumbers
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.Family
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.QuorumFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Concrete.Endpoint
import ConsensusLean.Lemmas.Problem.Facts.Transfer
import ConsensusLean.Lemmas.Shape.Trace

public section

/-! # The sleepy guarantees for every setup

`compiled_rows` and `compiled_persists` give the sleepy and outage guarantees of one run from
`FaultyFail`, for any quorum rule and any advert with the sleepy numbers. `goldilocks_sleepyCorrect`
adds the stock rule, at which the participation of the regimes gives `FaultyFail`. No timing
assumption is used. -/

namespace Consensus.Goldilocks.Obligations.Growing
open Model AsChainShape Shape Simulation Blocks

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

/-- Chains to ledgers and proposals to transactions: the two sleepy rows on one run of the compiled
shape, at its leaders, from `FaultyFail`. -/
theorem compiled_rows (S : Setup)
    {K : Advert} (hK : SleepyNumbers S K.contract)
    (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (hv : rho.ExecutionValid)
    {cap : Capability} {g : schema.Id} (hc : cap ≠ .final) (hg : schema.output cap = some g)
    (hs : Sleepy (shapeLeaders S) K rho)
    (hF : ¬ rho.HashCollision → FaultyFail (goldilocksRunMap S rho hn hv).trace
      (goldilocksRunMap S rho hn hv).honest rho.horizon) :
    ((reads rho).ReadySafe (delays rho K.params.catchUp) g 0 ∨
      rho.HashCollision) ∧
    ∀ i, LedOn (shapeLeaders S) K rho cap i 0 rho.horizon →
      (reads rho).TxLive (delays rho K.params.catchUp) g 0
        (delays rho (K.params.latency cap i)) ∨ rho.HashCollision := by
  by_cases hcol : rho.HashCollision
  · exact ⟨.inr hcol, fun _ _ => .inr hcol⟩
  replace hF := hF hcol
  have hsys := (sleepy_iff (K := K) (shapeLeaders_observes _) rho).2 hs
  rw [shapeLeaders_progress] at hsys
  have hcap : cap = .available ∨ cap = .stable := by cases cap <;> simp_all
  have e : reads rho = (chainTrace rho).map ledgerOf := ledgerTrace rho
  rw [e]
  refine ⟨(sleepySafe_of_faultyFail _ hK rho hn hv cap g hcap hg hsys hF).imp_left fun h =>
    h.map ledgerOf_prefix, fun i hi => ?_⟩
  refine (sleepyLive_of_faultyFail _ hK rho hn hv cap g hcap hg i hsys hF ?_).imp_left fun h => ?_
  · have h : (sysOf schema (compiled (goldilocks S)) V).prog
        ((shapeLeaders S).progress V) K.contract cap i 0
        rho.horizon ⟨E, rho⟩ := hi
    rw [shapeLeaders_progress] at h
    exact h
  · exact proposalLive_txLive hv
      (by change 1 ≤ K.contract.params.catchUp; rw [hK.catchUp]; decide) hs.1 le_rfl h

/-- Persistence on one run of the compiled shape, at its leaders, from `FaultyFail`. -/
theorem compiled_persists (S : Setup)
    {K : Advert} (hK : SleepyNumbers S K.contract)
    (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (hv : rho.ExecutionValid) {g : schema.Id} (hg : schema.output .stable = some g)
    {T b₀ b₁ : Time}
    (ho : Outage (shapeLeaders S) K rho T b₀ b₁)
    (hF : ¬ rho.HashCollision → FaultyFail (goldilocksRunMap S rho hn hv).trace
      (goldilocksRunMap S rho hn hv).honest rho.horizon) :
    (reads rho).ProtectedReadyFrom (delays rho K.params.catchUp) g
      ((schema.output .available).getD g) T
      (b₁ + delays rho K.params.recovery) ∨ rho.HashCollision := by
  by_cases hcol : rho.HashCollision
  · exact .inr hcol
  have hsys := (outage_iff (K := K) (shapeLeaders_observes _) rho T b₀ b₁).2 ho
  rw [shapeLeaders_progress] at hsys
  have e : reads rho = (chainTrace rho).map ledgerOf := ledgerTrace rho
  rw [e]
  refine (persists_of_faultyFail _ hK rho hn hv g hg T b₀ b₁ hsys
    (hF hcol)).imp_left fun h => ?_
  unfold Trace.ProtectedReadyFrom
  rw [Trace.map_point]
  exact h.map ledgerOf_prefix

/-- **Goldilocks is correct when sleepy, for every setup with the stock rule**, at any advert with
the sleepy numbers. -/
theorem goldilocks_sleepyCorrect (S : Setup) [S.Stock] {K : Advert}
    (hK : SleepyNumbers S K.contract) : SleepyCorrect (goldilocksLeaders S) K := by
  refine (iff_compiled S fun _ L => SleepyCorrect L K).2 fun V _ _ E rho hs => ?_
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hn
  · have : IsEmpty V := Fintype.card_eq_zero_iff.1 h0
    exact .inl ⟨fun _ _ _ _ _ => ⟨fun u => isEmptyElim u, fun u => isEmptyElim u⟩,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ v => isEmptyElim v, fun _ _ _ _ _ _ u => isEmptyElim u⟩
  refine or_failure_of_valid hs fun hv hc => ?_
  have hθ : (1 / 2 : ℚ) ≤ K.contract.params.θ := hK.θ.ge
  have rows := fun (cap : Capability) (g : schema.Id) hf hg hS =>
    compiled_rows S hK rho hn hv (cap := cap) (g := g) hf hg hS fun _ =>
      goldilocks_sleepyFaultyFail S rho hn hv _ hθ hv (by
        rw [← shapeLeaders_progress]
        exact (sleepy_iff (shapeLeaders_observes _) rho).2 hS)
  exact {
    sleepySafe := fun cap g hf hg hS => (rows cap g hf hg hS).1.resolve_right hc
    sleepyLive := fun cap g hf hg i hS hP => ((rows cap g hf hg hS).2 i hP).resolve_right hc
    persists := fun g hg T b₀ b₁ hO => (compiled_persists S hK rho hn hv hg hO fun _ =>
      goldilocks_outageFaultyFail S rho hn hv _ hθ hv T b₀ b₁ (by
        rw [← shapeLeaders_progress]
        exact (outage_iff (shapeLeaders_observes _) rho T b₀ b₁).2 hO)).resolve_right hc }

end Consensus.Goldilocks.Obligations.Growing

end

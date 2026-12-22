module
public import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.GoldilocksLink
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.RunMap
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.QuorumFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.Family
import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Counted
import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.OnRuns
import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.ClaimReductionEdges
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ContractDefs
import ConsensusLean.Lemmas.Model.OneRun
import ConsensusLean.Lemmas.Problem.Facts.Transfer
import ConsensusLean.Lemmas.Shape.Trace

public section

/-! # The sleepy rows of Goldilocks with dynasties

`goldilocks_sleepySafe` and `goldilocks_sleepyLive` are the rows `RunTable.sleepySafe` and
`RunTable.sleepyLive` at the sleepy regime of dynasties: participation as in static Goldilocks, and
`NoFaultyQuorum`, which bounds the faulty weight in the tables that test a block when it is first
accepted. `NoFaultyQuorum` gives `FaultyFail` on the run, and the sleepy reductions use nothing else
about the quorum rule. -/

namespace Consensus.Goldilocks.DynastyRule
open Model TableRule AsChainShape Shape Simulation Blocks Generic Obligations

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

/-- **`FaultyFail` with dynasties**: on a valid run without a hash collision, the bound on the
faulty weight in the tables in use (`NoFaultyQuorum`) says that the validators faulty when a block
is first accepted are not a quorum for it. The sleepy and outage rows use the rule only through
this. -/
theorem compiled_faultyFail (S : Setup)
    (rho : Model.Run (compiled (goldilocks (withDynasties S))) E) (hn : 1 ≤ Fintype.card V)
    (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision)
    (hq : NoFaultyQuorum dynasty (compiledHost (withDynasties S) (pubOf E) hn) rho) (b : Time) :
    FaultyFail (goldilocksRunMap (withDynasties S) rho hn hv).trace
      (goldilocksRunMap (withDynasties S) rho hn hv).honest b := by
  rw [goldilocksRunMap_trace, goldilocksRunMap_honest]
  exact faultyFail_of_tablesShort ((dynasty.quorum_rule _ _).symm.trans (dynasty_quorum _))
    ((compiled_link rho hn hv hc).tablesShort hv hq b)

/-- **Sleepy safety and proposal liveness on one run**, for any quorum rule with `FaultyFail`. -/
private theorem compiled_sleepy (S : Setup) (A : ContractAssumptions S)
    (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (hv : rho.ExecutionValid) (hF : SleepyFaultyFail (goldilocksRunMap S rho hn hv) (K S A))
    {cap : Capability} {g : schema.Id} (hcap : cap = .available ∨ cap = .stable)
    (hg : schema.output cap = some g)
    (hs : (Sys (goldilocks S) V).Sleepy (shapeProgress (goldilocks S) V).toExternal (K S A)
      ⟨E, rho⟩) :
    ((chainTrace rho).ReadySafe ((Sys (goldilocks S) V).cDur (K S A) ⟨E, rho⟩) g 0 ∨
      rho.HashCollision) ∧
    ∀ i, (Sys (goldilocks S) V).prog (shapeProgress (goldilocks S) V) (K S A) cap i 0 rho.horizon
        ⟨E, rho⟩ →
      ProposalLiveReady rho ((Sys (goldilocks S) V).cDur (K S A) ⟨E, rho⟩) g 0
        ((K S A).params.latency cap i) ∨ rho.HashCollision := by
  sorry

/-- Chains to ledgers and proposals to transactions: the two rows on one run of the compiled shape,
at its leaders, from the dynasty bound. -/
private theorem compiled_rows (S : Setup) (A : ContractAssumptions (withDynasties S))
    (rho : Model.Run (compiled (goldilocks (withDynasties S))) E) (hn : 1 ≤ Fintype.card V)
    (hv : rho.ExecutionValid)
    {cap : Capability} {g : schema.Id} (hc : cap ≠ .final) (hg : schema.output cap = some g)
    (hs : Sleepy (shapeLeaders (withDynasties S)) (goldilocksAdvert A) rho)
    (hq : NoFaultyQuorum dynasty (compiledHost (withDynasties S) (pubOf E) hn) rho) :
    ((reads rho).ReadySafe (delays rho (goldilocksAdvert A).params.catchUp) g 0 ∨
      rho.HashCollision) ∧
    ∀ i, LedOn (shapeLeaders (withDynasties S)) (goldilocksAdvert A) rho cap i 0 rho.horizon →
      (reads rho).TxLive (delays rho (goldilocksAdvert A).params.catchUp) g 0
        (delays rho ((goldilocksAdvert A).params.latency cap i)) ∨ rho.HashCollision := by
  by_cases hcol : rho.HashCollision
  · exact ⟨.inr hcol, fun _ _ => .inr hcol⟩
  have hF : SleepyFaultyFail (goldilocksRunMap (withDynasties S) rho hn hv)
      (K (withDynasties S) A) := fun _ _ => compiled_faultyFail S rho hn hv hcol hq _
  have hsys := (sleepy_iff (K := goldilocksAdvert A) (shapeLeaders_observes _) rho).2 hs
  rw [shapeLeaders_progress] at hsys
  have hcap : cap = .available ∨ cap = .stable := by cases cap <;> simp_all
  obtain ⟨hsafe, hlive⟩ := compiled_sleepy _ A rho hn hv hF hcap hg hsys
  have e : reads rho = (chainTrace rho).map ledgerOf := ledgerTrace rho
  rw [e]
  refine ⟨hsafe.imp_left fun h => h.map ledgerOf_prefix, fun i hi => ?_⟩
  refine (hlive i ?_).imp_left fun h => ?_
  · have h : (sysOf schema (compiled (goldilocks (withDynasties S))) V).prog
        ((shapeLeaders (withDynasties S)).progress V) (goldilocksAdvert A).contract cap i 0
        rho.horizon ⟨E, rho⟩ := hi
    rw [shapeLeaders_progress] at h
    exact h
  · exact proposalLive_txLive hv (by change 1 ≤ (19 : Nat); decide) hs.1 le_rfl h

/-- What holds of the compiled shape, its node and its leaders holds of `goldilocksFamily`, its node
and its leaders. -/
private theorem of_compiled_leaders (S : Setup)
    {p : ∀ F : ProtocolFamily schema, (∀ pub : Public, 1 ≤ pub.n → Host F pub) → Leaders F → Prop}
    (h : p (compiled (goldilocks S)) (compiledHost S) (shapeLeaders S)) :
    p (goldilocksFamily S) (goldilocksHost S) (goldilocksLeaders S) :=
  of_compiled S (p := fun F N => ∀ L : Leaders F, HEq L (goldilocksLeaders S) → p F N L)
    (fun _ hL => eq_of_heq (hL.trans (leaders_heq S)) ▸ h) _ HEq.rfl

/-- Both rows, at the regime of dynasties. -/
private theorem goldilocks_rows (S : Setup) (A : ContractAssumptions (withDynasties S))
    (rho : Model.Run (goldilocksFamily (withDynasties S)) E) (hn : 1 ≤ Fintype.card V)
    (hv : rho.ExecutionValid) {cap : Capability} {g : schema.Id} (hc : cap ≠ .final)
    (hg : schema.output cap = some g)
    (hs : (weighted (goldilocksLeaders (withDynasties S)) (goldilocksAdvert A) dynasty
      (goldilocksHost (withDynasties S))).sleepy rho) :
    ((reads rho).ReadySafe (delays rho (goldilocksAdvert A).params.catchUp) g 0 ∨
      rho.HashCollision) ∧
    ∀ i, LedOn (goldilocksLeaders (withDynasties S)) (goldilocksAdvert A) rho cap i 0
        rho.horizon →
      (reads rho).TxLive (delays rho (goldilocksAdvert A).params.catchUp) g 0
        (delays rho ((goldilocksAdvert A).params.latency cap i)) ∨ rho.HashCollision :=
  of_compiled_leaders (withDynasties S) (p := fun F N L => ∀ rho : Model.Run F E,
      rho.ExecutionValid → (weighted L (goldilocksAdvert A) dynasty N).sleepy rho →
      ((reads rho).ReadySafe (delays rho (goldilocksAdvert A).params.catchUp) g 0 ∨
        rho.HashCollision) ∧
      ∀ i, LedOn L (goldilocksAdvert A) rho cap i 0 rho.horizon →
        (reads rho).TxLive (delays rho (goldilocksAdvert A).params.catchUp) g 0
          (delays rho ((goldilocksAdvert A).params.latency cap i)) ∨ rho.HashCollision)
    (fun rho hv hs => compiled_rows S A rho hn hv hc hg hs.1 (hs.2 hn)) rho hv hs

/-- **Ready readers agree and never roll back** (`RunTable.sleepySafe`), with dynasties. -/
theorem goldilocks_sleepySafe (S : Setup) (A : ContractAssumptions (withDynasties S))
    (rho : Model.Run (goldilocksFamily (withDynasties S)) E) (hn : 1 ≤ Fintype.card V)
    (hv : rho.ExecutionValid) (cap : Capability) (g : schema.Id) (hc : cap ≠ .final)
    (hg : schema.output cap = some g)
    (hs : (weighted (goldilocksLeaders (withDynasties S)) (goldilocksAdvert A) dynasty
      (goldilocksHost (withDynasties S))).sleepy rho) :
    (reads rho).ReadySafe (delays rho (goldilocksAdvert A).params.catchUp) g 0 ∨
      rho.HashCollision :=
  (goldilocks_rows S A rho hn hv hc hg hs).1

/-- **Transactions reach the available and stable outputs** (`RunTable.sleepyLive`), with
dynasties. -/
theorem goldilocks_sleepyLive (S : Setup) (A : ContractAssumptions (withDynasties S))
    (rho : Model.Run (goldilocksFamily (withDynasties S)) E) (hn : 1 ≤ Fintype.card V)
    (hv : rho.ExecutionValid) (cap : Capability) (g : schema.Id) (hc : cap ≠ .final)
    (hg : schema.output cap = some g) (i : (goldilocksAdvert A).Idx)
    (hs : (weighted (goldilocksLeaders (withDynasties S)) (goldilocksAdvert A) dynasty
      (goldilocksHost (withDynasties S))).sleepy rho)
    (hl : LedOn (goldilocksLeaders (withDynasties S)) (goldilocksAdvert A) rho cap i 0
      rho.horizon) :
    (reads rho).TxLive (delays rho (goldilocksAdvert A).params.catchUp) g 0
      (delays rho ((goldilocksAdvert A).params.latency cap i)) ∨ rho.HashCollision :=
  (goldilocks_rows S A rho hn hv hc hg hs).2 i hl

end Consensus.Goldilocks.DynastyRule
end

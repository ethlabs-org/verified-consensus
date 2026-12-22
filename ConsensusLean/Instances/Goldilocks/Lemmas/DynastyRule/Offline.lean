module
public import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.GoldilocksLink
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.RunMap
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.QuorumFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.Family
import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Counted
import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.OnRuns
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Concrete.Endpoint
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ContractDefs
import ConsensusLean.Lemmas.Model.OneRun
import ConsensusLean.Lemmas.Problem.Facts.Transfer
import ConsensusLean.Lemmas.Shape.Trace

public section

/-! # The sleepy and outage rows of Goldilocks with dynasties

`goldilocks_sleepySafe`, `goldilocks_sleepyLive` and `goldilocks_persists` are the rows
`SleepyRun.sleepySafe`, `SleepyRun.sleepyLive` and `SleepyRun.persists` at the sleepy and outage
regimes of dynasties: participation as in static Goldilocks, and `NoFaultyQuorum`, which bounds the
faulty weight in the tables that test a block when it is first accepted. `NoFaultyQuorum` gives
`FaultyFail` on the run (`compiled_faultyFail`), and the rows use nothing else about the quorum
rule. -/

namespace Consensus.Goldilocks.DynastyRule
open Model TableRule AsChainShape Shape Simulation Blocks Obligations
  Obligations.Growing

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

/-- Chains to ledgers and proposals to transactions: the two sleepy rows on one run of the compiled
shape, at its leaders, from the dynasty bound. -/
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
  have hF := compiled_faultyFail S rho hn hv hcol hq rho.horizon
  have hsys := (sleepy_iff (K := goldilocksAdvert A) (shapeLeaders_observes _) rho).2 hs
  rw [shapeLeaders_progress] at hsys
  have hcap : cap = .available ∨ cap = .stable := by cases cap <;> simp_all
  have e : reads rho = (chainTrace rho).map ledgerOf := ledgerTrace rho
  rw [e]
  refine ⟨(sleepySafe_of_faultyFail _ A rho hn hv cap g hcap hg hsys hF).imp_left fun h =>
    h.map ledgerOf_prefix, fun i hi => ?_⟩
  refine (sleepyLive_of_faultyFail _ A rho hn hv cap g hcap hg i hsys hF ?_).imp_left fun h => ?_
  · have h : (sysOf schema (compiled (goldilocks (withDynasties S))) V).prog
        ((shapeLeaders (withDynasties S)).progress V) (goldilocksAdvert A).contract cap i 0
        rho.horizon ⟨E, rho⟩ := hi
    rw [shapeLeaders_progress] at h
    exact h
  · exact proposalLive_txLive hv (by change 1 ≤ (19 : Nat); decide) hs.1 le_rfl h

/-- Persistence on one run of the compiled shape, at its leaders, from the dynasty bound. -/
private theorem compiled_persists (S : Setup) (A : ContractAssumptions (withDynasties S))
    (rho : Model.Run (compiled (goldilocks (withDynasties S))) E) (hn : 1 ≤ Fintype.card V)
    (hv : rho.ExecutionValid) {g : schema.Id} (hg : schema.output .stable = some g)
    {T b₀ b₁ : Time}
    (ho : Outage (shapeLeaders (withDynasties S)) (goldilocksAdvert A) rho T b₀ b₁)
    (hq : NoFaultyQuorum dynasty (compiledHost (withDynasties S) (pubOf E) hn) rho) :
    (reads rho).ProtectedReadyFrom (delays rho (goldilocksAdvert A).params.catchUp) g
      ((schema.output .available).getD g) T
      (b₁ + delays rho (goldilocksAdvert A).params.recovery) ∨ rho.HashCollision := by
  by_cases hcol : rho.HashCollision
  · exact .inr hcol
  have hsys := (outage_iff (K := goldilocksAdvert A) (shapeLeaders_observes _) rho T b₀ b₁).2 ho
  rw [shapeLeaders_progress] at hsys
  have e : reads rho = (chainTrace rho).map ledgerOf := ledgerTrace rho
  rw [e]
  refine (persists_of_faultyFail _ A rho hn hv g hg T b₀ b₁ hsys
    (compiled_faultyFail S rho hn hv hcol hq rho.horizon)).imp_left fun h => ?_
  unfold Trace.ProtectedReadyFrom
  rw [Trace.map_point]
  exact h.map ledgerOf_prefix

/-- What holds of the compiled shape, its node and its leaders holds of `goldilocksFamily`, its node
and its leaders. -/
private theorem of_compiled_leaders (S : Setup)
    {p : ∀ F : ProtocolFamily schema, (∀ pub : Public, 1 ≤ pub.n → Host F pub) → Leaders F → Prop}
    (h : p (compiled (goldilocks S)) (compiledHost S) (shapeLeaders S)) :
    p (goldilocksFamily S) (goldilocksHost S) (goldilocksLeaders S) :=
  of_compiled S (p := fun F N => ∀ L : Leaders F, HEq L (goldilocksLeaders S) → p F N L)
    (fun _ hL => eq_of_heq (hL.trans (leaders_heq S)) ▸ h) _ HEq.rfl

/-- Both sleepy rows, at the regime of dynasties. -/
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

/-- **Ready readers agree and never roll back** (`SleepyRun.sleepySafe`), with dynasties. -/
theorem goldilocks_sleepySafe (S : Setup) (A : ContractAssumptions (withDynasties S))
    (rho : Model.Run (goldilocksFamily (withDynasties S)) E) (hn : 1 ≤ Fintype.card V)
    (hv : rho.ExecutionValid) (cap : Capability) (g : schema.Id) (hc : cap ≠ .final)
    (hg : schema.output cap = some g)
    (hs : (weighted (goldilocksLeaders (withDynasties S)) (goldilocksAdvert A) dynasty
      (goldilocksHost (withDynasties S))).sleepy rho) :
    (reads rho).ReadySafe (delays rho (goldilocksAdvert A).params.catchUp) g 0 ∨
      rho.HashCollision :=
  (goldilocks_rows S A rho hn hv hc hg hs).1

/-- **Transactions reach the available and stable outputs** (`SleepyRun.sleepyLive`), with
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

/-- **The stable output survives an outage** (`SleepyRun.persists`), with dynasties: what a ready
node read as stable at `T` is a prefix of every ready read of the available output from the recovery
point on. -/
theorem goldilocks_persists (S : Setup) (A : ContractAssumptions (withDynasties S))
    (rho : Model.Run (goldilocksFamily (withDynasties S)) E) (hn : 1 ≤ Fintype.card V)
    (hv : rho.ExecutionValid) (g : schema.Id) (hg : schema.output .stable = some g)
    (T b₀ b₁ : Time)
    (ho : (weighted (goldilocksLeaders (withDynasties S)) (goldilocksAdvert A) dynasty
      (goldilocksHost (withDynasties S))).outage rho T b₀ b₁) :
    (reads rho).ProtectedReadyFrom (delays rho (goldilocksAdvert A).params.catchUp) g
      ((schema.output .available).getD g) T
      (b₁ + delays rho (goldilocksAdvert A).params.recovery) ∨ rho.HashCollision :=
  of_compiled_leaders (withDynasties S) (p := fun F N L => ∀ rho : Model.Run F E,
      rho.ExecutionValid → (weighted L (goldilocksAdvert A) dynasty N).outage rho T b₀ b₁ →
      (reads rho).ProtectedReadyFrom (delays rho (goldilocksAdvert A).params.catchUp) g
        ((schema.output .available).getD g) T
        (b₁ + delays rho (goldilocksAdvert A).params.recovery) ∨ rho.HashCollision)
    (fun rho hv ho => compiled_persists S A rho hn hv hg ho.1 (ho.2 hn)) rho hv ho

end Consensus.Goldilocks.DynastyRule
end

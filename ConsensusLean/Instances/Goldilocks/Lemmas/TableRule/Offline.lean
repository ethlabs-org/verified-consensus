module
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.GoldilocksLink
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.RunMap
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.QuorumFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.SleepyNumbers
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.Family
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.SleepyRows
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.OnRuns
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Concrete.Endpoint
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ContractDefs
import ConsensusLean.Lemmas.Model.OneRun
import ConsensusLean.Lemmas.Problem.Facts.Transfer
import ConsensusLean.Lemmas.Shape.Trace

public section

/-! # The sleepy and outage rows of Goldilocks for every policy

`goldilocks_sleepySafe`, `goldilocks_sleepyLive` and `goldilocks_persists` are the rows
`SleepyRun.sleepySafe`, `SleepyRun.sleepyLive` and `SleepyRun.persists` at the sleepy and outage
regimes of a policy: participation as in static Goldilocks, and `NoFaultyQuorum`, which bounds the
faulty weight in the tables that test a block when it is first accepted. `NoFaultyQuorum` gives
`FaultyFail` on the run (`compiled_faultyFail`), and the rows use nothing else about the quorum
rule. -/

namespace Consensus.Goldilocks.TableRule
open Model AsChainShape Shape Simulation Blocks Obligations
  Obligations.Growing

variable {M : Mechanism} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

/-- **`FaultyFail` for every policy**: on a valid run without a hash collision, the bound on the
faulty weight in the tables in use (`NoFaultyQuorum`) says that the validators faulty when a block
is first accepted are not a quorum for it. The sleepy and outage rows use the rule only through
this. -/
theorem compiled_faultyFail (S : Setup) (hS : S.quorum = M.quorum)
    (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision)
    (hq : NoFaultyQuorum M (compiledHost S (pubOf E) hn) rho) (b : Time) :
    FaultyFail (goldilocksRunMap S rho hn hv).trace
      (goldilocksRunMap S rho hn hv).honest b := by
  rw [goldilocksRunMap_trace, goldilocksRunMap_honest]
  exact faultyFail_of_tablesShort (host_counts hS)
    ((compiled_link rho hn hv hc).tablesShort hv hq b)

/-- What holds of the compiled shape, its node and its leaders holds of `goldilocksFamily`, its node
and its leaders. -/
private theorem of_compiled_leaders (S : Setup)
    {p : ∀ F : ProtocolFamily schema, (∀ pub : Public, 1 ≤ pub.n → Host F pub) → Leaders F → Prop}
    (h : p (compiled (goldilocks S)) (compiledHost S) (shapeLeaders S)) :
    p (goldilocksFamily S) (goldilocksHost S) (goldilocksLeaders S) :=
  of_compiled S (p := fun F N => ∀ L : Leaders F, HEq L (goldilocksLeaders S) → p F N L)
    (fun _ hL => eq_of_heq (hL.trans (leaders_heq S)) ▸ h) _ HEq.rfl

/-- Both sleepy rows, at the weighted regime. -/
private theorem goldilocks_rows (S : Setup) (hS : S.quorum = M.quorum)
    {K : Advert} (hK : SleepyNumbers S K.contract)
    (rho : Model.Run (goldilocksFamily S) E) (hn : 1 ≤ Fintype.card V)
    (hv : rho.ExecutionValid) {cap : Capability} {g : schema.Id} (hc : cap ≠ .final)
    (hg : schema.output cap = some g)
    (hs : (weighted (goldilocksLeaders S) K M
      (goldilocksHost S)).sleepy rho) :
    ((reads rho).ReadySafe (delays rho K.params.catchUp) g 0 ∨
      rho.HashCollision) ∧
    ∀ i, LedOn (goldilocksLeaders S) K rho cap i 0
        rho.horizon →
      (reads rho).TxLive (delays rho K.params.catchUp) g 0
        (delays rho (K.params.latency cap i)) ∨ rho.HashCollision :=
  of_compiled_leaders S (p := fun F N L => ∀ rho : Model.Run F E,
      rho.ExecutionValid → (weighted L K M N).sleepy rho →
      ((reads rho).ReadySafe (delays rho K.params.catchUp) g 0 ∨
        rho.HashCollision) ∧
      ∀ i, LedOn L K rho cap i 0 rho.horizon →
        (reads rho).TxLive (delays rho K.params.catchUp) g 0
          (delays rho (K.params.latency cap i)) ∨ rho.HashCollision)
    (fun rho hv hs => compiled_rows S hK rho hn hv hc hg hs.1
      fun hcol => compiled_faultyFail S hS rho hn hv hcol (hs.2 hn) _) rho hv hs

/-- **Ready readers agree and never roll back** (`SleepyRun.sleepySafe`). -/
theorem goldilocks_sleepySafe (S : Setup) (hS : S.quorum = M.quorum)
    {K : Advert} (hK : SleepyNumbers S K.contract)
    (rho : Model.Run (goldilocksFamily S) E) (hn : 1 ≤ Fintype.card V)
    (hv : rho.ExecutionValid) (cap : Capability) (g : schema.Id) (hc : cap ≠ .final)
    (hg : schema.output cap = some g)
    (hs : (weighted (goldilocksLeaders S) K M
      (goldilocksHost S)).sleepy rho) :
    (reads rho).ReadySafe (delays rho K.params.catchUp) g 0 ∨
      rho.HashCollision :=
  (goldilocks_rows S hS hK rho hn hv hc hg hs).1

/-- **Transactions reach the available and stable outputs** (`SleepyRun.sleepyLive`). -/
theorem goldilocks_sleepyLive (S : Setup) (hS : S.quorum = M.quorum)
    {K : Advert} (hK : SleepyNumbers S K.contract)
    (rho : Model.Run (goldilocksFamily S) E) (hn : 1 ≤ Fintype.card V)
    (hv : rho.ExecutionValid) (cap : Capability) (g : schema.Id) (hc : cap ≠ .final)
    (hg : schema.output cap = some g) (i : K.Idx)
    (hs : (weighted (goldilocksLeaders S) K M
      (goldilocksHost S)).sleepy rho)
    (hl : LedOn (goldilocksLeaders S) K rho cap i 0
      rho.horizon) :
    (reads rho).TxLive (delays rho K.params.catchUp) g 0
      (delays rho (K.params.latency cap i)) ∨ rho.HashCollision :=
  (goldilocks_rows S hS hK rho hn hv hc hg hs).2 i hl

/-- **The stable output survives an outage** (`SleepyRun.persists`): what a ready
node read as stable at `T` is a prefix of every ready read of the available output from the recovery
point on. -/
theorem goldilocks_persists (S : Setup) (hS : S.quorum = M.quorum)
    {K : Advert} (hK : SleepyNumbers S K.contract)
    (rho : Model.Run (goldilocksFamily S) E) (hn : 1 ≤ Fintype.card V)
    (hv : rho.ExecutionValid) (g : schema.Id) (hg : schema.output .stable = some g)
    (T b₀ b₁ : Time)
    (ho : (weighted (goldilocksLeaders S) K M
      (goldilocksHost S)).outage rho T b₀ b₁) :
    (reads rho).ProtectedReadyFrom (delays rho K.params.catchUp) g
      ((schema.output .available).getD g) T
      (b₁ + delays rho K.params.recovery) ∨ rho.HashCollision :=
  of_compiled_leaders S (p := fun F N L => ∀ rho : Model.Run F E,
      rho.ExecutionValid → (weighted L K M N).outage rho T b₀ b₁ →
      (reads rho).ProtectedReadyFrom (delays rho K.params.catchUp) g
        ((schema.output .available).getD g) T
        (b₁ + delays rho K.params.recovery) ∨ rho.HashCollision)
    (fun rho hv ho => compiled_persists S hK rho hn hv hg ho.1
      fun hcol => compiled_faultyFail S hS rho hn hv hcol (ho.2 hn) _) rho hv ho

end Consensus.Goldilocks.TableRule
end

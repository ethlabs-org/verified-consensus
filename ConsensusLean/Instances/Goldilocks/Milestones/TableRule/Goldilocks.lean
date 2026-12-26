module
public import ConsensusLean.Instances.Goldilocks.Statements.Correct
public import ConsensusLean.Instances.Goldilocks.TableRule.Host
public import ConsensusLean.Instances.Goldilocks.TableRule.View

@[expose] public section

/-! # Goldilocks is correct while its validator set changes by any policy (statement)

**Not certified.** `GoldilocksWith M r` is the text of the certified `GoldilocksDynamicCorrect`,
with a mechanism `M` in the place of dynasties and `r` handoffs in the place of three. At `dynasty`
and `3` the two are the same by definition (`goldilocksDynamicCorrect`, `Proofs/DynastyRule/Main`).
-/

namespace Consensus.Goldilocks.TableRule
open AsChainShape

/-- The setup `S`, counting finality with `M`. -/
def withPolicy (M : Mechanism) (S : Setup) : Setup := { S with quorum := M.quorum }

/-- **Goldilocks is correct while its validator set changes by `M`**, the always and the
sleepy guarantees for every setup, and every finalized request takes effect within `r` handoffs,
each of four final latencies and four delays, and the catch-up. -/
def GoldilocksWith (M : Mechanism) (r : Nat) : Prop :=
  (∀ c, (schema.output c).isSome) ∧
  ∀ S : Setup,
    let L := goldilocksLeaders (withPolicy M S)
    let N := goldilocksHost (withPolicy M S)
    let W := views M N
    let K₀ := goldilocksSleepyAdvert (withPolicy M S)
    (∀ pub hn, (N pub hn).CountsWith M) ∧
    Dynamic.AlwaysCorrect W (goldilocksTxs (withPolicy M S)) (1 / 3) ∧
    Dynamic.SleepyCorrect L K₀ W ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V], K₀.params.Room (Fintype.card V) →
      SleepyOccurs L K₀ (Dynamic.regimes L K₀ W) V) ∧
    ∀ A : ContractAssumptions (withPolicy M S),
      let K := goldilocksAdvert A
      let D := fun i => r * (4 * (K.params.latency .final i + 1))
      K.params.OptimalFaultTolerance ∧
      Dynamic.HealthyCorrect L K W D ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V], K.params.Room (Fintype.card V) →
        Occurs L K (Dynamic.regimes L K W) V ∧ Dynamic.ChangesOccur L K W D V

end Consensus.Goldilocks.TableRule
end

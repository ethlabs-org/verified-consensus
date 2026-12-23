module
public import ConsensusLean.Instances.Goldilocks.DynastyRule.Spec
public import ConsensusLean.Instances.Goldilocks.Statements.Obligations
public import ConsensusLean.Instances.Goldilocks.TableRule.Host
public import ConsensusLean.Instances.Goldilocks.TableRule.View

@[expose] public section

/-! # Goldilocks is correct while its validator set changes (statement) -/

namespace Consensus.Goldilocks
open TableRule DynastyRule AsChainShape

/-- The setup `S`, counting finality with dynasties. -/
def DynastyRule.withDynasties (S : Setup) : Setup := { S with quorum := dynasty.quorum }

/-- **Goldilocks with dynasties is correct while its validator set changes.** For every setup and
every assumption set, at the leaders and numbers of static Goldilocks: two conflicting final reads
convict a third of the weight of a set used on both sides; the sleepy and healthy guarantees hold
with faults bounded by weight; every finalized request takes effect, counted from when an honest
node finalized it or from the heal point, within twelve final latencies, twelve delays and the
catch-up; and all this occurs. The node counts with the sets that it shows. -/
def GoldilocksDynamicCorrect : Prop :=
  (∀ c, (schema.output c).isSome) ∧
  ∀ (S : Setup) (A : ContractAssumptions (withDynasties S)),
    let L := goldilocksLeaders (withDynasties S)
    let K := goldilocksAdvert A
    let N := goldilocksHost (withDynasties S)
    let W := views dynasty N
    let D := fun i => 3 * (4 * (K.params.latency .final i + 1))
    (∀ pub hn, (N pub hn).CountsWith dynasty) ∧ K.params.OptimalFaultTolerance ∧
      Dynamic.AlwaysCorrect W (goldilocksTxs (withDynasties S)) (1 / 3) ∧
      Dynamic.SleepyCorrect L K W ∧
      Dynamic.HealthyCorrect L K W D ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V], K.params.Room (Fintype.card V) →
        Occurs L K (Dynamic.regimes L K W) V ∧ Dynamic.ChangesOccur L K W D V

end Consensus.Goldilocks
end

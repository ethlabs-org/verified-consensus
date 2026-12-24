module
public import ConsensusLean.Milestones.SysOf
public import ConsensusLean.Instances.Goldilocks.DynastyRule.Dynamic
public import ConsensusLean.Instances.Goldilocks.Milestones.TableRule.Statement

@[expose] public section

/-! # Goldilocks with dynasties is correct (statement) -/

namespace Consensus.Goldilocks.DynastyRule
open TableRule AsChainShape

/-- The public deadline of dynasties, in message delays: three handoffs of four final latencies
each, however many requests wait. -/
def deadline (K : Advert) (i : K.Idx) (_waiting : Nat) : Nat :=
  3 * (4 * (K.params.latency .final i + 1))

/-- **Goldilocks with dynasties is correct.** For every setup and every assumption set, at the
leaders and numbers of static Goldilocks and the public deadline of dynasties:

* it is correct while the validator set changes (`TableRule.Correct`);
* on every valid run, conflicting final reads convict a third of the weight of one table used on
  both sides, and a final read is exactly the finalized chain's transactions, each once; or
  honest nodes saw a hash collision. -/
def GoldilocksDynastyCorrect : Prop :=
  ∀ (S : Setup) (A : ContractAssumptions (withDynasties S)),
    let L := goldilocksLeaders (withDynasties S)
    let K := goldilocksAdvert A
    let N := goldilocksHost (withDynasties S)
    TableRule.Correct L K dynasty (deadline K) N ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (hn : 1 ≤ Fintype.card V) (E : Env V)
      (rho : Model.Run (goldilocksFamily (withDynasties S)) E), rho.ExecutionValid →
      ∀ g, schema.output .final = some g →
        (SharedAccountable K dynasty (N (Model.pubOf E) hn) rho g ∧
          ExactRead (N (Model.pubOf E) hn) rho g) ∨ rho.HashCollision

end Consensus.Goldilocks.DynastyRule
end

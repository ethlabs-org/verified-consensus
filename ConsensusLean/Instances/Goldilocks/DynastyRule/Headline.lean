module
public import ConsensusLean.Instances.Goldilocks.DynastyRule.Spec
public import ConsensusLean.Instances.Goldilocks.TableRule.Host
public import ConsensusLean.Instances.Goldilocks.Statements.Obligations

@[expose] public section

/-! # Goldilocks with dynasties is correct (statement) -/

namespace Consensus.Goldilocks.DynastyRule
open TableRule AsChainShape

/-- The setup `S`, counting finality with dynasties. -/
def withDynasties (S : Setup) : Setup := { S with quorum := dynasty.quorum }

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
      (rho : Model.Run (goldilocksFamily (withDynasties S)) E), rho.StructuralValid →
      ∀ g, schema.output .final = some g →
        (SharedAccountable K dynasty (N (Model.pubOf E) hn) rho g ∧
          ExactRead (N (Model.pubOf E) hn) rho g) ∨ rho.HashCollision

end Consensus.Goldilocks.DynastyRule
end

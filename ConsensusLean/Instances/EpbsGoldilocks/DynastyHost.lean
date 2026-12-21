module
public import ConsensusLean.Instances.Goldilocks.DynastyRule.Spec
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct

@[expose] public section

/-! # ePBS Goldilocks with dynasties is correct (statement) -/

namespace Consensus.EpbsGoldilocks
open Model Goldilocks.TableRule Goldilocks.DynastyRule

/-- The state of `epbsFamily ep` holds the node in its field `node`, with the clock `time`. -/
noncomputable def epbsHost (ep : EpbsParams) (pub : Public) (hn : 1 ≤ pub.n) :
    Host (epbsFamily ep) pub where
  P := (clock ep pub hn).toParams
  A := epbsAC (clock ep pub hn)
  node (st : Family.Local ep pub) := st.node
  now (st : Family.Local ep pub) := st.time

/-- The parameters `ep`, counting finality with dynasties. -/
def withDynasties (ep : EpbsParams) : EpbsParams := { ep with quorum := dynasty.quorum }

/-- **ePBS Goldilocks with dynasties is correct.** For every parameter set whose timeout is at
least three times the number of FG slots, at the leaders and numbers of static ePBS and the public
deadline of dynasties:

* it is correct while the validator set changes (`TableRule.Correct`);
* on every valid run, conflicting final reads convict a third of the weight of one table used on
  both sides, or honest nodes saw a hash collision. -/
def EpbsDynastyCorrect : Prop :=
  ∀ ep : EpbsParams, 3 * ep.fgSlots ≤ ep.timeout →
    let L := epbsLeaders (withDynasties ep)
    let K := epbsAdvert (withDynasties ep)
    let N := epbsHost (withDynasties ep)
    Goldilocks.TableRule.Correct L K dynasty (Goldilocks.DynastyRule.deadline K) N ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (hn : 1 ≤ Fintype.card V) (E : Env V)
      (rho : Model.Run (epbsFamily (withDynasties ep)) E), rho.ExecutionValid →
      ∀ g, epbsSchema.output .final = some g →
        SharedAccountable K dynasty (N (pubOf E) hn) rho g ∨ rho.HashCollision

end Consensus.EpbsGoldilocks
end

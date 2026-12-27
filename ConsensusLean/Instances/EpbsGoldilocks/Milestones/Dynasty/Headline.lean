module
public import ConsensusLean.Milestones.SysOf
public import ConsensusLean.Instances.EpbsGoldilocks.DynastyCorrect
public import ConsensusLean.Instances.Goldilocks.Milestones.DynastyRule.Headline

@[expose] public section

/-! # ePBS Goldilocks with dynasties is correct (statement) -/

namespace Consensus.EpbsGoldilocks
open Model Goldilocks.TableRule Goldilocks.DynastyRule

/-- **ePBS Goldilocks with dynasties is correct.** For every parameter set, at the leaders and
numbers of static ePBS and the public deadline of dynasties:

* if the timeout is at least three times the number of FG slots, it is correct while the validator
  set changes (`TableRule.Correct`);
* on every valid run, whatever the timeout and the network: no honest validator is convicted, final
  is a prefix of stable and stable of available, final never rolls back, and conflicting final reads
  convict a third of the weight of one table used on both sides or honest nodes saw a hash
  collision. These are the rows of `RunTable` that assume no regime, so the table is taken at
  regimes that never hold. Below the timeout of the first part, this is all that is claimed.

Unlike Goldilocks, it does not claim that a final read is exactly the finalized chain's
transactions: in the first part, a read contains all transactions of the finalized beacon blocks'
inputs, and may also contain those of released payloads, about which nothing is claimed here. A
request that is only in a payload can appear in a final read without changing the validator set; the
deadline counts only requests in beacon inputs. -/
def EpbsDynastyCorrect : Prop :=
  ∀ ep : EpbsParams,
    let L := epbsLeaders (withDynasties ep)
    let K := epbsAdvert (withDynasties ep)
    let N := epbsHost (withDynasties ep)
    (3 * ep.fgSlots ≤ ep.timeout →
      Goldilocks.TableRule.Correct L K dynasty (Goldilocks.DynastyRule.deadline K) N) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (hn : 1 ≤ Fintype.card V) (E : Env V)
      (rho : Model.Run (epbsFamily (withDynasties ep)) E), rho.ExecutionValid →
      RunTable L K rho (fun _ => False) False (fun _ _ _ => False)
        (SharedAccountable K dynasty (N (pubOf E) hn) rho)

end Consensus.EpbsGoldilocks
end

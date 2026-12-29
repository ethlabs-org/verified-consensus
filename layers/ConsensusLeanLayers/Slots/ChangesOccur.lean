module
public import ConsensusLeanLayers.Slots.Changing
public import ConsensusLean.Instances.EpbsGoldilocks.TableHost
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.MassExit
public import ConsensusLean.Instances.Goldilocks.Statements.Correct
public import ConsensusLean.Instances.Goldilocks.TableRule.Host
public import ConsensusLean.Instances.Goldilocks.TableRule.View
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.TableRule.ChangesOccur
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ContractDefs
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.Family
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.ChangesOccur
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.View
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Changes of the validator set occur, if requests become final

`goldilocks_changes_of` and `epbs_changes_of` prove the certified clause `ChangesOccur`, for every
mechanism that hands over and settles, from `HealthyRows`: on a healthy run requests become final,
and finality is fresh. The runs are the library's. -/

namespace Consensus.Layers.Slots.Changing

open Consensus Model Goldilocks Goldilocks.TableRule Goldilocks.AsChainShape

variable {M : Mechanism} {n : Nat} {V : Type} [Fintype V] [DecidableEq V]

/-- **Changes occur in Goldilocks**, for every mechanism that hands over and settles. -/
theorem goldilocks_changes_of {S : Setup} (hS : S.quorum = M.quorum) (hM : M.HandsOver)
    (one : 1 ≤ n) (settles : M.Settles n) (A : ContractAssumptions S)
    (hr : (goldilocksAdvert A).params.Room (Fintype.card V))
    (rows : ∀ {E : Env V} (hn : 1 ≤ (pubOf E).n) (rho : Run (goldilocksFamily S) E),
      rho.ExecutionValid → ¬ rho.HashCollision → ∀ i,
        HealthyRows (goldilocksLeaders S) (goldilocksAdvert A) M (goldilocksHost S (pubOf E) hn)
          ((goldilocksAdvert A).params.latency .final) rho i 0) :
    Dynamic.ChangesOccur (goldilocksLeaders S) (goldilocksAdvert A) (views M (goldilocksHost S))
      (lag n (goldilocksAdvert A)) V :=
  changesOccur_view (room_pos hr) (fun _ _ => rfl)
    (goldilocks_changesOccur one S hS hM settles A.healthy V (room_pos hr) hr
      fun _ rho hv hd => rows (room_pos hr) rho hv hd)

open EpbsGoldilocks in
/-- **Changes occur in ePBS**, for every mechanism that hands over and settles. -/
theorem epbs_changes_of {ep : EpbsParams} (hS : ep.quorum = M.quorum) (hM : M.HandsOver)
    (one : 1 ≤ n) (settles : M.Settles n)
    (hr : (epbsAdvert ep).params.Room (Fintype.card V))
    {ℓ : ℕ+ → Nat} (rows : ∀ {E : Env V} (hn : 1 ≤ (pubOf E).n) (rho : Run (epbsFamily ep) E),
      rho.ExecutionValid → ¬ rho.HashCollision → ∀ i,
        HealthyRows (epbsLeaders ep) (epbsAdvert ep) M (epbsHost ep (pubOf E) hn) ℓ rho i 0) :
    Dynamic.ChangesOccur (epbsLeaders ep) (epbsAdvert ep) (views M (epbsHost ep))
      (lag n (epbsAdvert ep)) V :=
  changesOccur_view (room_pos hr) (fun _ _ => rfl)
    (epbs_changesOccur hM one settles ep hS V (room_pos hr) hr
      fun _ rho hv hd => rows (room_pos hr) rho hv hd)

end Consensus.Layers.Slots.Changing

/-- info: 'Consensus.Layers.Slots.Changing.goldilocks_changes_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.Changing.goldilocks_changes_of

/-- info: 'Consensus.Layers.Slots.Changing.epbs_changes_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.Changing.epbs_changes_of
end

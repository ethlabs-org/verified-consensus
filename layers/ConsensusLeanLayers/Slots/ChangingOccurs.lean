module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
public import ConsensusLean.Instances.EpbsGoldilocks.TableHost
public import ConsensusLean.Instances.Goldilocks.TableRule.Host
public import ConsensusLean.Instances.Goldilocks.TableRule.View
public import ConsensusLean.Instances.Goldilocks.Statements.Correct
import ConsensusLeanLayers.Slots.CertifiedOccurs
import ConsensusLeanLayers.Slots.EpbsSteady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.TableRule.OccursIf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.TableRule.QuorumFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Realizable
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.Family
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.OccursIf
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.View

public section

/-! # The situations of a changing validator set occur, from the layers

`goldilocks_occurs_of` and `epbs_occurs_of` prove the clauses of the certified
`GoldilocksDynamicCorrect` and `EpbsDynamicCorrect` that the sleepy, the outage and the healthy
situation occur, for every mechanism. The first starts from their clause `SleepyCorrect`. The second
needs more of the protocol, because an outside builder waits for votes: that nodes follow the block
of an honest proposer (`EpbsSteady`). That changes happen is in `Slots/ChangesOccur`. -/

namespace Consensus.Layers.Slots.Changing

open Consensus Model Goldilocks Goldilocks.TableRule Goldilocks.AsChainShape

/-- **The certified situations of Goldilocks occur** while its validator set changes by `M`. -/
theorem goldilocks_occurs_of (S : Setup) (M : Mechanism)
    (h : Dynamic.SleepyCorrect (goldilocksLeaders S) (goldilocksSleepyAdvert S)
      (views M (goldilocksHost S))) :
    let L := goldilocksLeaders S
    let W := views M (goldilocksHost S)
    (∀ (V : Type) [Fintype V] [DecidableEq V], let K := goldilocksSleepyAdvert S
      K.params.Room (Fintype.card V) → SleepyOccurs L K (Dynamic.regimes K W) V) ∧
    ∀ (A : ContractAssumptions S) (V : Type) [Fintype V] [DecidableEq V],
      let K := goldilocksAdvert A
      K.params.Room (Fintype.card V) → Occurs L K (Dynamic.regimes K W) V := by
  have live : ∀ {V : Type} [Fintype V] [DecidableEq V] {K : Advert},
      Obligations.SleepyNumbers S K.contract →
      K.params.catchUp = (goldilocksSleepyAdvert S).params.catchUp →
      ∀ {E : Env V} (hn : 1 ≤ (pubOf E).n)
        (rho : Model.Run (goldilocksFamily S) E), rho.ExecutionValid → ¬ rho.HashCollision →
        NoFaultyQuorum M (goldilocksHost S (pubOf E) hn) rho → ∀ cap g, cap ≠ .final →
        schema.output cap = some g → ∀ i, Sleepy K rho →
          LedOn (goldilocksLeaders S) K rho cap i 0 rho.horizon →
          (reads rho).TxLive (delays rho K.params.catchUp) g 0
            (delays rho (K.params.latency cap i)) :=
    fun {_ _ _ _} hK hc {E} hn rho hv hd hf cap g hcap hg => sleepyLive_of hK hc hcap fun X hs =>
      ((h _ E rho hv.toStructuralValid).resolve_right (not_or.2 ⟨hv.unforged, hd⟩)).sleepyLive
        cap g hcap hg X ((regimes_sleepy hn).2 ⟨hs, fun _ => hf⟩)
  refine ⟨fun V _ _ hr => sleepyOccurs_view (room_pos hr) (weighted_sleepyOccurs_of S M
    (Obligations.sleepyNumbers_every S) (Obligations.sleepyAdvert_admissible S)
    (Obligations.sleepyAdvert_fits S) (Obligations.sleepyAdvert_tolerant S) V hr
    (by have := (Obligations.sleepyAdvert_room S).1 hr; omega)
    (live (K := goldilocksSleepyAdvert S) (Obligations.sleepyNumbers_every S) rfl)),
    fun A V _ _ hr => ?_⟩
  exact occurs_view (room_pos hr) (weighted_occurs_of S A.healthy M V hr
    (live (K := healthyAdvert A.healthy) (Obligations.sleepyNumbers S A.healthy) rfl))

open EpbsGoldilocks EpbsRun in
/-- **The certified situations of ePBS occur, and good slots do**, while its validator set changes
by `M`, if the node counts with `M`. -/
theorem epbs_occurs_of (ep : EpbsParams) (M : Mechanism) (hS : ep.quorum = M.quorum)
    (V : Type) [Fintype V] [DecidableEq V] (hr : (epbsAdvert ep).params.Room (Fintype.card V)) :
    let R := Dynamic.regimes (epbsAdvert ep) (views M (epbsHost ep))
    Occurs (epbsLeaders ep) (epbsAdvert ep) R V ∧ GoodSlotsOccur ep R V := by
  have h5 := Correct.room_population (ep := ep) hr
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have faithful : ∀ {E : Env V} {rho : Run (epbsFamily ep) E}, rho.ExecutionValid →
      ¬ rho.HashCollision → Faithful (⟨E, rho⟩ : (epbsSystem ep V).Run) := fun hv hd =>
    ⟨hv.toStructuralValid, hv.unforged, hd⟩
  exact ⟨occurs_view (room_pos hr) (epbs_weighted_occurs_if ep M V hr
      fun hn rho hv hd hf steady hs led => steadyLive (r := ⟨_, rho⟩) (faithful hv hd)
        (epbs_faultyFail hS rho hn hv hd hf _) h5 steady hs led),
    epbs_goodSlotsOccur_if ep M V hr fun hn rho hv hd hf hs awake _ _ hB hz =>
      sleepyFollowed (r := ⟨_, rho⟩) (faithful hv hd) (epbs_faultyFail hS rho hn hv hd hf _) hs hB
        (awake _) hz⟩

end Consensus.Layers.Slots.Changing

/-- info: 'Consensus.Layers.Slots.Changing.goldilocks_occurs_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.Changing.goldilocks_occurs_of

/-- info: 'Consensus.Layers.Slots.Changing.epbs_occurs_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.Changing.epbs_occurs_of
end

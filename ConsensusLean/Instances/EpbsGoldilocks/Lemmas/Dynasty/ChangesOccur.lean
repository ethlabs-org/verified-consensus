module
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Split
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Dynasty.Headline
public import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.MassExit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Dynasty.Link
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Realizable
import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Examples

public section

/-! # ePBS with dynasties: changes happen

`epbs_changesOccur`: `ChangesOccur` for ePBS with dynasties, from the two healthy rows in
`HealthyRows`. The final theorem has to supply these rows as proved, not assume them; their proof
does not use the examples, so nothing is circular.

The runs are the two of Goldilocks (`changesOccur_of`): a deposit, and a mass exit after which all
who exited turn faulty. They need nothing of their own here, because a validator set changes only
by the transactions of beacon blocks, and the proposer writes its mempool into those. -/

namespace Consensus.EpbsGoldilocks
open Model Goldilocks.TableRule Goldilocks.DynastyRule

/-- One committee for the HEAD votes of all slots, and for each validator a selection in which it
proposes every slot. -/
private theorem lead_selection (ep : EpbsParams) {V : Type} [Fintype V] (E : Env V) :
    ∃ C : Finset (Fin (Fintype.card V)), ∀ q, ∃ sel,
      (protoOf (epbsFamily ep) E).SelAdmits sel ∧
      (∀ s, sel ((epbsLeaders ep).role (pubOf E) s) = {q}) ∧
      ∀ t, ((protoOf (epbsFamily ep) E).participationRole t).elim Finset.univ sel = C := by
  classical
  obtain ⟨C, hC⟩ := SelSpec.admits_exists (.sized ep.headSeats : SelSpec (Fintype.card V))
  refine ⟨C, fun q => ?_⟩
  obtain ⟨sel, h, hp, hs⟩ := Correct.witness_selection (ep := ep) E C hC q
  exact ⟨sel, h, hp, fun t => Finset.map_injective (Fintype.equivFin V).symm.toEmbedding
    (hs (Fintype.equivFin V).symm t)⟩

/-- **Changes happen on ePBS with dynasties**: a deposit and an exit take effect, the sleepy and
outage regimes occur with changed tables, and a healthy run goes on although a third of all
validators have turned faulty after they exited. -/
theorem epbs_changesOccur (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V]
    (hn : 1 ≤ Fintype.card V)
    (hr : (epbsAdvert (withDynasties ep)).params.Room (Fintype.card V))
    (rows : ∀ (E : Env V) (rho : Model.Run (epbsFamily (withDynasties ep)) E),
      rho.ExecutionValid → ¬ rho.HashCollision → ∀ i,
        HealthyRows (epbsLeaders (withDynasties ep)) (epbsAdvert (withDynasties ep))
          (epbsHost (withDynasties ep) (pubOf E) hn) rho i 0) :
    Split.ChangesOccur (epbsLeaders (withDynasties ep)) (epbsAdvert (withDynasties ep)) dynasty
      (Goldilocks.DynastyRule.deadline (epbsAdvert (withDynasties ep)))
      (epbsHost (withDynasties ep)) V hn := by
  have ho : (epbsAdvert (withDynasties ep)).params.OptimalFaultTolerance := ⟨rfl, rfl, rfl⟩
  have hb : 1 ≤ (epbsAdvert (withDynasties ep)).params.budget := by
    have := ep.two_le_k
    change 1 ≤ 4 * ep.k - 5
    omega
  refine changesOccur_of hn (by change 1 ≤ 19; decide) hb ho (Correct.room_population hr)
    fun E haw hΔ => ⟨fun rho hv hc => ?_, rows E, fun m hm => ?_,
      fun rho hv hcau hrel v i c h ha => epbs_submitted rho hn hcau hrel h ha⟩
  · exact (epbs_link rho hn hv hc).nodeFacts hv ho.β_eq.le (dynasty.quorum_rule _ _).symm
      (fun _ _ h => epbs_head rho hn hv hc h) fun _ _ h => epbs_starts rho hn hv h
  · obtain ⟨C, hC⟩ := lead_selection (withDynasties ep) E
    exact Shape.exists_awakeRun_of ho haw hΔ C hC hm

end Consensus.EpbsGoldilocks
end

module
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Split
public import ConsensusLean.Instances.EpbsGoldilocks.TableHost
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.MassExit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.TableRule.Link
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Realizable
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Examples

public section

/-! # ePBS: changes happen

`epbs_changesOccur`: `ChangesOccur` for ePBS with any policy that hands over and settles, from the
two healthy rows in `HealthyRows`. The final theorem has to supply these rows as proved, not assume
them; their proof does not use the examples, so nothing is circular.

The runs are the two of Goldilocks (`changesOccur_of`): a deposit, and a mass exit after which all
who exited turn faulty. Until the requests are applied everybody is honest and awake and nothing is
late, so every slot is good and payloads carry the requests (`epbs_healthyRows`). -/

namespace Consensus.EpbsGoldilocks
open Model Goldilocks.TableRule

/-- One committee for the HEAD votes of all slots, and for each validator a selection in which it
proposes every slot. -/
private theorem lead_selection (ep : EpbsParams) {V : Type} [Fintype V] (E : Env V) :
    ∃ C : Finset (Fin (Fintype.card V)), ∀ q, ∃ sel,
      (protoOf (epbsFamily ep) E).SelAdmits sel ∧
      (∀ s, sel ((epbsLeaders ep).role (pubOf E) s) = {q}) ∧
      ∀ t, ((protoOf (epbsFamily ep) E).participationRole t).elim Finset.univ sel = C := by
  classical
  obtain ⟨C, hC⟩ := SelSpec.admits_exists (.sized ep.headSeats : SelSpec (Fintype.card V))
  obtain ⟨T, hT⟩ := SelSpec.admits_exists (.sized ep.ptcSeats : SelSpec (Fintype.card V))
  refine ⟨C, fun q => ?_⟩
  obtain ⟨sel, h, hp, -, -, hs⟩ := Correct.witness_selection (ep := ep) E C T hC hT q
  exact ⟨sel, h, hp, fun t => Finset.map_injective (Fintype.equivFin V).symm.toEmbedding
    (hs (Fintype.equivFin V).symm t)⟩

/-- What the examples use of ePBS (`ExampleFacts`). -/
theorem epbs_exampleFacts {M : Mechanism} (hM : M.HandsOver) {ep : EpbsParams}
    (hS : ep.quorum = M.quorum) {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    {ℓ : ℕ+ → Nat} (haw : ∀ v t, E.awake v t = true) (hΔ : 1 < E.ΔAC) (hn : 1 ≤ (pubOf E).n)
    (rows : ∀ rho : Model.Run (epbsFamily ep) E, rho.ExecutionValid → ¬ rho.HashCollision → ∀ i,
      HealthyRows (epbsLeaders ep) (epbsAdvert ep) M (epbsHost ep (pubOf E) hn) ℓ rho i 0) :
    ExampleFacts (epbsLeaders ep) (epbsAdvert ep) M (epbsHost ep (pubOf E) hn) ℓ := by
  have ho : (epbsAdvert ep).params.OptimalFaultTolerance := ⟨rfl, rfl, rfl⟩
  refine ⟨fun rho hv hc => ?_, rows, fun m hm => ?_,
    fun rho hv hcau hrel v i c h ha => epbs_submitted rho hn hv hcau hrel h ha⟩
  · exact (epbs_link rho hn hv hc).nodeFacts hM hv ho.β_eq.le (epbsHost_counts hS)
      (fun _ _ h => epbs_head rho hn hv hc h) fun _ _ h => epbs_starts rho hn hv h
  · obtain ⟨C, hC⟩ := lead_selection ep E
    exact Shape.exists_awakeRun_of ho haw hΔ C hC hm

/-- **Changes happen on ePBS**: a deposit and an exit take effect, the sleepy and
outage regimes occur with changed tables, and a healthy run goes on although a third of all
validators have turned faulty after they exited. -/
theorem epbs_changesOccur {M : Mechanism} {r : Nat} (hM : M.HandsOver) (one : 1 ≤ r)
    (settles : M.Settles r) (ep : EpbsParams) (hS : ep.quorum = M.quorum)
    (V : Type) [Fintype V] [DecidableEq V] (hn : 1 ≤ Fintype.card V)
    (hr : (epbsAdvert ep).params.Room (Fintype.card V)) {ℓ : ℕ+ → Nat}
    (rows : ∀ (E : Env V) (rho : Model.Run (epbsFamily ep) E),
      rho.ExecutionValid → ¬ rho.HashCollision → ∀ i,
        HealthyRows (epbsLeaders ep) (epbsAdvert ep) M
          (epbsHost ep (pubOf E) hn) ℓ rho i 0) :
    Split.ChangesOccur (epbsLeaders ep) (epbsAdvert ep) M
      (settleBy r (epbsAdvert ep))
      (epbsHost ep) V hn := by
  have ho : (epbsAdvert ep).params.OptimalFaultTolerance := ⟨rfl, rfl, rfl⟩
  have hb : 1 ≤ (epbsAdvert ep).params.budget := by
    have := ep.two_le_k
    change 1 ≤ 4 * ep.k - 5
    omega
  exact changesOccur_of one hM settles hn (by change 1 ≤ 19; decide) hb ho
    (Correct.room_population hr) fun E haw hΔ => epbs_exampleFacts hM hS haw hΔ hn (rows E)

end Consensus.EpbsGoldilocks
end

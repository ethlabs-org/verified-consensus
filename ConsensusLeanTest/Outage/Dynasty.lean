module
public import ConsensusLeanTest.Outage.OccursText
public import ConsensusLean.Instances.EpbsGoldilocks.DynastyCorrect
public import ConsensusLean.Instances.Goldilocks.DynastyRule.Dynamic
import all ConsensusLeanTest.Outage.Goldilocks
import all ConsensusLeanTest.Outage.Epbs
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Dynasty.Link
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Dynasty.Main
import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.GoldilocksLink
import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Quiet
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ContractDefs
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.View
import ConsensusLean.Instances.Goldilocks.Proofs.DynastyRule.Main
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Realizable

@[expose] public section

/-! # The stronger outage examples while the validator set changes (a proposal)

`goldilocks_dynasty_outageExamples` and `epbs_dynasty_outageExamples`: the proposed wording of the
outage fields of `Occurs` (`OutageExamples`) also holds for the regimes of the two statements with
dynasties. The runs are the quiet ones of `exists_lateOutage`: no transaction asks for a change, so
every validator set in use is the one of genesis, and one faulty validator is no quorum of it. -/

namespace Consensus.Outages
open Model Blocks Shape Goldilocks.TableRule

variable {O : OutputSchema} {F : ProtocolFamily O} {L : Leaders F} {K : Advert} {M : Mechanism}
  {N : ∀ pub : Public, 1 ≤ pub.n → Host F pub} {V : Type} [Fintype V] [DecidableEq V]

/-- The proposed wording for the regimes of a changing set, from the facts about the protocol and
from its sleepy guarantees. -/
private theorem outageExamples_of (ha : K.params.Admissible)
    (hroom : K.params.Room (Fintype.card V)) (h4 : 4 ≤ Fintype.card V)
    (correct : Dynamic.SleepyCorrect L K (views M N))
    (calm : ∀ (hn : 1 ≤ Fintype.card V) {E : Env V} (rho : Model.Run F E), rho.ExecutionValid →
      Quiet rho → NoFaultyQuorum M (N (pubOf E) hn) rho)
    (send : LeadersSend L K V) (source : ReadsLeaders L V)
    (lead : ∀ E : Env V, CanLead L (pubOf E)) {gs ga : O.Id}
    (hgs : O.output .stable = some gs) (hga : O.output .available = some ga) :
    OutageExamples L K (Dynamic.regimes L K (views M N)) V := by
  have hn : 1 ≤ Fintype.card V := by omega
  have live : LiveOn L K V [] :=
    fun rho hv hc q cap g hcap hg i hs => ((correct V _ rho hv.toStructuralValid).resolve_right
      (not_or.2 ⟨hv.unforged, hc⟩)).sleepyLive cap g hcap hg i
        ((regimes_sleepy hn).2 ⟨hs, fun hn => calm hn rho hv (q rfl)⟩)
  have out {Δ : Time} {E : Env V} {rho : Model.Run F E} {T b₀ b₁ : Time} {u : V}
      (h : LateOutage L K Δ rho T b₀ b₁ u) (q : Quiet rho) :
      (Dynamic.regimes L K (views M N)).outage rho T b₀ b₁ :=
    (regimes_outage hn).2 ⟨h.outage, fun hn => calm hn rho
      ⟨h.clean.2.1, h.clean.2.2.1⟩ q⟩
  refine ⟨fun Δ k hΔ => ?_, fun Δ k hΔ => ?_⟩
  · obtain ⟨E, rho, T, b₀, b₁, u, hs, hT, h, q, -⟩ :=
      exists_lateOutage ha hroom h4 live send source lead hgs hga List.not_mem_nil hΔ k
    exact ⟨E, rho, T, b₀, b₁, u, h.clean, hs, out h (q rfl), hT, h.active, h.late, h.stake⟩
  · obtain ⟨E, rho, T, b₀, b₁, u, κ, hT, h, hκ, huf, q, hw⟩ :=
      exists_lateOutage_growth ha hroom h4 live send source lead hgs hga List.not_mem_nil hΔ k
    exact ⟨E, rho, T, b₀, b₁, u, κ, h.clean, out h (q rfl), hT, h.active, h.late, h.stake, hκ, huf,
      hw⟩

end Consensus.Outages

namespace Consensus.Goldilocks
open Model TableRule DynastyRule Shape AsChainShape Outages

/-- **Goldilocks with dynasties meets the proposed wording**, under the assumptions of
`GoldilocksDynamicCorrect`. -/
theorem goldilocks_dynasty_outageExamples (S : Setup) (A : ContractAssumptions (withDynasties S))
    (V : Type) [Fintype V] [DecidableEq V]
    (hr : (goldilocksAdvert A).params.Room (Fintype.card V)) :
    let L := goldilocksLeaders (withDynasties S)
    let K := goldilocksAdvert A
    OutageExamples L K
      (Dynamic.regimes L K (views dynasty (goldilocksHost (withDynasties S)))) V := by
  intro L K
  have h5 := (Obligations.meetsObligations_optimalFaultTolerance (withDynasties S) A).room_iff _
    |>.1 hr
  obtain ⟨h1, h2, h3⟩ := facts A V (by omega)
  refine outageExamples_of (Obligations.meetsObligations_admissible _ A) hr (by omega)
    (goldilocksDynamicCorrect.2 S A).2.2.2.1 (fun hn {E} rho hv q => ?_) h1 h2 h3 rfl rfl
  exact of_compiled (withDynasties S) (p := fun F N => ∀ rho : Model.Run F E, rho.ExecutionValid →
    Quiet rho → NoFaultyQuorum dynasty (N (pubOf E) hn) rho) (fun rho hv q =>
      quiet_noFaultyQuorum (onlyZero_of_submitted q fun _ _ _ hi ha =>
        compiled_submitted rho hn hv q.causal q.relay hi ha) q (by omega)) rho hv q

end Consensus.Goldilocks

namespace Consensus.EpbsGoldilocks
open Model Goldilocks.TableRule Goldilocks.DynastyRule Shape Outages

/-- **ePBS with dynasties meets the proposed wording**, under the assumptions of
`EpbsDynamicCorrect`. -/
theorem epbs_dynasty_outageExamples (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V]
    (hr : (epbsAdvert (withDynasties ep)).params.Room (Fintype.card V)) :
    let L := epbsLeaders (withDynasties ep)
    let K := epbsAdvert (withDynasties ep)
    OutageExamples L K (Dynamic.regimes L K (views dynasty (epbsHost (withDynasties ep)))) V := by
  intro L K
  have h5 := Correct.room_population (ep := withDynasties ep) hr
  exact outageExamples_of admissible hr (by omega) (epbsDynamicCorrect.2 ep).2.2.2.1
    (fun hn {E} rho _ q => quiet_noFaultyQuorum (onlyZero_of_submitted q fun _ _ _ hi ha =>
      epbs_submitted rho hn q.causal q.relay hi ha) q (by omega))
    leadersSend readsLeaders canLead rfl rfl

end Consensus.EpbsGoldilocks
end

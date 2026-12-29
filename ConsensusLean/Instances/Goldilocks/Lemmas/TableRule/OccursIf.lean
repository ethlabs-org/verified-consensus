module
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.GoldilocksLink
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.SleepyNumbers
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.LeaderFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Quiet
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ContractDefs
public import ConsensusLean.Proofs.RegimesRealizable.Main
import ConsensusLean.Lemmas.Model.OneRun
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The weighted regimes occur, if transactions get in while many sleep

`weighted_sleepyOccurs_of` and `weighted_occurs_of` are `weighted_sleepyOccurs` and
`weighted_occurs` (`Lemmas/TableRule/Occurs`) from the sleepy liveness. It is a hypothesis, so any
proof of it will do. -/

namespace Consensus.Goldilocks.TableRule
open Model AsChainShape Shape

/-- On a quiet run the only transaction in any block is `0`. -/
theorem quiet_onlyZero {S : Setup} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (hn : 1 ≤ (pubOf E).n) {rho : Model.Run (compiled (goldilocks S)) E} (hq : Quiet rho)
    (hv : rho.ExecutionValid) : OnlyZero (compiledHost S (pubOf E) hn) rho :=
  onlyZero_of_submitted hq fun _ _ _ hi ha x hx =>
    have ⟨w, t, _, h⟩ := compiled_submitted rho hn hv hq.causal hq.relay hi ha x hx
    ⟨w, t, h⟩

open Outages in
/-- **The weighted sleepy and outage regimes occur** wherever there is room, for every mechanism
and every advert with the sleepy numbers, if transactions get in on
sleepy runs. -/
theorem weighted_sleepyOccurs_of (S : Setup) (M : Mechanism) {K : Advert}
    (hK : Obligations.SleepyNumbers S K.contract) (ha : K.params.Admissible)
    (hf : ProgressFits K.contract (goldilocks S)) (ht : ProgressTolerant schema K.contract)
    (V : Type) [Fintype V] [DecidableEq V] (hr : K.params.Room (Fintype.card V))
    (h4 : 4 ≤ Fintype.card V)
    (live : ∀ {E : Env V} (hn : 1 ≤ (pubOf E).n) (rho : Model.Run (goldilocksFamily S) E),
      rho.ExecutionValid → ¬ rho.HashCollision →
      NoFaultyQuorum M (goldilocksHost S (pubOf E) hn) rho → ∀ cap g, cap ≠ .final →
      schema.output cap = some g → ∀ i, Sleepy K rho →
        LedOn (goldilocksLeaders S) K rho cap i 0 rho.horizon →
        (reads rho).TxLive (delays rho K.params.catchUp) g 0
          (delays rho (K.params.latency cap i))) :
    let L := goldilocksLeaders S
    SleepyOccurs L K (weighted K M (goldilocksHost S)) V := by
  intro L
  revert live
  refine of_compiled_led S (p := fun F L N => (∀ {E : Env V} (hn : 1 ≤ (pubOf E).n)
      (rho : Model.Run F E), rho.ExecutionValid → ¬ rho.HashCollision →
      NoFaultyQuorum M (N (pubOf E) hn) rho → ∀ cap g, cap ≠ .final →
      schema.output cap = some g → ∀ i, Sleepy K rho → LedOn L K rho cap i 0 rho.horizon →
        (reads rho).TxLive (delays rho K.params.catchUp) g 0
          (delays rho (K.params.latency cap i))) → SleepyOccurs L K (weighted K M N) V)
    fun live => ?_
  have h2 : 2 ≤ Fintype.card V := by omega
  exact sleepyOccurs_of_quiet (goldilocks S) ha hf ht V
    (shapeLeaders_progress S V) hr
    (fun rho q hv _ h => ⟨h, fun hn => quiet_noFaultyQuorum (quiet_onlyZero hn q hv) q h2⟩)
    (outagesOccur_of ha hr h4 (compiled_leadersSend hK) compiled_readsLeaders
      (fun E => canLead_of_committee (by omega) (exists_lead_selection (goldilocks S)
        (fun pub s => congrFun (congrFun (shapeLeaders_role S) pub) s) E (fun _ => rfl) (by omega)))
      rfl rfl
      (fun rho hv hc q _ hs led cap g hcap hg i => live (by change 1 ≤ Fintype.card V; omega) rho
        hv hc (quiet_noFaultyQuorum (quiet_onlyZero _ (q rfl) hv) (q rfl) h2) cap g hcap hg i hs
        (led cap i))
      fun rho T b₀ b₁ hv _ q h =>
        ⟨h, fun hn => quiet_noFaultyQuorum (quiet_onlyZero hn q hv) q h2⟩)

/-- **The weighted regimes occur** wherever there is room, for every mechanism, if transactions get
in on sleepy runs. -/
theorem weighted_occurs_of (S : Setup) (A : HealthyAssumptions S) (M : Mechanism)
    (V : Type) [Fintype V] [DecidableEq V]
    (hr : (healthyAdvert A).params.Room (Fintype.card V))
    (live : ∀ {E : Env V} (hn : 1 ≤ (pubOf E).n) (rho : Model.Run (goldilocksFamily S) E),
      rho.ExecutionValid → ¬ rho.HashCollision →
      NoFaultyQuorum M (goldilocksHost S (pubOf E) hn) rho → ∀ cap g, cap ≠ .final →
      schema.output cap = some g → ∀ i, Sleepy (healthyAdvert A) rho →
        LedOn (goldilocksLeaders S) (healthyAdvert A) rho cap i 0 rho.horizon →
        (reads rho).TxLive (delays rho (healthyAdvert A).params.catchUp) g 0
          (delays rho ((healthyAdvert A).params.latency cap i))) :
    let L := goldilocksLeaders S
    let K := healthyAdvert A
    Occurs L K (weighted K M (goldilocksHost S)) V := by
  intro L K
  have ha : K.params.Admissible := Obligations.meetsObligations_admissible S A
  have hf := Obligations.meetsObligations_progressFits S A
  have h1 : 1 < K.params.β * Fintype.card V := by
    have := ha.β_range.1
    have := hr.2.1
    linarith
  have h5 := (Obligations.meetsObligations_optimalFaultTolerance S A).room_iff _ |>.1 hr
  have sleepy := weighted_sleepyOccurs_of S M (Obligations.sleepyNumbers S A) ha hf
    (Obligations.meetsObligations_progressTolerant S A) V hr (by omega) live
  revert sleepy
  exact of_compiled_led S (p := fun F L N => SleepyOccurs L K (weighted K M N) V →
    Occurs L K (weighted K M N) V) (occurs_of_quiet (goldilocks S) ha hf
    V (shapeLeaders_progress S V) hr fun rho g q hv _ h => ⟨(TableRule.healthy_iff.1 h).2, fun hn =>
      quiet_faultsBelow (quiet_onlyZero hn q hv) q h1 (by omega)⟩)

end Consensus.Goldilocks.TableRule
end

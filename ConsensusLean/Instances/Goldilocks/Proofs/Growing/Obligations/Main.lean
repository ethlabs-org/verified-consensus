module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.SleepyNumbers
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.TraceDefs
public import ConsensusLean.Instances.Goldilocks.Statements.Correct
public import ConsensusLean.Lemmas.Model.LeaderFacts
public import ConsensusLean.Proofs.RegimesRealizable.Main
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.LeaderFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ContractDefs
import ConsensusLean.Lemmas.Model.OneRun

public section

/-! # The regimes of Goldilocks occur, if transactions get in while many sleep

`regimes_occur_of`: `GoldilocksRegimesOccur` from the sleepy liveness on quiet runs (`LiveOn`), for
a fixed validator set. It is a hypothesis, so any proof of it will do. Nothing else about the
correctness of the protocol is used, for the healthy regime neither. -/

namespace Consensus.Goldilocks.Growing
open AsChainShape (Setup goldilocks)

open Model AsChainShape Shape Outages in
/-- What the outage runs use of Goldilocks (`Lemmas/Model/LeaderFacts`). -/
theorem outage_facts {S : Setup} {K : Advert} (hK : Obligations.SleepyNumbers S K.contract)
    (V : Type) [Fintype V] [DecidableEq V] (hV : 3 ≤ Fintype.card V) :
    LeadersSend (goldilocksLeaders S) K V ∧ ReadsLeaders (goldilocksLeaders S) V ∧
      ∀ E : Env V, CanLead (goldilocksLeaders S) (fun _ _ => False) (pubOf E) :=
  (iff_compiled S fun _ L => LeadersSend L K V ∧ ReadsLeaders L V ∧
      ∀ E : Env V, CanLead L (fun _ _ => False) (pubOf E)).2
    ⟨compiled_leadersSend hK, compiled_readsLeaders, fun E => canLead_of_committee hV
      (exists_lead_selection (goldilocks S)
        (fun pub s => congrFun (congrFun (shapeLeaders_role S) pub) s) E (fun _ => rfl) (by omega))⟩

open Model AsChainShape Shape Outages in
/-- **The sleepy and outage regimes of Goldilocks occur**, at every advert with the sleepy
numbers at which transactions get in on quiet sleepy runs. -/
theorem sleepy_regimes_occur_of (S : Setup) {K : Advert}
    (hK : Obligations.SleepyNumbers S K.contract) (ha : K.params.Admissible)
    (hf : Shape.ProgressFits K.contract (goldilocks S))
    (ht : Shape.ProgressTolerant schema K.contract) (V : Type) [Fintype V] [DecidableEq V]
    (hr : K.params.Room (Fintype.card V)) (h4 : 4 ≤ Fintype.card V)
    (live : LiveOn (goldilocksLeaders S) K (fun _ _ => False) V []) :
    SleepyOccurs (goldilocksLeaders S) K (regimes K) V :=
  have ⟨h1, h2, h3⟩ := outage_facts hK V (by omega)
  (iff_compiled S fun _ L => OutagesOccur L K (regimes K) V →
      SleepyOccurs L K (regimes K) V).2
    (sleepyOccurs_of_quiet (goldilocks S) ha hf ht V
      (shapeLeaders_progress S V) hr fun _ _ _ _ h => h)
    (outagesOccur_of ha hr h4 h1 h2 h3 rfl rfl live fun _ _ _ _ _ _ _ h => h)

open Model AsChainShape Shape Outages in
/-- **All regimes occur under the healthy assumptions**, at the numbers of `healthyAdvert A`, if
transactions get in on quiet sleepy runs. -/
theorem healthy_regimes_occur_of (S : Setup) (A : HealthyAssumptions S) (V : Type) [Fintype V]
    [DecidableEq V] (hr : (healthyAdvert A).params.Room (Fintype.card V))
    (live : LiveOn (goldilocksLeaders S) (healthyAdvert A) (fun _ _ => False) V []) :
    Occurs (goldilocksLeaders S) (healthyAdvert A) (regimes (healthyAdvert A)) V :=
  have h5 := (Obligations.meetsObligations_optimalFaultTolerance S A).room_iff _ |>.1 hr
  have ha := Obligations.meetsObligations_admissible S A
  have hf := Obligations.meetsObligations_progressFits S A
  (iff_compiled S fun _ L => SleepyOccurs L (healthyAdvert A) (regimes (healthyAdvert A)) V →
      Occurs L (healthyAdvert A) (regimes (healthyAdvert A)) V).2
    (occurs_of_quiet (goldilocks S) ha hf V (shapeLeaders_progress S V) hr fun _ _ _ _ _ h => h)
    (sleepy_regimes_occur_of S (Obligations.sleepyNumbers S A) ha hf
      (Obligations.meetsObligations_progressTolerant S A) V hr (by omega) live)

/-- **The regimes of Goldilocks occur**, if transactions get in on quiet sleepy runs, for users who
were awake for the certified catch-up. -/
theorem regimes_occur_of (live : ∀ (S : Setup) [S.Stock] {K : Advert},
      Obligations.SleepyNumbers S K.contract →
      K.params.catchUp = (goldilocksSleepyAdvert S).params.catchUp →
      ∀ (V : Type) [Fintype V] [DecidableEq V],
        Outages.LiveOn (goldilocksLeaders S) K (fun _ _ => False) V []) :
    GoldilocksRegimesOccur := fun S V _ _ hq =>
  have : S.Stock := ⟨hq⟩
  ⟨fun hr => sleepy_regimes_occur_of S (Obligations.sleepyNumbers_every S)
    (Obligations.sleepyAdvert_admissible S) (Obligations.sleepyAdvert_fits S)
    (Obligations.sleepyAdvert_tolerant S) V hr
    (by have := (Obligations.sleepyAdvert_room S).1 hr; omega)
    (live S (K := goldilocksSleepyAdvert S) (Obligations.sleepyNumbers_every S) rfl V),
    fun A hr => healthy_regimes_occur_of S A.healthy V hr
      (live S (K := healthyAdvert A.healthy) (Obligations.sleepyNumbers S A.healthy) rfl V)⟩

end Consensus.Goldilocks.Growing
end

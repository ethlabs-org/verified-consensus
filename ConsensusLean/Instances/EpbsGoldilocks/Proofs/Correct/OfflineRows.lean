module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.RegimeProofs
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Inputs
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastSubset
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Regime
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SleepyProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.AnchoredFrames
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Layer1
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ProposalCoverageSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastMemSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastWitnessSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineOldTreeSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineViableSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineScoreSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineReplayCompareSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Realizable
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutagePostWindow
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.SleepyLive
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.SleepyRead
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.SleepySafe
import ConsensusLean.Lemmas.Model.OneRun

public section

/-! # The sleepy and outage rows of ePBS, for any quorum rule

The fields `sleepySafe`, `sleepyLive` and `persists` of `RegimeProofs`, on every valid run without a
hash collision. The one fact about the quorum rule is `FaultyFail`: the faulty validators alone
never pass a certificate that an honest node accepts. -/

namespace Consensus.EpbsGoldilocks.Correct
open Model Blocks Goldilocks FGProjection.RunCuts

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  {rho : Model.Run (epbsFamily ep) E}

/-- **The Sleepy deadline-cast inputs**, from `deadlineEventsCompatible_sleepy` and the family
suppliers. -/
private theorem sleepyDeadlineCast :
    ∀ (r : (epbsSystem ep V).Run), RunSleepy r →
      ACServiceBefore r r.2.horizon → AnchoredFrames r →
      ∀ {i : Nat} {B : Beacon (Fintype.card V)}, Proposed ep r i B →
      ReadyRead ep r (r.2.key B.proposer) (evtTime r i) →
      r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC) →
      DeadlineCastInputsSubset r i B :=
  have hP := deadlineEventsCompatible_sleepy (ep := ep) (V := V)
  have mem := deadlineCastMem_sleepy_of_compatible hP
  deadlineCast_of_sleepy mem (deadlineCastWitness_sleepy mem) (deadlineOldTree_sleepy mem)
    (deadlineViable_sleepy mem (deadlineEventsCompatible_cast hP))
    (deadlineScoreAgree_sleepy mem (deadlineOldTree_sleepy mem))
    (deadlineReplayCompare_sleepy hP)

/-- **The Sleepy read inputs hold of every run.** -/
theorem sleepyReadInputs : SleepyReadInputs ep V :=
  sleepyReadInputs_of_sleepy nextSlotCarry_of_sleepy sleepyDeadlineCast

/-- **The Sleepy row inputs hold of every run.** -/
theorem sleepyRowInputs : SleepyRowInputs ep V :=
  SleepyRowInputs.of_layer1 (sleepyLayer1_of_rest ⟨fun _ h => anchoredFrames_of_sleepy h,
    fun _ clean y i hi => outputProvenance clean y i hi,
    fun _ clean y i p Φ B hy h => sourceProvenance clean y i p Φ B hy h,
    proposalCoverage_of_sleepy sleepyReadInputs⟩) regimeService_of_valid

private theorem confirmed_of_nonfinal {cap : Capability} {out : Output} (hcap : cap ≠ .final)
    (h : epbsSchema.output cap = some out) :
    (cap = .available ∨ cap = .stable) ∧ out = .confirmed := by
  cases cap
  · exact ⟨.inl rfl, (Option.some.inj h).symm⟩
  · exact ⟨.inr rfl, (Option.some.inj h).symm⟩
  · exact (hcap rfl).elim

private theorem runSleepy_of_facts (hn : 1 ≤ (pubOf E).n) (hv : rho.ExecutionValid)
    (hc : ¬ rho.HashCollision) (hs : Sleepy (epbsLeaders ep) (epbsAdvert ep) rho)
    (hf : FaultyFail (runTrace rho hn) (honestAt rho) rho.horizon) :
    RunSleepy (⟨E, rho⟩ : (epbsSystem ep V).Run) := by
  have h := (sleepy_iff (O := epbsSchema) (K := epbsAdvert ep) epbsLeaders_observes rho).2 hs
  rw [← epbsLeaders_progress] at h
  exact ⟨⟨hv, hc⟩, faultyShort_iff.2 fun _ => hf, h⟩

/-- **Sleepy safety** (`RegimeProofs.sleepySafe`): ready readers agree and never roll back. -/
theorem sleepySafe_of_faultyFail (hn : 1 ≤ (pubOf E).n) (hv : rho.ExecutionValid)
    (hc : ¬ rho.HashCollision) (hs : Sleepy (epbsLeaders ep) (epbsAdvert ep) rho)
    (hf : FaultyFail (runTrace rho hn) (honestAt rho) rho.horizon)
    {cap : Capability} {out : Output} (hcap : cap ≠ .final)
    (hout : epbsSchema.output cap = some out) :
    (reads rho).ReadySafe (delays rho (epbsAdvert ep).params.catchUp) out 0 := by
  obtain ⟨-, rfl⟩ := confirmed_of_nonfinal hcap hout
  exact readySafe_of_runSleepy sleepyRowInputs (runSleepy_of_facts hn hv hc hs hf)

/-- **Sleepy liveness** (`RegimeProofs.sleepyLive`): transactions reach the available and stable
outputs. -/
theorem sleepyLive_of_faultyFail (hn : 1 ≤ (pubOf E).n) (hv : rho.ExecutionValid)
    (hc : ¬ rho.HashCollision) (hs : Sleepy (epbsLeaders ep) (epbsAdvert ep) rho)
    (hf : FaultyFail (runTrace rho hn) (honestAt rho) rho.horizon)
    {cap : Capability} {out : Output} (hcap : cap ≠ .final)
    (hout : epbsSchema.output cap = some out) {X : ℕ+}
    (hled : LedOn (epbsLeaders ep) (epbsAdvert ep) rho cap X 0 rho.horizon) :
    (reads rho).TxLive (delays rho (epbsAdvert ep).params.catchUp) out 0
      (delays rho ((epbsAdvert ep).params.latency cap X)) := by
  obtain ⟨hcap', rfl⟩ := confirmed_of_nonfinal hcap hout
  refine txLive_of_runSleepy sleepyRowInputs sleepyReadInputs
    (runSleepy_of_facts hn hv hc hs hf) hcap' ?_
  rcases hcap' with rfl | rfl <;> exact hled

/-- **Outage persistence** (`RegimeProofs.persists`): a stable read from before the outage is a
prefix of every ready read after recovery. -/
theorem persists_of_faultyFail (hn : 1 ≤ (pubOf E).n) (hv : rho.ExecutionValid)
    (hc : ¬ rho.HashCollision) {T b₀ b₁ : Time}
    (ho : Outage (epbsLeaders ep) (epbsAdvert ep) rho T b₀ b₁)
    (hf : FaultyFail (runTrace rho hn) (honestAt rho) rho.horizon) {out : Output}
    (hout : epbsSchema.output .stable = some out) :
    (reads rho).ProtectedReadyFrom (delays rho (epbsAdvert ep).params.catchUp) out
      ((epbsSchema.output .available).getD out) T
      (b₁ + delays rho (epbsAdvert ep).params.recovery) := by
  obtain rfl : Output.confirmed = out := Option.some.inj hout
  have h := (outage_iff (O := epbsSchema) (K := epbsAdvert ep) epbsLeaders_observes rho T b₀ b₁).2
    ho
  rw [← epbsLeaders_progress] at h
  exact protected_of_outageReadPoint regimeService_of_valid
    (outageReadPoint_of_joint outage_post_window_carry_and_lines)
    (r := (⟨E, rho⟩ : (epbsSystem ep V).Run)) ⟨hv, hc⟩ (faultyShort_iff.2 fun _ => hf) (b₀ := b₀) h

end Consensus.EpbsGoldilocks.Correct

end

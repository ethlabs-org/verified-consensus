module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.RegimeProofs
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HealedRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CrossedParent
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.HealDrained
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.HealedReadCovers
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.HeadsWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.RegularRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FinalOpening
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.HeldHeight
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.HeadsTarget
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Round
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowHeldCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.FinalParent
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OpeningHeads
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Regime
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Realizable
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.HealedSafe
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.HealthyLive
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Main
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.LocalReadPoint.Main
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The healthy rows of ePBS, for any quorum rule

The fields `healthyLive`, `healedSafe`, `anchorWindow` and `healedFrom` of `RegimeProofs`, on every
valid run without a hash collision, when the FG timeout is at least three FG gaps. The facts about
the quorum rule are `QuorumFacts`; no proof counts the faulty validators. -/

namespace Consensus.EpbsGoldilocks.Correct
open Model Blocks Goldilocks FGProjection.RunCuts

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  {rho : Model.Run (epbsFamily ep) E}

/-- **The heads of a drained slot name its proposal.** -/
private theorem heads (r : (epbsSystem ep V).Run) (g : Time) (rh : Nat) (a z : Time) :
    ∀ u i (C : Beacon (Fintype.card V)), RunHealthy r g → DrainedFrom r g rh a u z →
      HonestProposal r i C → u ≤ C.slot → slotStart r C.slot + 6 * r.1.ΔAC ≤ z →
      HeadsTargetProposal r C := by
  intro u i C hh hD hC hu hz
  have : Nonempty V := ⟨r.2.key C.proposer⟩
  exact heads_target_proposal_of_drained hh.clean.1 hh.clean.2 hD hC hu
    (by linarith only [hz, r.1.ΔAC_pos])

/-- **A reset and an honest opening before the heal point**, on every healthy run. -/
theorem resetHealBudgetSupply : AnyRule.ResetHealBudgetSupply ep V :=
  resetHealBudgetSupply_of_rise
    (acHealing_report_follow_of_window_warm_nodeFloor
      (fun r hn clean => fgLocalRun r hn clean.1 clean.2)
      (fun _ _ _ _ _ _ _ _ => windowFastCarry_of_window_warm)
      (fun _ _ _ hh _ _ _ _ _ _ _ _ hW _ _ =>
        warmFloorInputs_of_demoted hh hW (warmDemotedInputs_of_valid hh.clean.1)))
    (healthyService_of_regime regimeService_of_valid)

/-- **The healed read point** of every healthy run. -/
theorem healthyReadPoint : AnyRule.HealthyReadPoint ep V where
  healed := healthyReadPoint_healed healedReadCovers_of_drained
  proposal := healthyReadPoint_proposal_of_drained
  finalized r g X htimeout run hp := by
    have unan (rh : Nat) (a : Time) : FinalOpeningHeads r g rh a r.2.horizon :=
      finalOpeningHeads_of_drained (r := r) g a r.2.horizon
    have line (rh : Nat) (a : Time) := finalOpeningLine_of_heads (unan rh a)
    refine anchorWindow_of_steps resetHealBudgetSupply htimeout run hp (fun rh a => ?_)
      (fun rh a => finalParentTransfer_of_line r (finalGapTwoInputs_of_heads (heads r g rh a _))
        (finalParentLine_of_heads (heads r g rh a _)))
      (finalProposalRows r)
      (fun rh a => finalCloseRows_of_report_cover r (finalAnchorReportCover_of_drained g a _)
        finalCrossedParent_of_run (unan rh a) (line rh a))
    exact finalAnchorSeed_of_suppliers (finalAnchorReportCover_of_drained g a _)
      finalCrossedParent_of_run (unan rh a).supply (finalOpeningOrigin r g a _).supply
      (fun u dr => heal_after_reset_of_drained r g rh a u _ run.clean dr) (line rh a).supply

private theorem runHealthy_of_facts {hn : 1 ≤ (pubOf E).n} (hv : rho.ExecutionValid)
    (hc : ¬ rho.HashCollision) {g : Time} (h : HealthyFacts hn rho g) :
    RunHealthy (⟨E, rho⟩ : (epbsSystem ep V).Run) g := ⟨⟨hv, hc⟩, h⟩

private theorem prog_of_ledOn {cap : Capability} {X : ℕ+} {a b : Time}
    (h : LedOn (epbsLeaders ep) (epbsAdvert ep) rho cap X a b) :
    (epbsSystem ep V).prog (epbsProgress ep V) (epbsContract ep) cap X a b ⟨E, rho⟩ := by
  rw [epbsLeaders_progress]
  exact h

/-- **Healthy liveness** (`RegimeProofs.healthyLive`): transactions reach every output from the heal
point on. -/
theorem healthyLive_of_facts (ht : 3 * ep.fgSlots ≤ ep.timeout) {hn : 1 ≤ (pubOf E).n}
    (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision) {g : Time} (h : HealthyFacts hn rho g)
    {cap : Capability} {out : Output} (hout : epbsSchema.output cap = some out) {X : ℕ+}
    (hled : LedOn (epbsLeaders ep) (epbsAdvert ep) rho cap X (readyFrom (epbsAdvert ep) rho g)
      rho.horizon) :
    (reads rho).TxLive (delays rho (epbsAdvert ep).params.catchUp) out
      (healFrom (epbsAdvert ep) rho cap X g) (delays rho ((epbsAdvert ep).params.latency cap X)) :=
  txLive_of_runHealthy ht resetHealBudgetSupply healthyReadPoint localReadPoint
    (runHealthy_of_facts hv hc h) hout (prog_of_ledOn hled)

/-- **Healed safety** (`RegimeProofs.healedSafe`): ready readers are safe from the heal point on. -/
theorem healedSafe_of_facts (ht : 3 * ep.fgSlots ≤ ep.timeout) {hn : 1 ≤ (pubOf E).n}
    (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision) {g : Time} (h : HealthyFacts hn rho g)
    {cap : Capability} {out : Output} (hcap : cap ≠ .final)
    (hout : epbsSchema.output cap = some out) {X : ℕ+}
    (hled : LedOn (epbsLeaders ep) (epbsAdvert ep) rho cap X (readyFrom (epbsAdvert ep) rho g)
      (healFrom (epbsAdvert ep) rho cap X g)) :
    (reads rho).ReadySafe (delays rho (epbsAdvert ep).params.catchUp) out
      (healFrom (epbsAdvert ep) rho cap X g) := by
  have hcap' : cap = .available ∨ cap = .stable := by cases cap <;> simp_all
  obtain rfl : out = .confirmed := by
    rcases hcap' with rfl | rfl <;> exact (Option.some.inj hout).symm
  exact readySafe_of_runHealthy ht resetHealBudgetSupply
    (fun r g rh a u z hc hd => heal_after_reset_of_drained r g rh a u z hc hd)
    healthyReadPoint localReadPoint (runHealthy_of_facts hv hc h) hcap' (prog_of_ledOn hled)

/-- **The final windows** (`RegimeProofs.anchorWindow`): four anchors after the heal point finalize
the first one. -/
theorem anchorWindow_of_facts (ht : 3 * ep.fgSlots ≤ ep.timeout) {hn : 1 ≤ (pubOf E).n}
    (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision) {g : Time} (h : HealthyFacts hn rho g)
    {X : ℕ+} (hled : LedOn (epbsLeaders ep) (epbsAdvert ep) rho .final X
      (readyFrom (epbsAdvert ep) rho g) rho.horizon) :
    AnchorWindow (ep := ep) ⟨E, rho⟩ g X :=
  healthyReadPoint.finalized _ g X ht (runHealthy_of_facts hv hc h) (prog_of_ledOn hled)

/-- **Healed ancestry** (`RegimeProofs.healedFrom`): from the heal point on, honest proposals extend
one another. -/
theorem healedFrom_of_facts (ht : 3 * ep.fgSlots ≤ ep.timeout) {hn : 1 ≤ (pubOf E).n}
    (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision) {g : Time} (h : HealthyFacts hn rho g)
    {X : ℕ+} (hled : LedOn (epbsLeaders ep) (epbsAdvert ep) rho .available X
      (readyFrom (epbsAdvert ep) rho g) (healFrom (epbsAdvert ep) rho .available X g))
    (hh : healFrom (epbsAdvert ep) rho .available X g ≤ rho.horizon) {s : Nat}
    (hs : healFrom (epbsAdvert ep) rho .available X g ≤
      slotStart (ep := ep) (V := V) ⟨E, rho⟩ s) :
    HealedFrom (ep := ep) ⟨E, rho⟩ s rho.horizon := by
  intro i j B C hB hC hsB hBC hz
  let r : (epbsSystem ep V).Run := ⟨E, rho⟩
  have run : RunHealthy r g := runHealthy_of_facts hv hc h
  have hΔ := r.1.ΔAC_pos
  have mono {u v : Nat} (h : u ≤ v) : slotStart r u ≤ slotStart r v :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (Int.mul_nonneg (by decide) hΔ.le)
  have hbd := run.healthy.resetBound run.clean
    ((resetCut_le_heal ht X .available).trans (hs.trans (mono hsB)))
    (fun hf => hB.2 (r.2.faultyAt_mono (le_add_of_nonneg_right hΔ.le) hf))
  obtain ⟨a, -, -, -, hdr, hround, -⟩ :=
    resetHealBudgetSupply r g .available X (.inl rfl) ht run _ hbd (prog_of_ledOn hled) hh
  have hsz : slotStart r s ≤ r.2.horizon := by
    have := mono (hsB.trans hBC.le)
    change slotStart r C.slot + 6 * r.1.ΔAC ≤ r.2.horizon at hz
    linarith only [this, hz, hΔ]
  have hdrain : drainTime ep r a ≤ s := by
    by_contra! hlt
    have h1 := mono hlt.le
    change slotStart r (drainTime ep r a) + 6 * r.1.ΔAC + 1 ≤
      healFrom (epbsAdvert ep) rho .available X g at hround
    have hs' : healFrom (epbsAdvert ep) rho .available X g ≤ slotStart r s := hs
    linarith only [h1, hround, hs', hΔ]
  exact heal_after_reset_of_drained r g _ a s r.2.horizon run.clean (hdr s _ hdrain hsz le_rfl)
    i j B C hB hC hsB hBC hz

end Consensus.EpbsGoldilocks.Correct

end

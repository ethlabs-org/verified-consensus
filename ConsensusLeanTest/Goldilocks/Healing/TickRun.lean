module
public import ConsensusLeanTest.Goldilocks.Runs.OneValidator.Run
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Cut.Reset
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Rows
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Window
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Service
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.HeldSafety
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Finality
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.StoreCache
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Compare
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Frame
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.ResultAnc
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Relay
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.High
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Projection.Run
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Arith
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Records
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AgreeSetting
@[expose] public section

/-! # Healing premises on the one-validator tick run

At `g = 0`, `Δ_F = 1`, `κ = 2Δ` and `G_p = 4`, `healing_premises` supplies `GoldilocksRun`,
`HSShared`, `Catch(2Δ)` and `Prop⁺(4)`.

With `n = 1` and `f = 0` this shows the premises consistent, not met with faults. -/

namespace Consensus.Goldilocks.Witness.One

open AC Node ChainFrame

/-- Every tick in the constructed run has its signing tag set. -/
theorem tickRun_allTicksSign :
    (tickRun N1 dg1).AllTicksSign (fun _ => v0) dg1 Set.univ := by
  intro y _ j t htick
  obtain ⟨x, fgDue, hg⟩ := htick
  obtain ⟨hj, ht⟩ := tickRun_groupAt_inv hg
  rw [eq_v0 rfl y, ht]
  have hj' : j = 8 * (j / 8) := by omega
  refine ⟨0, ?_⟩
  convert tickRun_groupAt (A := N1) (dg := dg1) rfl (j / 8) using 1

/-! ## The parameters -/

/-- `Θ = 4(k + 1)Δ = 12` (the optimistic confirmation is on by default). -/
theorem theta_sp1 : AC.Θ sp1 = 12 := by decide

/-- `C_HS = (8k + 49 + 4δ_t)Δ + Δ_F + 3G_p = 102` at `Δ_F = 1`, `G_p = 4`. -/
theorem C_HS_sp1 : Healing.C_HS sp1 1 4 = 102 := by decide

/-- `A_HS = 2C_HS + Δ = 205` at `Δ_F = 1`, `G_p = 4`. -/
theorem A_HS_sp1 : Healing.A_HS sp1 1 4 = 205 := by decide

/-! ## The premise bundles -/

/-- (a) **The premises of HR.3** at `g = 0`, `Δ_F = 1`, `κ = 2Δ`, `G_p = 4`: a Goldilocks
run with the HS shared premises (`Healthy(0)`, `NoColl`, genesis root, no restart, the timeout
bound), `Catch(2Δ)` and `Prop⁺(4)`. -/
theorem healing_premises :
    GoldilocksRun (sp := sp1) (fun _ => v0) dg1 Set.univ (tickRun N1 dg1) ∧
      Healing.HSShared (tickRun N1 dg1) Set.univ (AC.CommitteeDict.full sp1.n) dg1 0 1 ∧
      Healing.CatchRun (tickRun N1 dg1) Set.univ 0 (2 * sp1.Δ) ∧
      Healing.PropPlus (tickRun N1 dg1) Set.univ (fun _ => v0) 0 4 :=
  ⟨tickRun_goldilocksRun, tickRun_hsShared 0, tickRun_catch 0 _ (by decide),
    tickRun_propPlus 0 4 le_rfl⟩

end Consensus.Goldilocks.Witness.One

end

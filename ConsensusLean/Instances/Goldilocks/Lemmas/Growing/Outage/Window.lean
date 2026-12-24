module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.OutageArmingSteps
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Population
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Layer1Proofs
import ConsensusLean.Lemmas.Tactic.Linarith
public import ConsensusLean.ProtocolBlocks.Lemmas.Outage.Window

public section

/-! # Outage windows and local input adapters on the node trace -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams)
open Generic

-- The outage window and its slot labels are the shared ones.
export ProtocolBlocks (outageWinStart outageWinStart_eq outageWinEnd outageWinEnd_eq
  outageWinEnd_le_horizon outageRestoredLabel outageRestoredLabel_eq outageRestoredLabel_spec
  outage_window_numbers)

variable {sp : ACParams} {T b₀ b₁ hor : Time}

/-- Every slot start of the cover band `[j₀, j₀ + k]` within the horizon lies in the look-back
`[max 0 (z − (12k + 7)Δ), z]` of the window end `z`. -/
theorem outage_slot_in_lookBack (hT : 0 ≤ T) (hlag : T + (4 * sp.k + 6) * sp.Δ ≤ b₀)
    (hb : b₀ ≤ b₁) (hbud : b₁ ≤ b₀ + (4 * (sp.k : Time) - 5) * sp.Δ) (hhor : 0 ≤ hor)
    {m : Nat} (h₁ : coverLabel sp b₀ ≤ m) (h₂ : m ≤ coverLabel sp b₀ + sp.k)
    (hq : sp.ts m ≤ hor) :
    max 0 (outageWinEnd sp b₁ hor - (12 * sp.k + 7) * sp.Δ) ≤ sp.ts m ∧
      sp.ts m ≤ outageWinEnd sp b₁ hor := by
  have hΔ := sp.toParams.hΔ
  obtain ⟨hg₁, hg₂, -, -, -, hj₁, -⟩ := (outage_window_numbers hT hlag hb hbud hhor).1
  have hm₁ : sp.ts (coverLabel sp b₀) ≤ sp.ts m :=
    (AC.ts_le_iff sp).2 (by exact_mod_cast h₁)
  have hm₂ : sp.ts m ≤ sp.ts (coverLabel sp b₀) + 4 * sp.k * sp.Δ := by
    have := (AC.ts_le_iff sp).2
      (show (m : Int) ≤ ((coverLabel sp b₀ + sp.k : Nat) : Int) by exact_mod_cast h₂)
    simp only [AC.ACParams.ts] at this ⊢
    push_cast at this
    linarith
  have hts1 : sp.ts (coverLabel sp b₀ + 1 : Nat) = sp.ts (coverLabel sp b₀) + 4 * sp.Δ := by
    simp only [AC.ACParams.ts]; push_cast; ring
  rw [hts1] at hg₂
  rw [outageWinEnd_eq]
  refine ⟨max_le (ts_natCast_nonneg m) ?_, le_min (by linarith) hq⟩
  have hk : (0 : Time) ≤ sp.k := by positivity
  linarith [min_le_left (b₁ + (4 * sp.k + 6) * sp.Δ) hor, mul_nonneg hk hΔ.le]

variable {fgHold : Time} {C : ACCorrectLocal (goldilocksNode sp) (fun v => v.val) fgHold}
  {cm : Time → Finset (Fin sp.n)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}

/-- The local outage durations in node units, with the budget written without Nat subtraction. -/
theorem outage_durations_of_local {sign : Fin sp.n → Time → Bool} {G : Nat}
    {Rg : Nat} (hC : GoldilocksLocalData sp C sign G Rg) :
    C.catchUp = 18 * sp.Δ ∧ C.outageEta = (12 * sp.k + 7) * sp.Δ ∧
      C.outageLag = (4 * sp.k + 6) * sp.Δ ∧
      C.outageBudget = (4 * (sp.k : Time) - 5) * sp.Δ ∧ C.recovery = 9 * sp.Δ := by
  have hk2 : (2 : Int) ≤ sp.k := by exact_mod_cast sp.two_le_k
  have hbcast : ((4 * sp.k - 5 : Nat) : Int) = 4 * (sp.k : Int) - 5 := by omega
  refine ⟨hC.catchUp, ?_, ?_, ?_, hC.recovery⟩
  · simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      hC.outageEta
  · simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      hC.outageLag
  · simpa only [hbcast] using hC.outageBudget

/-- The L9 local run supplies its canonical committee start and membership facts. -/
theorem outage_inputs_of_local {sign : Fin sp.n → Time → Bool} {G : Nat}
    {Rg : Nat} (hC : GoldilocksLocalData sp C sign G Rg)
    (hrun : C.run.Run cm proposer dg H tr) (hnc : NoCollRun dg tr)
    {p : EnvPoint (Fin sp.n)} (hb : RunPointBinding tr H p)
    {ΔF b₀ : Time} (hs : ACServiceBefore C tr H ΔF b₀) :
    (∃ ini, Growing.GoldilocksRun proposer dg H tr ini) ∧
      CommitteeFacts tr H (dictOfTime sp cm) ∧
      (∀ x k, tr.IsCall x k → tr.time k ≤ p.horizon) ∧
      SleepyServiceBefore tr H sp.Δ b₀ := by
  rw [hC.healing.1.1] at hrun
  obtain ⟨hrun, -, -, hfacts, -, -⟩ := hrun
  refine ⟨⟨_, hrun⟩, hfacts hnc, ?_, ?_⟩
  · intro x k hk
    obtain ⟨ℓ, _, hl⟩ := hk
    exact (hb.2.2.2 _).1 ⟨k, Or.inl (by rw [hl]; simp), le_rfl⟩
  · exact SleepyLayer1.sleepyServiceBefore_of_acService hrun
      hC.served hs

end Consensus.Goldilocks.Compose.Growing

end

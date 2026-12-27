module
public import ConsensusLean.Instances.Goldilocks.Proofs.Growing.Obligations.Main
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.SignGap
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ContractDefs
import ConsensusLean.ProtocolBlocks.Lemmas.Arithmetic.ProposerGap

@[expose] public section

/-! # Goldilocks with a timeout shorter than the final window

At votes that need 10 slots and a timeout of 16, no assumption set of `GoldilocksCorrect` exists
(`no_assumptions_sixteen`), and the healthy guarantees still hold with honest leaders at
`0, 6, 10, 16, 20, 26, 30` (`healthyCorrect_sixteen`), on runs that exist
(`regimes_occur_sixteen`). The final one holds with leaders anywhere in windows of 40 slots, as long
as they come in time (`finalLive_sixteen`), and such runs exist (`ledInTime_occurs`). One slot less
is too short for the seven leaders, and 19 for the four leaders at `0, 10, 20, 30`. -/

namespace ConsensusLeanTest.Goldilocks.Refinement.ShorterTimeout
open Consensus Consensus.Goldilocks Consensus.Goldilocks.AsChainShape Blocks
open Consensus.ProtocolBlocks (TimelyLeaders)

/-- `k = 2`, `δt = 16`. -/
noncomputable def setupSixteen : Setup where
  genesisRoot := 0
  δt := 16
  k := 2
  two_le_k := le_rfl
  c := 2
  two_le_c := le_rfl
  vote := stock

/-- Votes need 10 slots. -/
noncomputable def timing : VoteTiming setupSixteen where
  fgSlots := 10
  two_le_fgSlots := by decide
  signGap := 0
  sign_liveness pub y t ht := by
    obtain ⟨t', h1, h2, h3, -⟩ :=
      signGapAt_true (setupSixteen.params pub y.pos).toParams 0 y t ht
    exact ⟨t', h1, h2, h3, rfl⟩
  releaseGap := 0
  release_liveness _ _ t _ := ⟨t, le_rfl, by simp, rfl⟩

/-- The seven leaders. -/
noncomputable def seven : HealthyAssumptions setupSixteen :=
  timing.repeating [0, 6] (g := 6) (by simp) (by decide) (fun e he => by
      change e ≤ 10 at he
      change ∃ a, (a ∈ [0, 6] ∨ a = 10) ∧ a ≤ 10 ∧ e ≤ a ∧ a < e + 6
      by_cases h : e ≤ 6
      · exact ⟨if e = 0 then 0 else 6, by split <;> simp, by split <;> omega, by split <;> omega,
          by split <;> omega⟩
      · exact ⟨10, .inr rfl, le_rfl, he, by omega⟩)
    (by decide) (by decide) (by intro _ h; cases h)

theorem seven_leaders : seven.leaders.offsets = [0, 6, 10, 16, 20, 26, 30] := rfl

/-- `GoldilocksCorrect` says nothing about these votes at this timeout. -/
theorem no_assumptions_sixteen : ¬ ∃ A : ContractAssumptions setupSixteen, A.fgSlots = 10 := by
  rintro ⟨A, hA⟩
  have h := A.timeout
  change 3 * finalSlotsOf A.fgSlots A.releaseGap A.signGap ≤ 16 at h
  unfold finalSlotsOf at h
  omega

/-- The healthy guarantees hold with the seven leaders. -/
theorem healthyCorrect_sixteen :
    HealthyCorrect (goldilocksLeaders setupSixteen) (healthyAdvert seven) :=
  Growing.goldilocks_healthyCorrect setupSixteen (fun _ => rfl) seven

/-- The final latency at the gap `X` is `4(X + 30) + 1` delays. -/
theorem latency_sixteen (X : (healthyAdvert seven).Idx) :
    (healthyAdvert seven).params.latency .final X = 4 * ((X.1 : Nat) + 30) + 1 := rfl

/-- Runs in every regime exist among five validators, so the guarantees are not empty. -/
theorem regimes_occur_sixteen :
    Occurs (goldilocksLeaders setupSixteen) (healthyAdvert seven)
      (regimes (healthyAdvert seven)) (Fin 5) :=
  Growing.healthy_regimes_occur setupSixteen (fun _ => rfl) seven (Fin 5)
    (((Obligations.meetsObligations_optimalFaultTolerance setupSixteen seven).room_iff _).mpr
      (by decide))

/-- Windows of 40 slots, with leaders anywhere. -/
noncomputable def windows : HealthyAssumptions setupSixteen :=
  timing.everySlot 40 (by decide) (by decide) (by decide) (by intro _ h; cases h)

/-- The final ledger is live, `4(X + 40) + 1` delays after a submission and one more for it to
arrive, on every healthy run in which every `X` slots have a start from which the honest leaders of
40 slots come in time. -/
theorem finalLive_sixteen {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (rho : Model.Run (goldilocksFamily setupSixteen) E) (hs : rho.StructuralValid)
    (g : schema.Id) (hg : schema.output .final = some g) (X : (healthyAdvert windows).Idx)
    (gst : Time) (healthy : Healthy (healthyAdvert windows) rho gst)
    (led : Growing.RunLedInTime windows (goldilocksLeaders setupSixteen) rho X gst) :
    (reads rho).TxLive (delays rho 19) g (healFrom (healthyAdvert windows) rho .final X gst)
      (delays rho (4 * ((X.1 : Nat) + 40) + 1)) ∨ rho.Forgery ∨ rho.HashCollision :=
  Growing.goldilocks_finalLive_of_ledInTime setupSixteen (fun _ => rfl) windows rho hs g hg X gst
    healthy led

/-- Such runs exist among five validators, for every `X`, so the guarantee is not empty. -/
theorem ledInTime_occurs (X : (healthyAdvert windows).Idx) (gst : Time) (h0 : 0 ≤ gst) :
    ∃ (E : Env (Fin 5)) (rho : Model.Run (goldilocksFamily setupSixteen) E),
      rho.StructuralValid ∧ ¬ rho.Forgery ∧ ¬ rho.HashCollision ∧
      Healthy (healthyAdvert windows) rho gst ∧
      Growing.RunLedInTime windows (goldilocksLeaders setupSixteen) rho X gst ∧
      rho.point.TxLiveActive (delays rho 19) (healFrom (healthyAdvert windows) rho .final X gst)
        (delays rho (4 * ((X.1 : Nat) + 40) + 1)) := by
  obtain ⟨E, rho, ⟨-, hs, hf, hc⟩, -, ⟨-, hh, led⟩, active, -⟩ :=
    (Growing.healthy_regimes_occur setupSixteen (fun _ => rfl) windows (Fin 5)
      (((Obligations.meetsObligations_optimalFaultTolerance setupSixteen windows).room_iff _).mpr
        (by decide))).healthy .final X 2 gst (by decide) h0
  exact ⟨E, rho, hs, hf, hc, hh, PatternRecurrence.ledInTime led (by
    change ProtocolBlocks.TimelyLeaders
      {j | j ∈ windows.leaders.offsets ∧ j + 1 ≠ windows.leaders.span} _ _
    rw [windows.span_eq]
    exact windows.timely), active⟩

/-- The seven leaders do not come in time for a timeout of 15: a height entered one slot after the
first leader gets its votes at slot 16. -/
theorem seven_too_late : ¬ TimelyLeaders {j | j ∈ [0, 6, 10, 16, 20, 26, 30]} 10 15 := by
  rintro ⟨-, m₁, -, m₂, -, h1, h2, h⟩
  obtain ⟨a, ha, b, hb, h3, h4, h5⟩ := h 1 le_rfl (by omega)
  simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at ha hb
  omega

/-- The four leaders do not come in time for a timeout of 19. -/
theorem four_too_late : ¬ TimelyLeaders {j | j ∈ [0, 10, 20, 30]} 10 19 := by
  rintro ⟨-, m₁, -, m₂, -, h1, h2, h⟩
  obtain ⟨a, ha, b, hb, h3, h4, h5⟩ := h 1 le_rfl (by omega)
  simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at ha hb
  omega

end ConsensusLeanTest.Goldilocks.Refinement.ShorterTimeout
end

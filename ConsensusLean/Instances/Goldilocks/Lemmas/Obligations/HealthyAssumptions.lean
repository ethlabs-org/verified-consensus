module
public import ConsensusLean.Instances.Goldilocks.Milestones.Contract
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.FinalWindow
import ConsensusLean.Lemmas.Blocks.Facts

public section

/-! # What the healthy proofs assume

`HealthyAssumptions S` is `ContractAssumptions S` with any final pattern whose leaders come in time
(`TimelyLeaders`) in place of the four leaders `0, c, 2c, 3c` and the timeout `3c ≤ δt`. The healthy
proofs take these assumptions, so they also hold for a shorter timeout: a pattern of slots at most
`g` apart that repeats after `c` slots needs `c + g ≤ δt` only.

`healthyAdvert` has the numbers of `goldilocksAdvert`, with the span of the pattern in place of `3c`
in the final latency. `ContractAssumptions.healthy` gives the healthy assumptions of an assumption
set, and the two adverts are then the same by definition (`healthyAdvert_healthy`). -/

namespace Consensus.Goldilocks
open AsChainShape Blocks
open Consensus.Model (Public)
open ProtocolBlocks (TimelyLeaders timelyLeaders_four timelyLeaders_repeat)

/-- The span of a pattern is one of its offsets. -/
private theorem pattern_span_mem (P : Pattern) : P.span ∈ P.offsets := by
  have h := P.nonempty
  unfold Pattern.span
  revert h
  generalize P.offsets = l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro _
    rcases List.eq_nil_or_concat l with rfl | ⟨_, _, h⟩
    · simp
    · have := ih (by simp [h])
      simp only [List.foldr_cons]
      rcases max_choice a (l.foldr max 0) with e | e <;> rw [e]
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ this

/-- **How long a vote takes**: the FG delay, the signing gap and the release gap of
`ContractAssumptions`, without a timeout. -/
structure VoteTiming (S : Setup) where
  fgSlots : Nat
  two_le_fgSlots : 2 ≤ fgSlots
  signGap : Nat
  sign_liveness : ∀ (pub : Public) (y : Fin pub.n) (t : Time), 0 ≤ t →
    ∃ t', t ≤ t' ∧ t' < t + ((signGap : Time) + 1) * pub.ΔAC ∧
      pub.ΔAC ∣ t' ∧ S.sign pub y t' = true
  releaseGap : Nat
  release_liveness : ∀ (pub : Public) (y : Fin pub.n) (t : Time), 0 ≤ t →
    ∃ t', t ≤ t' ∧ t' ≤ t + (releaseGap : Time) * pub.ΔAC ∧ S.release pub y t' = true

/-- FG attestations arrive within `4·fgSlots − 6` message delays. -/
abbrev VoteTiming.fgDelay {S : Setup} (T : VoteTiming S) : ℕ+ :=
  ⟨4 * T.fgSlots - 6, by have := T.two_le_fgSlots; omega⟩

/-- The slots that a vote needs at most, `fgSlots + ⌈(R + G)/4⌉`. -/
abbrev VoteTiming.finalSlots {S : Setup} (T : VoteTiming S) : Nat :=
  finalSlotsOf T.fgSlots T.releaseGap T.signGap

/-- **The healthy assumptions**: how long a vote takes, and a final pattern of honest leaders that
comes in time for votes that need at most `c = finalSlots` slots and the timeout `δt`. Of two
leaders in the last two slots, only the last one counts (`span - 1` is left out): the run may end
before both are on one chain. The timeout is at least six slots, which the heal number needs. -/
structure HealthyAssumptions (S : Setup) extends VoteTiming S where
  /-- The slots of the honest leaders that the final guarantee asks for. -/
  leaders : Pattern
  span : Nat
  span_eq : leaders.span = span
  timely : TimelyLeaders {j | j ∈ leaders.offsets ∧ j + 1 ≠ span}
    (finalSlotsOf fgSlots releaseGap signGap) S.δt
  six_le_δt : 6 ≤ S.δt
  /-- With deep sources on, the depth admits the outer gap `span + 2`. -/
  deep_final : ∀ D, S.deepDepth = some D →
    40 * S.k + 28 * S.δt + 67 + 5 * signGap + 44 * (span + 2) ≤ 4 * D

namespace HealthyAssumptions
variable {S : Setup} (A : HealthyAssumptions S)

theorem two_le_finalSlots : 2 ≤ A.finalSlots :=
  A.two_le_fgSlots.trans (Nat.le_add_right _ _)

/-- The timeout is longer than the slots that a vote needs: `c < δ_t`. -/
theorem finalSlots_lt_δt : A.finalSlots < S.δt := by
  obtain ⟨-, m₁, -, m₂, -, h1, h2, hs⟩ := A.timely
  have h2 : 2 ≤ finalSlotsOf A.fgSlots A.releaseGap A.signGap := A.two_le_finalSlots
  obtain ⟨a, -, b, -, ha, hab, hb⟩ := hs 1 le_rfl (by omega)
  change finalSlotsOf A.fgSlots A.releaseGap A.signGap < S.δt
  omega

end HealthyAssumptions

/-- The heal margin `16 L_drain + 8k + 28δ_t + 28X + 56 + 5G`. -/
abbrev healthyMargin (S : Setup) (A : HealthyAssumptions S) (X : ℕ+) : Nat :=
  16 * healthyDrainLen S X + 8 * S.k + 28 * S.δt + 28 * X + 56 + 5 * A.signGap

/-- The outer gaps that a deep-source depth admits, as `DeepAdmits`. -/
abbrev HealthyAdmits (S : Setup) (A : HealthyAssumptions S) (X : ℕ+) : Prop :=
  ∀ D, S.deepDepth = some D → 11 + healthyMargin S A X ≤ 4 * D

theorem HealthyAdmits.mono {S : Setup} {A : HealthyAssumptions S} {X Y : ℕ+}
    (h : HealthyAdmits S A X) (hYX : (Y : Nat) ≤ X) : HealthyAdmits S A Y := by
  intro D hD
  have := h D hD
  simp only [healthyMargin, healthyDrainLen] at this ⊢
  omega

theorem HealthyAssumptions.admits_final {S : Setup} (A : HealthyAssumptions S) :
    HealthyAdmits S A ⟨A.span + 2, by omega⟩ := by
  intro D h
  have := A.deep_final D h
  simp only [healthyMargin, healthyDrainLen, PNat.mk_coe]
  omega

theorem HealthyAssumptions.admits_one {S : Setup} (A : HealthyAssumptions S) :
    HealthyAdmits S A 1 :=
  A.admits_final.mono (by change 1 ≤ A.span + 2; omega)

/-- Catch-up `19` delays. -/
abbrev healthyCatchUp (S : Setup) (_A : HealthyAssumptions S) : ℕ+ := ⟨19, by decide⟩

/-- The heal number `catchUp + healthyMargin S A X`. -/
abbrev healthyHeal (S : Setup) (A : HealthyAssumptions S) : Capability → ℕ+ → Nat :=
  fun _ X => (healthyCatchUp S A : Nat) + healthyMargin S A X

/-- The latency: `4X + 6`, and `4(X + span) + 1` for the final output. -/
abbrev healthyLatency (S : Setup) (A : HealthyAssumptions S) : Capability → ℕ+ → Nat
  | .available, X => 4 * (X : Nat) + 6
  | .stable, X => 4 * (X : Nat) + 6
  | .final, X => 4 * ((X : Nat) + A.span) + 1

/-- The guarantee coefficients of the healthy assumptions. -/
abbrev healthyCoefficients (S : Setup) (A : HealthyAssumptions S) : ContractCoefficients where
  catchUp := healthyCatchUp S A
  heal := healthyHeal S A
  latency := healthyLatency S A

/-- What Goldilocks advertises under the healthy assumptions: `goldilocksAdvert` with the final
pattern `A.leaders`. -/
abbrev healthyAdvert {S : Setup} (A : HealthyAssumptions S) : Advert where
  Idx := {X : ℕ+ // HealthyAdmits S A X}
  idx_nonempty := ⟨⟨1, A.admits_one⟩⟩
  params := { Params.standard (catchUp := healthyCatchUp S A) (lag := 4 * S.k + 6)
      (budget := 4 * S.k - 5) (heal := fun cap X => healthyHeal S A cap X.1)
      (latency := fun cap X => healthyLatency S A cap X.1) with
    η := 12 * S.k + 7
    recovery := 9
    slowDelay := A.fgDelay
    ahead := 5
    committeeAhead := 5 }
  progress := fun cap X =>
    { pattern := if cap = .final then A.leaders else Pattern.single
      gap := X.1
      hold := 1 }

/-- The system-level contract of the healthy assumptions, as `goldilocksContract`. -/
abbrev healthyContract {S : Setup} (A : HealthyAssumptions S) (C : ContractCoefficients) :
    Contract ProgressReq where
  Idx := {X : ℕ+ // HealthyAdmits S A X}
  idx_nonempty := ⟨⟨1, A.admits_one⟩⟩
  params := { Params.standard (catchUp := C.catchUp) (lag := 4 * S.k + 6)
      (budget := 4 * S.k - 5) (heal := fun cap X => C.heal cap X.1)
      (latency := fun cap X => C.latency cap X.1) with
    η := 12 * S.k + 7
    recovery := 9
    slowDelay := A.fgDelay
    ahead := 5
    committeeAhead := 5 }
  progress := fun cap X =>
    .recur
      { pattern := if cap = .final then A.leaders else Pattern.single
        gap := X.1
        hold := 1 }

/-- **The four leaders at `0, c, 2c, 3c`** come in time for `2c ≤ δt`. -/
abbrev VoteTiming.four {S : Setup} (T : VoteTiming S) (h2 : 2 * T.finalSlots ≤ S.δt)
    (h6 : 6 ≤ S.δt) (deep : ∀ D, S.deepDepth = some D →
      40 * S.k + 28 * S.δt + 67 + 5 * T.signGap + 44 * (3 * T.finalSlots + 2) ≤ 4 * D) :
    HealthyAssumptions S where
  toVoteTiming := T
  leaders := ⟨[0, T.finalSlots, 2 * T.finalSlots, 3 * T.finalSlots], by simp⟩
  span := 3 * T.finalSlots
  span_eq := by
    simp only [Pattern.span, List.foldr_cons, List.foldr_nil]
    omega
  timely := by
    have hc : 2 ≤ T.finalSlots := T.two_le_fgSlots.trans (Nat.le_add_right _ _)
    refine (timelyLeaders_four (by omega) h2).mono fun j hj => ⟨hj, ?_⟩
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hj
    omega
  six_le_δt := h6
  deep_final := deep

/-- **A repeating pattern** comes in time for `c + g ≤ δt`: `R` holds slots below `c - 1`, `0` among
them, from every slot up to `c` the next one of `R`, or `c` itself, is less than `g` slots away,
and `R` repeats at `c` and at `2c`, with a last leader at `3c`. -/
abbrev VoteTiming.repeating {S : Setup} (T : VoteTiming S) (R : List Nat) {g : Nat} (h0 : 0 ∈ R)
    (hR : ∀ a ∈ R, a + 1 < T.finalSlots)
    (hg : ∀ e, e ≤ T.finalSlots → ∃ a, (a ∈ R ∨ a = T.finalSlots) ∧ a ≤ T.finalSlots ∧
      e ≤ a ∧ a < e + g) (hδ : T.finalSlots + g ≤ S.δt)
    (h6 : 6 ≤ S.δt) (deep : ∀ D, S.deepDepth = some D →
      40 * S.k + 28 * S.δt + 67 + 5 * T.signGap + 44 * (3 * T.finalSlots + 2) ≤ 4 * D) :
    HealthyAssumptions S where
  toVoteTiming := T
  leaders := ⟨R ++ R.map (· + T.finalSlots) ++ R.map (· + 2 * T.finalSlots) ++
    [3 * T.finalSlots], by simp⟩
  span := 3 * T.finalSlots
  span_eq := by
    refine le_antisymm ?_ (Pattern.le_span (by simp))
    have hj := pattern_span_mem ⟨R ++ R.map (· + T.finalSlots) ++ R.map (· + 2 * T.finalSlots) ++
      [3 * T.finalSlots], by simp⟩
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hj
    rcases hj with ((h | ⟨a, h, e⟩) | ⟨a, h, e⟩) | e
    · have := hR _ h; omega
    · have := hR a h; omega
    · have := hR a h; omega
    · exact e.le
  timely := by
    refine (timelyLeaders_repeat (R := {j | j ∈ R}) h0 hg hδ).mono fun j hj => ?_
    simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_map, List.mem_singleton] at hj ⊢
    rcases hj with h | ⟨a, h, rfl⟩ | ⟨a, h, rfl⟩ | rfl
    · exact ⟨.inl (.inl (.inl h)), by have := hR j h; omega⟩
    · exact ⟨.inl (.inl (.inr ⟨a, h, rfl⟩)), by have := hR a h; omega⟩
    · exact ⟨.inl (.inr ⟨a, h, rfl⟩), by have := hR a h; omega⟩
    · exact ⟨.inr rfl, by omega⟩
  six_le_δt := h6
  deep_final := deep

/-- **Windows of `L` slots**, for final guarantees that name no slots (`LedInTime`). With a leader
in every slot, a timeout of `c + 1` slots is enough. -/
abbrev VoteTiming.everySlot {S : Setup} (T : VoteTiming S) (L : Nat) (hL : 3 * T.finalSlots + 2 ≤ L)
    (hδ : T.finalSlots < S.δt) (h6 : 6 ≤ S.δt) (deep : ∀ D, S.deepDepth = some D →
      40 * S.k + 28 * S.δt + 67 + 5 * T.signGap + 44 * (L + 2) ≤ 4 * D) :
    HealthyAssumptions S where
  toVoteTiming := T
  leaders := ⟨List.range (L + 1), by simp⟩
  span := L
  span_eq := by
    have h := pattern_span_mem ⟨List.range (L + 1), by simp⟩
    rw [List.mem_range] at h
    exact le_antisymm (by omega) (Pattern.le_span (List.mem_range.2 L.lt_succ_self))
  timely := by
    change TimelyLeaders _ T.finalSlots _
    have hin : ∀ j, j + 2 ≤ L → j ∈ {j | j ∈ List.range (L + 1) ∧ j + 1 ≠ L} := fun j hj =>
      ⟨List.mem_range.2 (by omega), by omega⟩
    exact ⟨hin 0 (by omega), T.finalSlots, hin _ (by omega), 2 * T.finalSlots, hin _ (by omega),
      le_rfl, by omega, fun e _ he => ⟨e, hin _ (by omega), e + T.finalSlots, hin _ (by omega),
        le_rfl, le_rfl, by omega⟩⟩
  six_le_δt := h6
  deep_final := deep

/-- **The healthy assumptions of an assumption set**: the four leaders, which come in time because
`2c ≤ 3c ≤ δt`. -/
abbrev ContractAssumptions.healthy {S : Setup} (A : ContractAssumptions S) : HealthyAssumptions S :=
  VoteTiming.four
    { fgSlots := A.fgSlots
      two_le_fgSlots := A.two_le_fgSlots
      signGap := A.signGap
      sign_liveness := A.sign_liveness
      releaseGap := A.releaseGap
      release_liveness := A.release_liveness }
    ((Nat.mul_le_mul_right _ (by decide)).trans A.timeout)
    (by
      have h := A.timeout
      have := A.two_le_fgSlots
      unfold finalSlotsOf at h
      omega)
    A.deep_final

/-- An assumption set stands for its healthy assumptions wherever these are asked for. -/
instance {S : Setup} : Coe (ContractAssumptions S) (HealthyAssumptions S) :=
  ⟨ContractAssumptions.healthy⟩

/-- The advert of an assumption set is the one of its healthy assumptions. -/
theorem healthyAdvert_healthy {S : Setup} (A : ContractAssumptions S) :
    healthyAdvert A.healthy = goldilocksAdvert A := rfl

theorem healthyContract_healthy {S : Setup} (A : ContractAssumptions S) :
    healthyContract A.healthy (healthyCoefficients S A.healthy) =
      goldilocksContract A (contract_coefficients S A) := rfl

end Consensus.Goldilocks

end

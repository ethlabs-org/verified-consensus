module
public import ConsensusLean.Spec.Occurs
public import ConsensusLean.Instances.Goldilocks.Family

@[expose] public section

/-! # Goldilocks is correct: the certified statements

`GoldilocksCorrect` and `GoldilocksRegimesOccur` are the two Goldilocks statements with a fixed
validator set that the comparator certifies (`Challenge.lean`). `GoldilocksCorrect` gives guarantees
on each run that follows the rules (`Spec/Correct`); `GoldilocksRegimesOccur` requires witness runs
for each regime (`Spec/Occurs`). Both concern `goldilocksFamily S` (`Family.lean`) for every setup
`S` with the stock FG quorum rule. `GoldilocksCorrect` gives its always and sleepy guarantees
without `A`; its healthy guarantees use `goldilocksAdvert A` for every `A : ContractAssumptions S`.
`GoldilocksRegimesOccur` requires sleepy and outage witnesses for every setup, and witnesses for
all regimes for each such `A`, when the validator population satisfies `Params.Room`. Each number of
`goldilocksAdvert A` is a closed formula in the protocol parameters `k`, `δ_t`, the FG delay in
slots `fgSlots`, the signing gap `G`, the release gap `R`, and the outer gap `X`.

* **Assumptions** (`ContractAssumptions`): the FG delay in slots `fgSlots ≥ 2` and the timeout
  `3·finalSlots ≤ δ_t`, where `finalSlots = fgSlots + ⌈(R + G)/4⌉`. Each validator has a
  public signing appointment within the signing-gap bound and a release time within the
  release-gap bound. In healthy runs, FG
  attestations arrive within `fgDelay = 4·fgSlots − 6` message delays, so those of a round reach
  every node within `fgSlots` slots. The paper's FG delay `Δ_F` is any bound with
  `c_F = ⌈(6Δ + Δ_F)/(4Δ)⌉ ≤ fgSlots`. `Setup` fixes the genesis root,
  `δ_t`, the lock window `k ≥ 2`, the fast increment `c ≥ 2` (read by no coefficient), the
  optimistic switch (on by default; read by no coefficient), the deep-source depth `D` (off by
  default), the FG quorum rule (stock in both statements), vote binding, signing calendar and
  release schedule.
  With deep sources on (`deepDepth = some D`), `D` admits the gap `3·finalSlots + 2`,
  the largest a progress pattern needs to tolerate a bad slot
  (`11 + healMargin (3·finalSlots + 2) ≤ 4D`, `deep_final`), and so every smaller gap.
  Neither statement restricts the vote binding.
* **Contract** (`goldilocksContract`): the standard thresholds, the slow delay, the outage
  numbers, and the progress patterns (`finalWindow A` for the final output, one honest ready
  proposer for the others, in every window of the outer gap). One shared outer gap `X` indexes
  every row; with deep sources on, only the gaps with `11 + healMargin X ≤ 4D` (`DeepAdmits`).
* **Coefficients** (`contract_coefficients`): catch-up `contract_catchUp`, heal `contract_heal`
  and latency `contract_latency`. Only the final latency depends on `finalSlots`; the heal
  coefficient includes `5G` for signing waits and no release term (a held attestation delays
  delivery, which the timeout `3·finalSlots ≤ δ_t` pays, not a report).

The time numbers (catch-up, heal, latency, arming lag, outage budget, outage look-back, recovery
delay) are coefficients of `ΔAC`, the node and the engine delay alike (`Δp = Δe`: L0 delivers
strictly before the bound).

The older statement that the node meets the obligations of a chain shape is proved, not certified
(`Milestones/Statements/Obligations`).

Statements only: no proofs here. -/

namespace Consensus.Goldilocks
open AsChainShape
open Blocks
open Consensus.Model (Public)

/-- The drain length `L_drain = 2k + X` of the nonfinal reset envelope. -/
def healthyDrainLen (S : Setup) (X : ℕ+) : Nat := 2 * S.k + X

/-- The spacing in slots of the four anchors that a final guarantee needs: the FG delay, and the
longest waits `R = releaseGap` and `G = signGap` rounded up to slots, `fgSlots + ⌈(R + G)/4⌉`. -/
def finalSlotsOf (fgSlots releaseGap signGap : Nat) : Nat :=
  fgSlots + (releaseGap + signGap + 3) / 4

/-- Fixed FG delay, signing-gap and timeout assumptions. `fgSlots` is the FG delay in slots
(`4ΔAC` each): in the healthy regime FG attestations arrive within `fgDelay` message delays, the
paper's `c_F ≤ fgSlots`; the timeout pays the route-A window including the signing wait. The final
pattern is determined by these, not chosen by a caller; outer gaps never enter the timeout
bound. The contract fixes the outage look-back at `η = 12k + 7`, independently of these
timing assumptions. -/
structure ContractAssumptions (S : Setup) where
  fgSlots : Nat
  two_le_fgSlots : 2 ≤ fgSlots
  /-- Maximum signing wait in protocol-delay units after the next public time. -/
  signGap : Nat := 0
  /-- Every validator has a public signing appointment within the gap bound. -/
  sign_liveness : ∀ (pub : Public) (y : Fin pub.n) (t : Time), 0 ≤ t →
    ∃ t', t ≤ t' ∧ t' < t + ((signGap : Time) + 1) * pub.ΔAC ∧
      pub.ΔAC ∣ t' ∧ S.sign pub y t' = true
  /-- Maximum wait, in protocol-delay units, from a signing to the release of the attestation. -/
  releaseGap : Nat := 0
  /-- Every validator may release within the gap bound from every time; at `releaseGap = 0`
  the schedule releases at every time `t ≥ 0`. -/
  release_liveness : ∀ (pub : Public) (y : Fin pub.n) (t : Time), 0 ≤ t →
    ∃ t', t ≤ t' ∧ t' ≤ t + (releaseGap : Time) * pub.ΔAC ∧ S.release pub y t' = true
  timeout : 3 * finalSlotsOf fgSlots releaseGap signGap ≤ S.δt
  /-- With deep sources on (`S.deepDepth = some D`), the depth admits the outer gap
  `3·finalSlots + 2`, the largest a progress pattern needs to tolerate a bad slot:
  `11 + healMargin S A (3·finalSlots + 2) ≤ 4D`, expanded. Vacuous for the stock setup
  (`deepDepth = none`). -/
  deep_final : ∀ D, S.deepDepth = some D →
      40 * S.k + 28 * S.δt + 67 + 5 * signGap +
        44 * (3 * finalSlotsOf fgSlots releaseGap signGap + 2) ≤ 4 * D := by
    intro _ h; cases h

/-- The delay within which FG attestations arrive in the healthy regime, `4·fgSlots − 6` message
delays (positive, `fgSlots ≥ 2`). With the 6 delays of a round before them, that is `fgSlots`
slots. -/
def ContractAssumptions.fgDelay {S : Setup} (A : ContractAssumptions S) : ℕ+ :=
  ⟨4 * A.fgSlots - 6, by have := A.two_le_fgSlots; omega⟩

/-- The final anchor spacing `fgSlots + ⌈(R + G)/4⌉` in slots. -/
def ContractAssumptions.finalSlots {S : Setup} (A : ContractAssumptions S) : Nat :=
  finalSlotsOf A.fgSlots A.releaseGap A.signGap

/-- Route-A four-anchor window `[0, c′, 2c′, 3c′]` at `c′ = finalSlots`. -/
def finalWindow {S : Setup} (A : ContractAssumptions S) : Pattern :=
  ⟨[0, A.finalSlots, 2 * A.finalSlots, 3 * A.finalSlots], by simp⟩

/-- The heal margin `16 L_drain + 8k + 28δ_t + 28X + 56 + 5G` allows for five signing waits. -/
def healMargin (S : Setup) (A : ContractAssumptions S) (X : ℕ+) : Nat :=
  16 * healthyDrainLen S X + 8 * S.k + 28 * S.δt + 28 * X + 56 + 5 * A.signGap

/-- The outer gaps a deep-source depth admits: with `S.deepDepth = some D`, the heal time of gap
`X` fits in the deep-source age, `11 + healMargin S A X ≤ 4D`. Every gap is admitted for the stock
setup (`deepDepth = none`). -/
def DeepAdmits (S : Setup) (A : ContractAssumptions S) (X : ℕ+) : Prop :=
  ∀ D, S.deepDepth = some D → 11 + healMargin S A X ≤ 4 * D

/-- Admissibility is closed downward: a depth that admits a gap admits every smaller one. -/
theorem DeepAdmits.mono {S : Setup} {A : ContractAssumptions S} {X Y : ℕ+} (h : DeepAdmits S A X)
    (hYX : (Y : Nat) ≤ X) : DeepAdmits S A Y := by
  intro D hD
  have := h D hD
  change 11 + (16 * (2 * S.k + (X : Nat)) + 8 * S.k + 28 * S.δt + 28 * (X : Nat) + 56 +
    5 * A.signGap) ≤ 4 * D at this
  change 11 + (16 * (2 * S.k + (Y : Nat)) + 8 * S.k + 28 * S.δt + 28 * (Y : Nat) + 56 +
    5 * A.signGap) ≤ 4 * D
  omega

/-- The final pattern's tolerance gap `3·finalSlots + 2` is admitted (`deep_final`). -/
theorem ContractAssumptions.deepAdmits_final {S : Setup} (A : ContractAssumptions S) :
    DeepAdmits S A ⟨3 * A.finalSlots + 2, by omega⟩ := by
  intro D h
  have := A.deep_final D h
  change 11 + (16 * (2 * S.k + (3 * finalSlotsOf A.fgSlots A.releaseGap A.signGap + 2)) + 8 * S.k +
    28 * S.δt + 28 * (3 * finalSlotsOf A.fgSlots A.releaseGap A.signGap + 2) + 56 +
    5 * A.signGap) ≤ 4 * D
  omega

/-- The gap `1` is admitted (`deepAdmits_final`, `DeepAdmits.mono`). -/
theorem ContractAssumptions.deepAdmits_one {S : Setup} (A : ContractAssumptions S) :
    DeepAdmits S A 1 :=
  A.deepAdmits_final.mono (by change 1 ≤ 3 * A.finalSlots + 2; omega)

/-- Only guarantees are chosen: positive finite catch-up and finite heal/latency
coefficients at every capability and outer gap. -/
structure ContractCoefficients where
  catchUp : ℕ+
  heal : Capability → ℕ+ → Nat
  latency : Capability → ℕ+ → Nat

/-- Catch-up `19` delays: it covers the Sleepy margin, `18ΔAC + 1 ≤ 19ΔAC` for every delay
`ΔAC ≥ 1`. -/
def contract_catchUp (S : Setup) (_A : ContractAssumptions S) : ℕ+ :=
  ⟨19, by decide⟩

/-- The finite healing witness `catchUp + healMargin S A X` at every capability; expanded,
`40k + 28δ_t + 44X + 75 + 5G`. -/
def contract_heal (S : Setup) (A : ContractAssumptions S) : Capability → ℕ+ → Nat :=
  fun _ X => (contract_catchUp S A : Nat) + healMargin S A X

/-- Latency pays for the selected window and the final publication reserve. The final latency
`4(X + 3·finalSlots) + 1` covers the window of span `3·finalSlots` and one delay. The nonfinal
latency is `4X + 6`. -/
def contract_latency (S : Setup) (A : ContractAssumptions S) :
    Capability → ℕ+ → Nat
  | .available, X => 4 * (X : Nat) + 6
  | .stable, X => 4 * (X : Nat) + 6
  | .final, X => 4 * ((X : Nat) + 3 * A.finalSlots) + 1

/-- The guarantee coefficients: catch-up `contract_catchUp`, heal
`contract_heal` and latency `contract_latency`. -/
noncomputable def contract_coefficients (S : Setup) (A : ContractAssumptions S) :
    ContractCoefficients where
  catchUp := contract_catchUp S A
  heal := contract_heal S A
  latency := contract_latency S A

/-- Standard fixed resilience fractions, the coefficient record `C`, and the numbers below.
Final progress is the chosen local pattern at every positive outer gap the deep-source depth
admits (`DeepAdmits`; every gap for the stock setup). One shared gap `X` indexes every row.
An abbreviation exposes the index type for the adapter signatures.

* slow delay `A.fgDelay = 4·fgSlots − 6`: in the healthy regime FG attestations arrive within
  that many message delays (the final gap `finalSlots` also accounts for signing and release
  waits).

Outage numbers (slot `4ΔAC`; slow arming only):
* arming lag `4k + 6`: the label before the outage label (`k + 1½` slots before `b₀`) is fully
  armed by `b₀`;
* look-back `η = 12k + 7`: the proof window
  `[b₀ − (4k+6)ΔAC, b₁ + (4k+6)ΔAC]` has length at most
  `(budget + 2(4k+6))ΔAC = (12k+7)ΔAC`;
* outage participation catch-up `max cDur (η·ΔAC − 1)`: readiness covers the whole
  look-back, since `Ready c` requires `c + 1` awake time units. Readers keep `cDur`;
* recovery delay `9`: enough for the restored votes of the locked validators to bring
  the confirmed read back above the record;
* budget `4k − 5`: the bound of the obligations proof (the lock window keeps an unpolluted label for
  outages up to `(4k − 5)ΔAC`, `exists_unpolluted_label`).
The reasons behind these numbers are in `docs/decisions.md` §"Contract numbers".
The growing-fault windows (`docs/decisions.md` §"Adversary growth"):
* sleepy look-ahead `ahead = 5`: support at the participation point `t_s + Δ` of a
  slot's votes is last counted by the slot's confirmation update at `t_s + 6Δ`;
* proposer hold `1`: a proposer honest through `t_s + Δ`, when the slot's votes are
  cast, cannot split them with a second proposal of its slot;
* committee look-ahead `5`: the same fault charge as the population clause. At every run time,
  the bound holds for every nonempty committee selected in the preceding `η·ΔAC`, restricted
  to nonnegative selection times. This includes the proof's committees at one common observation
  time. Each look-ahead is set from its own consumer.
These numbers are not claimed minimal. -/
abbrev goldilocksContract {S : Setup} (A : ContractAssumptions S)
    (C : ContractCoefficients) : Contract ProgressReq where
  Idx := {X : ℕ+ // DeepAdmits S A X}
  idx_nonempty := ⟨⟨1, A.deepAdmits_one⟩⟩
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
      { pattern := if cap = .final then finalWindow A else Pattern.single
        gap := X.1
        hold := 1 }

/-- What Goldilocks advertises: the numbers of `goldilocksContract A (contract_coefficients S A)`
and its leader patterns, at every outer gap of `X` slots that the deep-source depth admits. The
pattern is one proposer for the available and stable outputs, and the four anchors of
`finalWindow A` for the final one. A pattern starts within every `X` slots: every window that
opens inside the stretch a claim names and still fits in it, the pattern's span included, has a
start slot from which the whole pattern is led by honest ready proposers (`PatternRecurrence`).
Each proposer is also honest one delay later, or at the horizon if that is earlier. -/
noncomputable def goldilocksAdvert {S : Setup} (A : ContractAssumptions S) : Advert :=
  let K := goldilocksContract A (contract_coefficients S A)
  { Idx := K.Idx
    idx_nonempty := K.idx_nonempty
    params := K.params
    progress := fun cap X =>
      { pattern := if cap = .final then finalWindow A else Pattern.single
        gap := X.1
        hold := 1 } }

/-- What the sleepy guarantees advertise, for every setup: the numbers and the pattern that
`goldilocksAdvert A` has for the available and stable outputs, at every gap `X`. They depend on no
assumption set. The sleepy threshold is `θ = 1/2`, as set in `Params.standard`. The sleepy
guarantees do not read the heal point, the slow delay, `β`, `βK`, `α`, or the latency and pattern of
the final output, so the values here promise nothing about them. `SleepyOccurs` reads them too, but
only to say how many validators are enough and which runs exist. -/
def goldilocksSleepyAdvert (S : Setup) : Advert where
  Idx := ℕ+
  idx_nonempty := inferInstance
  params := { Params.standard (Idx := ℕ+) 19 (4 * S.k + 6) (4 * S.k - 5) (fun _ _ => 0)
      (fun _ X => 4 * (X : Nat) + 6) with
    η := 12 * S.k + 7, recovery := 9, ahead := 5, committeeAhead := 5 }
  progress := fun _ X => { pattern := Pattern.single, gap := X, hold := 1 }

/-- **Goldilocks is correct.** It provides all three ledgers (available and stable are one output),
and for every setup `S` that counts FG quorums with the stock rule:

* it is always correct (`AlwaysRun`): among other things, conflicting final reads convict a third of
  the validators, or honest nodes saw a hash collision;
* it is correct when sleepy, with a sleepy majority, at the numbers of `goldilocksSleepyAdvert S`;
* for every assumption set `A` (the FG delay, signing-gap and release-gap bounds, the timeout and
  the deep-source depth), it is correct when healthy, at the numbers and leader patterns of
  `goldilocksAdvert A`: fewer than a third of all validators and fewer than half of every nonempty
  voting committee faulty.

The numbers are admissible (`Params.Admissible`), which the statement does not repeat: the fractions
are the optimal ones, the catch-up is 19 delays, and the outage budget `4k − 5` is positive at every
`k ≥ 2`.

The finite set of validators and the environment are any. -/
def GoldilocksCorrect : Prop :=
  (∀ c, (schema.output c).isSome) ∧
  ∀ S : Setup, (∀ gp, S.quorum gp = .stock gp.n gp.hn) →
    AlwaysCorrect (goldilocksFamily S) (goldilocksTxs S) (1 / 3) ∧
    SleepyCorrect (goldilocksLeaders S) (goldilocksSleepyAdvert S) ∧
    ∀ A : ContractAssumptions S,
      (goldilocksAdvert A).params.OptimalFaultTolerance ∧
      HealthyCorrect (goldilocksLeaders S) (goldilocksAdvert A)

/-- **The regimes of `GoldilocksCorrect` occur**, among any finite set of validators large enough
for the fractions (`Params.Room`; here at least five): the sleepy and outage regimes for every
setup, at the numbers of `goldilocksSleepyAdvert S` and every gap, and all regimes for every
assumption set `A`, at the numbers of `goldilocksAdvert A` and the gaps that `A` admits. -/
def GoldilocksRegimesOccur : Prop :=
  ∀ (S : Setup) (V : Type) [Fintype V] [DecidableEq V], (∀ gp, S.quorum gp = .stock gp.n gp.hn) →
    ((goldilocksSleepyAdvert S).params.Room (Fintype.card V) →
      SleepyOccurs (goldilocksLeaders S) (goldilocksSleepyAdvert S)
        (regimes (goldilocksLeaders S) (goldilocksSleepyAdvert S)) V) ∧
    ∀ A : ContractAssumptions S, (goldilocksAdvert A).params.Room (Fintype.card V) →
      Occurs (goldilocksLeaders S) (goldilocksAdvert A)
        (regimes (goldilocksLeaders S) (goldilocksAdvert A)) V

end Consensus.Goldilocks

end

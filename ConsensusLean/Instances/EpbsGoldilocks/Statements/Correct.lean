module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol
public import ConsensusLean.Spec.Occurs

@[expose] public section

/-! # ePBS Goldilocks is correct: the certified statements

`EpbsCorrect` and `EpbsRegimesOccur` are the two ePBS statements that the comparator certifies
(`Challenge.lean`); the other ePBS claims stay proved lemmas (`docs/decisions.md` §"Trusted surface
and Challenge scope"). `EpbsCorrect` gives guarantees on each run that follows the rules
(`Spec/Correct`); `EpbsRegimesOccur` requires witness runs for each regime (`Spec/Occurs`). Both use
`epbsLeaders` and `epbsAdvert`. This module holds no other closed statement, because every closed
`Prop` of a milestone statements module is a comparator root. -/

namespace Consensus.EpbsGoldilocks
open Blocks

/-- Slots of four delays, each led by its proposer role; the regimes watch the slot's C1 committee,
the seats that cast HEAD votes. -/
def epbsLeaders (ep : EpbsParams) : Model.Leaders (epbsFamily ep) where
  grid pub := ⟨4 * pub.ΔAC, Int.mul_pos (by decide) pub.ΔAC_pos⟩
  role _ s := Role.proposer s
  committee pub t := some (.c1 (t / (4 * pub.ΔAC)).toNat)

/-- What ePBS Goldilocks advertises: the numbers of `epbsContract ep` and its leader patterns, at
every outer gap of `X ≥ 1` slots. The pattern is one proposer for the available and stable
outputs, and four proposers `fgSlots` apart for the final one. A pattern starts within every `X`
slots: every window that opens inside the stretch a claim names and still fits in it, the
pattern's span included, has a start slot from which the whole pattern is led by honest ready
proposers (`PatternRecurrence`). Each proposer is also honest one delay later, or at the horizon
if that is earlier. -/
def epbsAdvert (ep : EpbsParams) : Advert where
  Idx := ℕ+
  idx_nonempty := inferInstance
  params := (epbsContract ep).params
  progress := fun cap X => { gap := X, hold := 1, pattern := if cap = .final then
    ⟨[0, ep.fgSlots, 2 * ep.fgSlots, 3 * ep.fgSlots], by simp⟩ else Pattern.single }

/-- **ePBS Goldilocks is correct.** It provides all three ledgers (available and stable are one
output), and for every parameter set that counts FG quorums with the stock rule:

* it is always correct (`AlwaysRun`): among other things, conflicting final reads convict a third of
  the validators, or honest nodes saw a hash collision;
* it is correct when sleepy, at the numbers and leader patterns of `epbsAdvert`: a sleepy majority;
* it is correct when healthy, with fewer than a third of all validators and fewer than half of
  every nonempty HEAD committee faulty, if the timeout is at least three times the number of FG
  slots.

The numbers are admissible (`Params.Admissible`), which the statement does not repeat: the fractions
are the optimal ones, the catch-up is 19 delays, and the outage budget `4k − 5` is positive at every
`k ≥ 2`.

Liveness is about transactions submitted to honest, awake nodes, and beacon blocks alone provide it.
It promises nothing about payloads: it holds even if every payload is withheld. -/
def EpbsCorrect : Prop :=
  (∀ c, (epbsSchema.output c).isSome) ∧
  ∀ ep : EpbsParams, (∀ gp, ep.quorum gp = .stock gp.n gp.hn) →
    AlwaysCorrect (epbsFamily ep) (1 / 3) ∧
    (epbsAdvert ep).params.OptimalFaultTolerance ∧
    SleepyCorrect (epbsLeaders ep) (epbsAdvert ep) ∧
    (3 * ep.fgSlots ≤ ep.timeout → HealthyCorrect (epbsLeaders ep) (epbsAdvert ep))

/-- **The regimes of `EpbsCorrect` occur**, whatever the timeout. -/
def EpbsRegimesOccur : Prop :=
  ∀ (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V],
    (∀ gp, ep.quorum gp = .stock gp.n gp.hn) → (epbsAdvert ep).params.Room (Fintype.card V) →
      Occurs (epbsLeaders ep) (epbsAdvert ep) (regimes (epbsLeaders ep) (epbsAdvert ep)) V

end Consensus.EpbsGoldilocks

end

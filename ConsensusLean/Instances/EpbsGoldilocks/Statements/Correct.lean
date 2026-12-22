module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol
public import ConsensusLean.Spec.Correct

@[expose] public section

/-! # ePBS Goldilocks is correct: the certified headline

`EpbsGoldilocksCorrectAll` is the one ePBS statement the comparator certifies (`Challenge.lean`);
the other ePBS claims stay proved lemmas (`docs/decisions.md` §"Trusted surface and Challenge
scope"). It is stated on single runs (`Spec/Correct`), over the leaders `epbsLeaders` and the
numbers `epbsAdvert`. This module holds one closed statement, because every closed `Prop` of a
milestone statements module is a comparator root. -/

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

/-- **ePBS Goldilocks is correct.** For every parameter set `ep`:

* its numbers have the optimal fault-tolerance fractions;
* whatever the timeout and the network, on every run that respects the schedule and sleep rules: no
  honest validator is framed, final is a prefix of stable and stable of available, final never rolls
  back, and conflicting final reads are accountable or a hash collision was seen; or one of the
  failures below happened. These are the rows of `RunTable` that assume no regime, so the table is
  taken at regimes that never hold;
* if the timeout is at least three times the number of FG slots, the protocol is `Correct`: on every
  such run, with any finite set of validators in any environment, the whole table holds or one of
  the failures below happened; and the regimes occur among any finite set of validators large enough
  for the fractions (`Params.Room`).

The failures (`BindingFailure`) are: an honest node received a forged signature, an honest node
received a message whose signer was not selected for its role, or the selection is inadmissible. The
first two mean that a check in the deployment let through what it must reject. One failure anywhere
in the run, even at its end, lifts every guarantee for that run. A hash collision does not: it
excuses only the claims of the table that name it. Unlike in stock Goldilocks, HEAD votes are no
exception: this protocol checks no membership proof itself, so a HEAD vote whose signer was not
selected must be rejected before it reaches the protocol.

At least two FG slots is the standing bound of every `EpbsParams` (`two_le_fgSlots`). The one
further hypothesis is that the FG quorum rule is the stock rule, `⌈2n/3⌉` signers; it weights FG
votes only, and the HEAD and PTC committees and the release and payment counts keep their own.
The laws of the trace and adequacy hold for every protocol of the model (`sysOf_laws`,
`sysOf_adequate`) and are not restated.

Liveness is about transactions submitted to awake, honest nodes, and it is met through beacon
blocks alone: an honest proposer writes its mempool into the beacon block's input, which every
ledger reads, while an envelope's transactions enter a ledger only for a FULL block whose binding
envelope the reader holds. So the liveness this states promises nothing about payloads: it holds
even if every payload is withheld. -/
def EpbsGoldilocksCorrectAll : Prop :=
  ∀ ep : EpbsParams, (∀ gp, ep.quorum gp = .stock gp.n gp.hn) →
    let L := epbsLeaders ep
    let K := epbsAdvert ep
    K.params.OptimalFaultTolerance ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (E : Env V) (rho : Model.Run (epbsFamily ep) E),
      rho.StructuralValid →
        RunTable L K rho (fun _ => False) False (fun _ _ _ => False) (Accountable K rho) ∨
          rho.BindingFailure) ∧
    (3 * ep.fgSlots ≤ ep.timeout →
      Correct L K ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V], K.params.Room (Fintype.card V) →
        Occurs L K (regimes L K) V)

end Consensus.EpbsGoldilocks

end

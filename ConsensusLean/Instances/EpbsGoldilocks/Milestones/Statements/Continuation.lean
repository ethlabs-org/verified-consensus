module
public import ConsensusLean.Milestones.Continuation
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct

@[expose] public section

/-! # ePBS Goldilocks continues after healing (statement, untrusted)

`EpbsContinues`: once a run has healed, the available and the stable output of ePBS Goldilocks stay
safe and live while honest validators fall asleep and more validators are compromised (`Continues`,
`Milestones/Continuation`). The leaders, the numbers, the stock FG quorum rule and the bound on the
timeout are those of the healthy guarantees in `EpbsCorrect`; the other premises are those of the
hand-over. As in `EpbsCorrect`, no premise asks builders to deliver their payloads or members of the
payload timeliness committee to be honest. Safety covers the whole ledger, with the transactions of
the payloads in it. Liveness holds even if every payload is withheld, and promises no payload.
`EpbsHandoverOccurs`: runs that hand over exist among at least five validators. No certified
statement reaches this module. -/

namespace Consensus.EpbsGoldilocks

/-- **ePBS Goldilocks continues after healing**, for every parameter set that counts FG quorums with
the stock rule and whose timeout is at least three times the number of FG slots. -/
def EpbsContinues : Prop :=
  ∀ ep : EpbsParams, (∀ gp, ep.quorum gp = .stock gp.n gp.hn) → 3 * ep.fgSlots ≤ ep.timeout →
    Continues (epbsLeaders ep) (epbsAdvert ep)

/-- **The hand-over regime of ePBS occurs** among any finite set of at least five validators,
for every parameter set with the stock rule, whatever the timeout. -/
def EpbsHandoverOccurs : Prop :=
  ∀ (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V],
    (∀ gp, ep.quorum gp = .stock gp.n gp.hn) →
      5 ≤ Fintype.card V → HandoverOccurs (epbsLeaders ep) (epbsAdvert ep) V

end Consensus.EpbsGoldilocks

end

module
public import ConsensusLean.Milestones.Continuation
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct

@[expose] public section

/-! # ePBS Goldilocks continues after healing (statement, untrusted)

`EpbsContinues`: after a run has healed, the available and the stable output of ePBS Goldilocks stay
safe and live when honest validators fall asleep (`Continues`, `Milestones/Continuation`), at the
leaders and numbers of `EpbsCorrect` and under its premises: the stock FG quorum rule and a timeout
of at least three FG gaps. Payloads add no premise: nothing is assumed about builders or about the
payload timeliness committee, and liveness is about the transactions in beacon blocks, as in
`EpbsCorrect`. `EpbsHandoverOccurs`: runs that hand over exist among at least five validators. No
certified statement reaches this module. -/

namespace Consensus.EpbsGoldilocks

/-- **ePBS Goldilocks continues after healing.** -/
def EpbsContinues : Prop :=
  ∀ ep : EpbsParams, (∀ gp, ep.quorum gp = .stock gp.n gp.hn) → 3 * ep.fgSlots ≤ ep.timeout →
    Continues (epbsLeaders ep) (epbsAdvert ep)

/-- **The hand-over regime of ePBS occurs** among any finite set of at least five validators,
whatever the timeout. -/
def EpbsHandoverOccurs : Prop :=
  ∀ (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V],
    (∀ gp, ep.quorum gp = .stock gp.n gp.hn) →
      5 ≤ Fintype.card V → HandoverOccurs (epbsLeaders ep) (epbsAdvert ep) V

end Consensus.EpbsGoldilocks

end

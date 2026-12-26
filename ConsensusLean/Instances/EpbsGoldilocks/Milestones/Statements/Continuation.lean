module
public import ConsensusLean.Milestones.Continuation
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct

@[expose] public section

/-! # ePBS Goldilocks continues after healing (statement, untrusted)

`EpbsContinues`: once a run has healed, the available and the stable output of ePBS Goldilocks stay
safe while honest validators fall asleep and more validators are compromised, and live if good slots
recur (`ContinuedRun`, `Milestones/Continuation`). The leaders, the numbers, the stock FG quorum
rule and the bound on the timeout are those of the healthy guarantees in `EpbsCorrect`; the other
premises are those of the hand-over. As in `EpbsCorrect`, safety asks nothing of builders or of the
payload committee, and liveness does.
`EpbsHandoverOccurs`: runs that hand over exist among at least five validators. No certified
statement reaches this module. -/

namespace Consensus.EpbsGoldilocks

/-- **ePBS Goldilocks continues after healing**, for every parameter set that counts FG quorums with
the stock rule and whose timeout is at least three times the number of FG slots. -/
def EpbsContinues : Prop :=
  ∀ ep : EpbsParams, (∀ gp, ep.quorum gp = .stock gp.n gp.hn) → 3 * ep.fgSlots ≤ ep.timeout →
    let L := epbsLeaders ep
    let K := epbsAdvert ep
    ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Env V) (rho : Model.Run (epbsFamily ep) E),
      rho.StructuralValid →
      ((∀ cap g, cap ≠ .final → epbsSchema.output cap = some g → ∀ X gst T,
          Handover L K rho gst T → healFrom K rho cap X gst ≤ T →
          LedOn L K rho cap X (readyFrom K rho gst) (healFrom K rho cap X gst) →
            (reads rho).ReadySafe (delays rho K.params.catchUp) g (healFrom K rho cap X gst)) ∧
        ∀ N, ContinuedRun L (epbsTxAdvert ep N) rho fun gst T =>
          Handover L K rho gst T ∧ GoodSlotsOn rho N (readyFrom K rho gst) rho.horizon) ∨
      rho.Forgery ∨ rho.HashCollision

/-- **The hand-over regime of ePBS occurs** among any finite set of at least five validators,
for every parameter set with the stock rule, whatever the timeout. -/
def EpbsHandoverOccurs : Prop :=
  ∀ (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V],
    (∀ gp, ep.quorum gp = .stock gp.n gp.hn) →
      5 ≤ Fintype.card V → HandoverOccurs (epbsLeaders ep) (epbsAdvert ep) V

end Consensus.EpbsGoldilocks

end

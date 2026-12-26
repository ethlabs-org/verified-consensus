module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct

@[expose] public section

/-! # Good slots occur (statement, untrusted)

`EpbsCorrect` promises liveness if good slots recur (`GoodSlotsOn`). `EpbsGoodSlotsOccur` says that
they do on some run in every regime with synchrony, so that promise is not empty. On that run
everybody is honest and awake, and builders bid by the ordinary rules. No certified statement
reaches this module. -/

namespace Consensus.EpbsGoldilocks
open Model

/-- **Good slots occur.** For every parameter set with the stock quorum rule, wherever the regimes
have room and at every message delay above 1, one clean run is sleepy throughout and healthy from
time 0. Every three slots have a good one, all leader patterns recur, and the finalized ledger owes
a transaction, at every gap `X` of the final pattern. -/
def EpbsGoodSlotsOccur : Prop :=
  ∀ (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V],
    (∀ gp, ep.quorum gp = .stock gp.n gp.hn) → (epbsAdvert ep).params.Room (Fintype.card V) →
    ∀ (X : ℕ+) (Δ : Time), 1 < Δ →
      let K := epbsAdvert ep
      ∃ (E : Env V) (rho : Model.Run (epbsFamily ep) E), CleanAt Δ rho ∧ Sleepy K rho ∧
        Healthy K rho 0 ∧ GoodSlotsOn rho 3 0 rho.horizon ∧
        (∀ cap i, LedOn (epbsLeaders ep) K rho cap i 0 rho.horizon) ∧
        rho.point.TxLiveActive (delays rho K.params.catchUp) (healFrom K rho .final X 0)
          (delays rho ((epbsTxAdvert ep 3).params.latency .final X))

end Consensus.EpbsGoldilocks

end

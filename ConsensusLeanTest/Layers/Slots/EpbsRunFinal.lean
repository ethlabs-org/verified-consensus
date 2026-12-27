module
public import ConsensusLeanTest.Layers.Combined.TodayEpbsFinality
public import ConsensusLeanTest.Layers.Slots.EpbsHealthy

@[expose] public section

/-! # The final ledger of today's ePBS engine grows: the statement

`EngineHealthyLive` leaves out one part of the certified `healthyLive`: that transactions reach the
*final* ledger. Here it is, in the words of the certified statement (`HealthyRun.healthyLive` at the
capability `final`).

A transaction is in the block of a leader, and this block is final when nodes have the block of the
last of four leaders. Nothing is asked of payloads. The final ledger ends before the payload of the
last final block, so a transaction that is only in a payload waits for the next one.

The latency is 3 delays longer than the certified one, as for the other ledgers (`ourAdvert`). By
the paper level 1 delay more would do (`TodayEpbsQuick.FinalityGrows`). -/

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks Model Blocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
  (r : (epbsSystem ep V).Run)

/-- **Transactions reach the final ledger of every ready reader** from the heal point on, if the
leaders come until the end of the run: in every `X` slots a pattern of four leaders starts,
`fgSlots` slots apart. The latency is `4 (X + 3 fgSlots) + 4` delays, and the certified one
`4 (X + 3 fgSlots) + 1`. In both statements the delay in which a transaction spreads comes on
top. -/
def EngineFinalLive : Prop := ∀ (X : (epbsAdvert ep).Idx) (gst : Time),
  Clean r → 3 * ep.fgSlots ≤ ep.timeout →
    Healthy (epbsLeaders ep) (epbsAdvert ep) r.2 gst →
      LedOn (epbsLeaders ep) (epbsAdvert ep) r.2 .final X (readyFrom (epbsAdvert ep) r.2 gst)
        r.2.horizon →
        (reads r.2).TxLive (delays r.2 (epbsAdvert ep).params.catchUp) .finalized
          (healFrom (epbsAdvert ep) r.2 .final X gst)
          (delays r.2 (4 * ((X.1 : Nat) + 3 * ep.fgSlots) + 4))

/-- **The certified guarantees of the healthy situation**, for all ledgers, with our latency. -/
def EngineHealthyCorrect : Prop := Clean r → 3 * ep.fgSlots ≤ ep.timeout →
  HealthyRun (epbsLeaders ep) (ourAdvert ep) r.2
    (Healthy (epbsLeaders ep) (ourAdvert ep) r.2)

end Consensus.Layers.Slots.EpbsRun
end

module
public import ConsensusLean.Milestones.TimelyLeaders
public import ConsensusLeanLayers.Combined.TodayEpbsFinality
public import ConsensusLeanLayers.Slots.EpbsHealthy

@[expose] public section

/-! # The final ledger of today's ePBS engine grows: the statement

`EngineHealthyLive` leaves out one part of the certified `healthyLive`: that transactions reach the
*final* ledger. Here it is, in the words of the certified statement (`HealthyRun.healthyLive` at the
capability `final`).

A transaction is in the payload of a good slot, or in one before it. All vote for this payload in
the next slot, so the leaders that come after it build on it. The block of a leader is final when
nodes have the block of the last of four leaders. The final ledger ends before the payload of the
last final block, and so it has this one. -/

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks Model Blocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
  (r : (epbsSystem ep V).Run)

/-- **Transactions reach the final ledger of every ready reader** from the heal point on, if every
`N` slots have a good one, and leaders come until the end of the run: in every `X` slots a pattern
of four leaders starts, `fgSlots` slots apart. The latency is the certified
`4 (N + X + 3 fgSlots) + 3` delays. The delay in which a transaction spreads comes on top. -/
def EngineFinalLive : Prop := ∀ (X : (epbsAdvert ep).Idx) (N : ℕ+) (gst : Time),
  Clean r → 2 * ep.fgSlots ≤ ep.timeout → 6 ≤ ep.timeout →
    Healthy (epbsAdvert ep) r.2 gst →
      LedOn (epbsLeaders ep) (epbsAdvert ep) r.2 .final X (readyFrom (epbsAdvert ep) r.2 gst)
        r.2.horizon →
        GoodSlotsOn r.2 N (readyFrom (epbsAdvert ep) r.2 gst) r.2.horizon →
          (reads r.2).TxLive (delays r.2 (epbsAdvert ep).params.catchUp) .finalized
            (healFrom (epbsAdvert ep) r.2 .final X gst)
            (delays r.2 ((epbsTxAdvert ep N).params.latency .final X))

/-- **The leaders of a run come in time** (`Blocks.LedInTime`), from the time on when its users are
ready: in every `X` slots a window of `L` slots starts whose honest leaders leave every height
before its timeout. They may be in other slots in each window, as with leaders drawn at random. The
pattern of `EngineFinalLive` is one case (`led_timely`). -/
def LedTimely (L : Nat) (X : ℕ+) (gst : Time) : Prop :=
  Blocks.LedInTime r.2.point r.2.key (fun s => r.2.sel (.proposer s))
    ⟨4 * r.1.ΔAC, Int.mul_pos (by decide) r.1.ΔAC_pos⟩ ep.fgSlots ep.timeout L X 1
    (delays r.2 (epbsAdvert ep).params.catchUp) (readyFrom (epbsAdvert ep) r.2 gst) r.2.horizon

/-- **The final ledger grows when leaders come in time**, wherever their slots are, with a timeout
of one round of votes and at least six slots. The latency is `4 (N + X + L) + 3` delays. -/
def EngineFinalTimely : Prop := ∀ (X N : ℕ+) (L : Nat) (gst : Time),
  Clean r → ep.fgSlots ≤ ep.timeout → 6 ≤ ep.timeout → Healthy (epbsAdvert ep) r.2 gst →
    LedTimely r L X gst → GoodSlotsOn r.2 N (readyFrom (epbsAdvert ep) r.2 gst) r.2.horizon →
      (reads r.2).TxLive (delays r.2 (epbsAdvert ep).params.catchUp) .finalized
        (healFrom (epbsAdvert ep) r.2 .final X gst) (delays r.2 (4 * ((N : Nat) + X + L) + 3))

/-- **The certified guarantees of the healthy situation**, for all ledgers. The
timeout may be shorter than the certified one. Whatever the builders do, ready readers are safe from
the heal point on. Where good slots recur, transactions get in. -/
def EngineHealthyCorrect : Prop := Clean r → 2 * ep.fgSlots ≤ ep.timeout → 6 ≤ ep.timeout →
  let K := epbsAdvert ep
  (∀ cap g, cap ≠ .final → epbsSchema.output cap = some g → ∀ X gst, Healthy K r.2 gst →
      LedOn (epbsLeaders ep) K r.2 cap X (readyFrom K r.2 gst) (healFrom K r.2 cap X gst) →
        (reads r.2).ReadySafe (delays r.2 K.params.catchUp) g (healFrom K r.2 cap X gst)) ∧
    ∀ N, HealthyRun (epbsLeaders ep) (epbsTxAdvert ep N) r.2 fun gst =>
      Healthy K r.2 gst ∧ GoodSlotsOn r.2 N (readyFrom K r.2 gst) r.2.horizon

end Consensus.Layers.Slots.EpbsRun
end

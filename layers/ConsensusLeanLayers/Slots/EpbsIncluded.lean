module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Inclusion
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
public import ConsensusLeanLayers.Slots.EpbsRun

@[expose] public section

/-! # An honest ePBS proposal gets included: the statements

**Not certified.** The proposer of slot `n` is ready when the slot starts, at time `t`, and still
honest one delay later. Then every ready user sees its block on the confirmed chain, however the
others vote and whatever builders and payload committees do.

| | when users see it | what is asked besides |
| --- | --- | --- |
| `blockHealed` | from `t + 6Δ` on | the run is healthy, and its heal point is over by `t` |
| `blockSleepy` | from `t + 6Δ` on | the run is sleepy |
| `blockEarly` | before `t + 2Δ` | healed by `t`, less than a quarter of the committee faulty |
| `payloadEarly` | before `t + 6Δ` | as for `payload`, under a quarter of that committee faulty |
| `payload` | from `t + 10Δ` on | healed by `t + 4Δ`, and the next committee votes for the payload |

The last two are about the block with its payload. Honest voters of the next slot vote for the
payload if it came in time and the payload committee says so (`TodayEpbs.TimelyIn`).

**Against `ProposalReads`**, which says the same of older proofs:
* It asks that finality was reset by a lock of an honest node at least `2 k + 5` slots before
  (`FGDrained`), and only that the timeout is `fgSlots` or more. Here this is `HealedBy`: the heal
  point of the certified statement is over, and leaders came until then. So a user needs no fact
  about locks. The timeout is `fgSlots` or more, and at least 6.
* The early part there asks that honest members vote for the block, and that ready nodes have their
  votes in time. Both follow here.
* The two about the payload there ask that an honest node has the payload one delay after `t`, that
  honest members of the next committee vote in time, and for `payload` that less than a third of it
  is faulty. None of this is asked here.
* `blockSleepy` and `payload` hold there at one time, and here from this time on. -/

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] (r : (epbsSystem ep V).Run)

/-- **The run has healed by time `t`**: it is healthy from some time on, honest leaders came often
enough until the heal point of the certified statement, and `t` is not before this point. -/
def HealedBy (t : Time) : Prop :=
  (ep.fgSlots ≤ ep.timeout ∧ 6 ≤ ep.timeout) ∧ ∃ (gst : Time) (X : (epbsAdvert ep).Idx),
    Healthy (epbsAdvert ep) r.2 gst ∧
      LedOn (epbsLeaders ep) (epbsAdvert ep) r.2 .available X (readyFrom (epbsAdvert ep) r.2 gst)
        (healFrom (epbsAdvert ep) r.2 .available X gst) ∧
        healFrom (epbsAdvert ep) r.2 .available X gst ≤ t

/-- **Every honest member of the committee of slot `s` that votes, votes for `x`** or for something
that extends it. (`Ordered` holds in every run without a hash collision.) -/
def VoteFor (s : Nat) (x : Node) : Prop :=
  ∀ k, ∀ o ∈ r.2.releasesAt k, ∀ a : HeadVote (Fintype.card V), o.msg = .data (.ac (.head a)) →
    Wire.authentic o (.head a) → a.slot = s →
      have : Nonempty V := ⟨r.2.key a.signer⟩
      r.2.SendsAt (r.2.key a.signer) k (evtTime r k) → ∀ [Ordered r], spot r x ≤ spot r a.target

/-- **What users see of the block `b`** of an honest proposer. -/
structure Included (b : Beacon (Fintype.card V)) : Prop where
  blockHealed : let t : Time := 4 * r.1.ΔAC * b.slot
    HealedBy r t → ∀ z ≥ t + 6 * r.1.ΔAC, ∀ v, ReadyRead ep r v z →
      ∃ status, OnChain ep r .confirmed v z b status
  blockSleepy : let t : Time := 4 * r.1.ΔAC * b.slot
    Sleepy (epbsAdvert ep) r.2 → ∀ z ≥ t + 6 * r.1.ΔAC, ∀ v, ReadyRead ep r v z →
      ∃ status, OnChain ep r .confirmed v z b status
  blockEarly : let t : Time := 4 * r.1.ΔAC * b.slot
    HealedBy r t → HeadFaultBound ep r b.slot 4 r.2.horizon →
      ∀ v, ReadyRead ep r v (t + 2 * r.1.ΔAC) → ∃ u, t ≤ u ∧ u < t + 2 * r.1.ΔAC ∧
        HonestRead r v u ∧ ∃ status, OnChain ep r .confirmed v u b status
  payloadEarly : let t : Time := 4 * r.1.ΔAC * b.slot
    HealedBy r (t + 4 * r.1.ΔAC) → VoteFor r (b.slot + 1) ⟨b.root, .full⟩ →
      HeadFaultBound ep r (b.slot + 1) 4 r.2.horizon →
        ∀ v, ReadyRead ep r v (t + 6 * r.1.ΔAC) → ∃ u, t + 4 * r.1.ΔAC ≤ u ∧
          u < t + 6 * r.1.ΔAC ∧ HonestRead r v u ∧ OnChain ep r .confirmed v u b .full
  payload : let t : Time := 4 * r.1.ΔAC * b.slot
    HealedBy r (t + 4 * r.1.ΔAC) → VoteFor r (b.slot + 1) ⟨b.root, .full⟩ →
      ∀ z ≥ t + 10 * r.1.ΔAC, ∀ v, ReadyRead ep r v z → OnChain ep r .confirmed v z b .full

variable (ep V)

/-- **An honest proposal gets included**, on every run without a forged signature or a hash
collision, with the stock quorum. -/
def ProposalIncluded : Prop := (∀ gp, ep.quorum gp = .stock gp.n gp.hn) →
  ∀ r : (epbsSystem ep V).Run, (epbsSystem ep V).Valid r → ¬ r.2.HashCollision →
    ∀ i b, Proposed ep r i b → ReadyRead ep r (r.2.key b.proposer) (4 * r.1.ΔAC * b.slot) →
      r.2.point.HonestAt (r.2.key b.proposer) (4 * r.1.ΔAC * b.slot + r.1.ΔAC) → Included r b

/-- **Whatever the payload committee does**, today's ePBS keeps its certified guarantees, honest
proposals get included, and what a node knows about payments changes nothing that it does for the
chain. -/
def NotUpToCommittee : Prop :=
  EpbsCorrect ∧ ProposalIncluded ep V ∧ PaymentNonInterference ep

end Consensus.Layers.Slots.EpbsRun
end

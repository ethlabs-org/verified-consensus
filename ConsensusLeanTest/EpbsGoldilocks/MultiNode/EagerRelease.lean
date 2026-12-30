module
public import ConsensusLeanTest.EpbsGoldilocks.MultiNode.Frames

public section

/-! # An eager builder releases for the block that reserved its bid, and for no other

Kind (r), on one node's `Family.release` (`spec.tex`, Builder and payment). Builder `k1` is eager
(`ep2`). It has offered the bid `eagerBid` for slot `1` and reserved it for root `1`; it holds no
HEAD vote.

* `eager_releases_reserved_root`: it holds blocks `2` and `1`, which both take the bid, block `2`
  newest. It releases for block `1`, without a vote.
* `eager_keeps_payload_from_second_root`: it holds block `2` alone, and releases nothing. -/

namespace Consensus.EpbsGoldilocks.MultiNode

open Goldilocks

/-- The bid of builder `k1` for slot `1`. -/
def eagerBid : Bid pub2.n := ⟨1, k1, 7, 1⟩

/-- The slot-1 block of proposer `k0` with root `r` that takes the bid. -/
noncomputable def bidBlk (r : Nat) : Blk :=
  {Gen with
    root := r, parent := some 0, slot := 1, proposer := k0,
    acPayload := {Gen.acPayload with bid := eagerBid}}

/-- Builder `k1` at the start of slot `1`, holding the blocks of the roots `rs`, newest first. -/
noncomputable def eagerNode (rs : List Nat) : Family.Local ep2 pub2 :=
  let L := Family.init ep2 pub2 k1 (fun _ => false)
  {L with
    time := 4
    offered := [(eagerBid, 7)]
    reservations := [(eagerBid, 1)]
    node := {L.node with ac := {L.node.ac with blocks := rs.map fun r => (bidBlk r, 4)}}}

/-- The builder releases for the block that reserved the bid, although a newer one takes it too. -/
theorem eager_releases_reserved_root :
    (Family.release (eagerNode [2, 1])).outbox =
      [(.data (.ac (.envelope ⟨k1, 1, 1, 7⟩)), [])] := by
  rfl

/-- The builder does not release for a block that takes the bid but did not reserve it. -/
theorem eager_keeps_payload_from_second_root :
    (Family.release (eagerNode [2])).outbox = [] := by
  rfl

end Consensus.EpbsGoldilocks.MultiNode

end

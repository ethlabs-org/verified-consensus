module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Inclusion

public section

/-! # A payload that the honest payload committee votes for

`PayloadVoted r b` joins the two halves of the argument that the payload of an honest, self-building
proposer is included: what happens in the slot of `b` ends in it, and what the voters of the next
slot do starts from it.

A node *sends* a message at an event when `SendOrAdmitAt` holds there: a call of the event emits the
message, or the node first holds it after that call. -/

namespace Consensus.EpbsGoldilocks

/-- The YES ballot of seat `k` for the payload of `b`. -/
abbrev yesBallot {n : Nat} (b : Beacon n) (k : Fin n) : PtcVote n :=
  ⟨k, b.slot, ⟨b.root, b.acPayload.bid.digest, true⟩⟩

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **The payload of `b` came out with the block, and every ready member of the payload committee
votes YES for it.** It bounds no other member, so it gives no YES majority by itself. -/
structure PayloadVoted (r : (epbsSystem ep V).Run) (b : Beacon (Fintype.card V)) : Prop where
  /-- The proposer sends an envelope that binds `b` by the start of the slot. -/
  released : ∃ i P, P.Binds b id ∧ SendOrAdmitAt r (r.2.key b.proposer) i (.envelope P) ∧
    evtTime r i ≤ 4 * r.1.ΔAC * b.slot
  /-- Every committee member that is ready two delays into the slot sends its YES ballot then. -/
  sent : ∀ k ∈ r.2.sel (.ptc b.slot),
    ReadyRead ep r (r.2.key k) (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) →
    ∃ i, SendOrAdmitAt r (r.2.key k) i (.ptc (yesBallot b k)) ∧
      evtTime r i = 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC

end Consensus.EpbsGoldilocks

end

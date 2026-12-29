module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Continuation
public import ConsensusLeanLayers.Slots.EpbsIncluded
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier

@[expose] public section

/-! # What both committees do in the slot of an honest proposer in today's ePBS

In the slot of an honest, ready proposer every ready member of the voting committee votes for its
block. If the payload is out within a delay, every ready member of the payload committee votes YES
for it, whoever built it. A proposer that builds its own payload has it out in time. And if the
payload committee is good too, every ready user has the payload on its chain ten delays after the
slot starts.

Not certified. `HonestSlots` is proved in `EpbsHonestSlotProof`. -/

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] (r : (epbsSystem ep V).Run)

/-- **What the two committees of the slot of block `b` do.** Both vote two delays into the slot at
the latest. -/
structure CommitteesVote (b : Beacon (Fintype.card V)) : Prop where
  /-- A member that is ready two delays into the slot, and honest 5 delays later or at the end of
  the run, votes for the block, and for nothing else. -/
  block : let t : Time := 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC
    t ≤ r.2.horizon → ∀ k ∈ r.2.sel (.c1 b.slot),
      r.2.point.Ready (delays r.2 (epbsAdvert ep).params.catchUp) (r.2.key k) t →
        r.2.point.HonestAt (r.2.key k) (r.2.point.lookAhead (5 * r.1.ΔAC) t) →
          (∃ i, SendOrAdmitAt r (r.2.key k) i (.head ⟨k, b.slot, ⟨b.root, .pending⟩⟩)) ∧
            ∀ a i, a.signer = k → a.slot = b.slot → EmittedAt r a i →
              a.target = ⟨b.root, .pending⟩
  /-- A member of the payload committee that is ready two delays into the slot sends its YES then,
  if the payload is out in time. -/
  payload : PayloadOut r.2 b → ∀ k ∈ r.2.sel (.ptc b.slot),
    ReadyRead ep r (r.2.key k) (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) →
      ∃ i, SendOrAdmitAt r (r.2.key k) i
          (.ptc ⟨k, b.slot, ⟨b.root, b.acPayload.bid.digest, true⟩⟩) ∧
        evtTime r i = 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC
  /-- The payload of a proposer that builds it itself is out in time. -/
  own : b.acPayload.bid.builder = b.proposer → PayloadOut r.2 b
  /-- A payload that is out in time in a slot with a good payload committee is on the confirmed
  chain of every ready user from ten delays after the start of the slot on. -/
  confirmed : PayloadOut r.2 b → PayloadCommittee r.2 b.slot →
    ∀ z ≥ 4 * r.1.ΔAC * b.slot + 10 * r.1.ΔAC, ∀ v, ReadyRead ep r v z →
      OnChain ep r .confirmed v z b .full

variable (ep V)

/-- **Both committees vote for an honest proposal**, on every run without a forged signature or a
hash collision, with the stock quorum: in a sleepy run, in a healthy run from the heal point on, and
if a healed run goes on while honest nodes fall asleep. -/
def HonestSlots : Prop := (∀ gp, ep.quorum gp = .stock gp.n gp.hn) →
  ∀ r : (epbsSystem ep V).Run, (epbsSystem ep V).Valid r → ¬ r.2.HashCollision →
    ∀ i b, Proposed ep r i b → ReadyRead ep r (r.2.key b.proposer) (4 * r.1.ΔAC * b.slot) →
      r.2.point.HonestAt (r.2.key b.proposer) (4 * r.1.ΔAC * b.slot + r.1.ΔAC) →
        (Sleepy (epbsAdvert ep) r.2 ∨ HealedBy r (4 * r.1.ΔAC * b.slot) ∨
          (ep.fgSlots ≤ ep.timeout ∧ 6 ≤ ep.timeout) ∧ ∃ (gst T : Time) (X : (epbsAdvert ep).Idx),
            Handover (epbsAdvert ep) r.2 gst T ∧ T ≤ r.2.horizon ∧
              healFrom (epbsAdvert ep) r.2 .available X gst ≤ T ∧
                healFrom (epbsAdvert ep) r.2 .available X gst ≤ 4 * r.1.ΔAC * b.slot ∧
                  LedOn (epbsLeaders ep) (epbsAdvert ep) r.2 .available X
                    (readyFrom (epbsAdvert ep) r.2 gst)
                    (healFrom (epbsAdvert ep) r.2 .available X gst)) →
          CommitteesVote r b

end Consensus.Layers.Slots.EpbsRun
end

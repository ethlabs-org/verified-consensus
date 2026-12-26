module
public import ConsensusLeanTest.Layers.Chain.Glue
public import ConsensusLeanTest.Layers.Epbs.Obligations
public import ConsensusLeanTest.Layers.Paper.Obligations

public section

/-! # The obligations give the claims under ePBS

The chain, counting by number and slow locks are used as they are. -/

namespace Consensus.Layers.Epbs

open Chain Paper

theorem claims (h : ChainWorks) (hn : NumbersCount) (hl : SlowLocks) (hf : SlowFair)
    (hp : PayloadBallot) (hi : PayloadsGetIn) (V B : Type) [Finite V] [PartialOrder B] [OrderBot B]
    (onPayload : B → Prop) (k : Nat) : Claims V B onPayload k := by
  intro has r hr
  obtain ⟨l1, l2, l3⟩ := hl V (Place onPayload) k
  obtain ⟨m1, m2⟩ := still (slowLocks (V := V) (B := Place onPayload) k)
  obtain ⟨b1, b2⟩ := hp V B onPayload has
  have c := h.counting V _ _ r (hn V) hr
  obtain ⟨q, p, -⟩ := h.reads V _ _ r rfl c hr
  have l := h.holding V _ (byMajority fun _ A => A.ncard) { writes := slowLocks k }
    (payloadBallot has) r k hr.tree l1 m1
  have hS := fun g => (h.recovery V _ _ r k q p c l.resting (l.rooted l2) b1 hr g).1
  exact ⟨hS, (h.through le_rfl (hn V) l1 m1 (hf V _ _ r k q c hr) l3 (m2 r _) b1 hr).1,
    fun hs => (h.again (hn V) l1 m1 l2 b1 (fun s => b2 s (hs s)) hr).2,
    hi V B onPayload k has r q p hr c l.resting (l.rooted l2)⟩

end Consensus.Layers.Epbs
end

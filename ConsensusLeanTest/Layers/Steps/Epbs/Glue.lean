module
public import ConsensusLeanTest.Layers.Steps.Chain.Glue
public import ConsensusLeanTest.Layers.Steps.Epbs.Obligations
public import ConsensusLeanTest.Layers.Steps.Paper.Obligations

public section

/-! # The obligations give the claims under ePBS

The chain, counting by number and slow locks are used as they are. -/

namespace Consensus.Layers.Steps.Epbs

open Chain Paper

theorem claims (h : ChainWorks) (hn : NumbersCount) (hl : SlowLocks) (hB : SlowLocksBacked)
    (hp : PayloadBallot) (hi : PayloadsGetIn) (V B : Type) [Finite V] [PartialOrder B] [OrderBot B]
    (onPayload : B → Prop) (k : Nat) : Claims V B onPayload k := by
  intro has r hr
  obtain ⟨l1, l2, l3⟩ := hl V _ k hr.tree
  obtain ⟨b1, b2⟩ := hp V B onPayload has
  have hc := h.counting V _ _ r (hn V) hr
  have hS := fun g => (h.recovery V _ _ r k hc l1 l2 b1 hr g).1
  exact ⟨hS, h.through le_rfl (hn V) l1 l3 (hB V _ _ r k rfl hr hc) b1 hr,
    fun hs => (h.again (hn V) l1 l2 b1 (fun s => b2 s (hs s)) hr).2,
    hi V B onPayload k has r hr hc hS⟩

end Consensus.Layers.Steps.Epbs
end

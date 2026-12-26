module
public import ConsensusLeanTest.Layers.Chain.Glue
public import ConsensusLeanTest.Layers.Paper.Obligations
public import ConsensusLeanTest.Layers.Walk.Obligations

public section

/-! # The obligations give the claims with the walk -/

namespace Consensus.Layers.Walk

open Chain Paper

theorem claims (h : ChainWorks) (hn : NumbersCount) (hl : SlowLocks) (hf : SlowFair)
    (ho : OneProposal) (hW : WalkReads) (hE : WalkHeads) {V B : Type} [Finite V] [PartialOrder B]
    [OrderBot B] {k : Nat} : Claims V B k := by
  intro rank known r P hi hk hr
  obtain ⟨l1, l2, l3⟩ := hl V B k
  obtain ⟨m1, m2⟩ := still (slowLocks (V := V) (B := B) k)
  obtain ⟨b1, b2⟩ := ho V B
  obtain ⟨q, p, a⟩ := hW V B _ rank known _ _ r (hn V) hk hr
  have c := h.counting V B P r (hn V) hr
  have l := h.holding V B (byWalk (fun _ A => A.ncard) rank known) _ oneProposal r k hr.tree l1 m1
  have s := h.recovery V B P r k q p c l.resting (l.rooted l2) b1 hr
  exact {
    heads := hE V B _ rank known _ _ r hi hk l.together l.resting
    safe := fun g _ => (s g).1
    live := fun g _ s' p Q h3 h4 h5 _ => (s g).2 s' p Q h3 h4 h5 (b2 _) (a s')
    survives := fun _ => h.outage V B P r k k le_rfl q c (l.steady k (hf V B P r k q c hr))
      (l.covered k k l3 (m2 r P)) b1 hr }

end Consensus.Layers.Walk
end

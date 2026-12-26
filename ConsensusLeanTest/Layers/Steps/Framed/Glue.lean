module
public import ConsensusLeanTest.Layers.Steps.Chain.Glue
public import ConsensusLeanTest.Layers.Steps.Finality.Glue
public import ConsensusLeanTest.Layers.Steps.Framed.Obligations

public section

/-! # The obligations give the claims when the chain and finality limit each other -/

namespace Consensus.Layers.Steps.Framed

open Chain Finality

theorem claims (h : ChainWorks) (hn : Paper.NumbersCount) (ho : Paper.OneProposal)
    (hL : LocksStay) (hF : FinalIsLock) (hH : FramedHeads) (hC : FramedChooses) (hA : FramedAgree)
    (hK : FramedLocks) {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k : Nat} :
    Claims V B k := by
  intro r f has Φ honest H hq P hU
  have hr := H.chain
  have c := h.counting V B _ r (hn V) hr
  have u := hC V B _ k Φ _ r (hn V) hU
  obtain ⟨l1, l2, l3⟩ := hK V B _ k Φ _ r hr (hF V B k r f has Φ honest H hq)
  obtain ⟨b1, b2⟩ := ho V B
  obtain ⟨s1, s2⟩ := h.start V B _ r k c u l1 b1 hr
  have o := h.outage V B _ r k k c u l1 (l3 hU) (l2 c u) b1 hr
  refine ⟨hH V B _ k Φ _ r (hn V) hr.tree (fun v s => ((H.frames v s).allowed _).2 (Or.inl rfl))
    (fun v s C hX => (((H.frames v s).allowed C).1 hX).elim (fun h => h.ge) (·.1)), s1,
    fun hs s p Q h3 h4 => s2 s p Q h3 h4 (b2 _) (hA V B _ k Φ _ r s c hr (h3.1 s h3.2.1) (hs s)),
    o, fun m e v s C O hm hX => ?_⟩
  refine stays H.finality H.fromLocks (fun T S hS => ?_) fun x t X hX' =>
    hL V B _ r k k c u l1 (l2 c u) b1 o hr m e v s C O hm hX x t X (Or.inr hX')
  by_contra hne
  have := Set.ncard_le_ncard (s := S) (t := honestᶜ) (fun x hx hh => hne ⟨x, hx, hh⟩)
    (Set.toFinite _)
  unfold twoThirds at hS
  omega

end Consensus.Layers.Steps.Framed
end

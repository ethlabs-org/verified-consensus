module
public import ConsensusLeanTest.Layers.Combined.NodeToday
public import ConsensusLeanTest.Layers.Combined.NodeTodayObligations
public import ConsensusLeanTest.Layers.Combined.TodayLocksGlue
public import ConsensusLeanTest.Layers.Node.Glue
public import ConsensusLeanTest.Layers.Weights.Obligations

public section

/-! # The claims carry down to nodes with today's locks -/

namespace Consensus.Layers.NodeToday

open Chain Node Paper FastLocks GiveUp Weights

theorem claims (h : NodesWork) (hc : ChainWorks) (f : FastWorks) (hK : LocksKept)
    (hR : TodayRecent) (hM : GivingUpMovable) (ha : AddsUpWithin) (hn : WeightsCount)
    (hl : SlowLocks) (hF : SlowFair) (hg : GivingUpLowers) (hk : GivingUpKeeps) (ho : OneProposal)
    {V B : Type} [Finite V] [PartialOrder B] [OrderBot B]
    (fin : ∀ X : B, ({Y | Y ≤ X} : Set B).Finite) {k c : Nat} : Claims V B k c := by
  intro w committee P some r hr
  have s := (Today.locks_laws (B := B) hc f ha hl hF hg hk _ committee k c (hn V w)).1
  obtain ⟨h1, h2⟩ := h.down (hn V w) (ho V B).1
    (hK V B k _ _ s (hR V B _ committee k c) (hM V B _ committee (hn V w) some)) fin hr
  exact h2.guarantees (f.claims hc hl hF (hn V w) (fun j H => ha B k c j H) (ho V B).1 (ho V B).2 _
    (hg V B _ _ _) (fun few h' => hk V B _ _ _ committee (hn V w) h' few) h1)

end Consensus.Layers.NodeToday
end

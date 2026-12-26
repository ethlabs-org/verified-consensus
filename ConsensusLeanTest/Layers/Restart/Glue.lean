module
public import ConsensusLeanTest.Layers.Paper.Glue
public import ConsensusLeanTest.Layers.Restart.Level
public import ConsensusLeanTest.Layers.Restart.Obligations

public section

/-! # The claims of the paper level carry down to nodes that restart -/

namespace Consensus.Layers.Restart

open Chain

theorem claims (h : RestartsFollow) (hK : SlowKept) (V B : Type) [SemilatticeInf B] [OrderBot B]
    (k : Nat) (paper : Paper.Claims V B k) : Claims V B k := by
  intro r hr
  obtain ⟨h1, h2⟩ := h V B _ { writes := slowLocks k } r (hK V B k) hr
  obtain ⟨-, a, b, c⟩ := paper _ h1
  exact ⟨fun g => h2.safe (a g), fun g => h2.live (b g), h2.survives c⟩

end Consensus.Layers.Restart
end

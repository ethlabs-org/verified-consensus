module
public import ConsensusLeanTest.Layers.Paper.Glue
public import ConsensusLeanTest.Layers.Restart.Level
public import ConsensusLeanTest.Layers.Restart.Obligations

public section

/-! # The claims of the paper level carry down to nodes that restart -/

namespace Consensus.Layers.Restart

open Chain

theorem claims (h : RestartsFollow) (hK : SlowKept) (V B : Type) [SemilatticeInf B] [OrderBot B]
    (k : Nat) (paper : Paper.CoreClaims V B k) : Claims V B k := by
  intro r hr
  obtain ⟨h1, h2⟩ := h V B _ { writes := slowLocks k } r (hK V B k) hr
  exact h2.guarantees (paper _ h1)

end Consensus.Layers.Restart
end

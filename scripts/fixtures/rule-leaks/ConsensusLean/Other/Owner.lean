import ConsensusLean.Other.Spec

theorem Other.record_step (x : Nat) : Other.record x = x + 1 := by
  unfold Other.record
  rfl

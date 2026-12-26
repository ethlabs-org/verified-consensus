module
public import ConsensusLeanTest.Layers.BlankSlate.Levels.D2Obligations
public import ConsensusLeanTest.Layers.BlankSlate.Carry.Glue

public section

/-! # D2: the obligations are enough

The glue of the carrying family, used as it is. -/

namespace Consensus.Slate.D2

open Consensus.Slate.Voting Consensus.Slate.Carry

variable {V B : Type} [PartialOrder B] [OrderBot B] {first : B → B → Prop} {k : Nat} {r : Run V B}

/-- **Locks rest on results**: proved, since the locks are those of G1. -/
theorem rested (h : Follows first k r) : LockLaws k (sys k r) where
  held v s X hX := by
    obtain ⟨j, h1, h2, hw⟩ := (h.locks v s X).1 hX
    exact ⟨j, h1, h2, ⟨slow k, List.mem_singleton.mpr rfl, hw⟩, hw.2 j (by omega) le_rfl⟩

theorem safe (h1 : Stepped V B first k) (h3 : Lasting V B first k) : Safe V B first k :=
  fun r h _ => safeAt (h1 r h) (rested h) fun _ => h3 r h

theorem live (h1 : Stepped V B first k) (h3 : Lasting V B first k) (h5 : Led V B first k) :
    Live V B first k := fun r h _ => liveAt (h1 r h) (rested h) (fun _ => h3 r h) (h5 r h)

theorem survives (h1 : Stepped V B first k) (h4 : Outaged V B first k) : Survives V B first k :=
  fun r h => Carry.survives (h1 r h) (rested h) (h4 r h)

end Consensus.Slate.D2

end

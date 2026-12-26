module
public import ConsensusLeanTest.Layers.Slots.TodayRunFinal

@[expose] public section

/-! # What today's engine guarantees on every run: the statement

Three guarantees of the certified `AlwaysRun`, in its words. They ask nothing of the network, of who
is awake or of how many are faulty. The proof is in `TodayRunAlwaysProof`.

**Narrower than the certified statement:** `Clean` leaves out runs with a forged signature or a hash
collision, and a committee of one member with optimistic confirmation on. The certified guarantees
hold with forged signatures too.

The other three (`noRepeats`, `noneInvented` and `nonFraming`) are about messages and keys, of which
the levels say nothing (`layers/CERTIFIED.md`). -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}

/-- **What holds in every clean run**, whatever the network does and whoever is faulty. -/
structure EngineAlways (rho : Run (compiled (goldilocks S)) E) : Prop where
  /-- The final ledger is a prefix of the stable one, and that of the available one. -/
  nested : ∀ c₁ c₂ g₁ g₂, c₁.rank < c₂.rank → schema.output c₁ = some g₁ →
    schema.output c₂ = some g₂ → (reads rho).Nested g₁ g₂
  /-- An honest node takes nothing back from its final ledger. -/
  finalMonotone : ∀ g, schema.output .final = some g → (reads rho).Monotone g 0
  /-- If two final ledgers conflict, what the two readers have seen convicts a third of the
  validators. -/
  finalAccountable : ∀ g, schema.output .final = some g → Accountable (1 / 3) rho g

end Consensus.Layers.Slots.TodayRun
end

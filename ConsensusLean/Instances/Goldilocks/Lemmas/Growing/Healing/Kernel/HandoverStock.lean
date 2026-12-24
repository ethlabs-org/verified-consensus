module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.HandoverCore
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Frontier.Seed
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ResetSource

public section

/-! # The stock reset record supplies hand-over geometry -/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams Payload)

/-- Forget the stock reset-premises record, retaining the continuation's actual fields. -/
theorem handoverCore_stock {sp : ACParams} {tr : GoldilocksTrace sp}
    {H : Time → Set (Fin sp.n)} {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {g T : Time} {r σ : Nat}
    {cm : Time → Finset (Fin sp.n)}
    (seed : Compose.Growing.HandoverCore tr H proposer dg g T r σ (cm := cm)) :
    HandoverCore tr H g T r σ := by
  obtain ⟨a, hp, hr⟩ := seed.reset
  exact ⟨⟨a, hp.cutZ_lt_reset_at, hr⟩, hp.awake, seed.catchRun, seed.timing,
    seed.frontier, seed.rows, seed.seedHeld⟩

end Consensus.Goldilocks.Compose.Growing.SleepyKernel
end

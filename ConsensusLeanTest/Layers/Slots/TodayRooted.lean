module
public import ConsensusLeanTest.Layers.Slots.TodayRun
public import ConsensusLeanTest.Layers.Slots.TodayBlocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.NoColl
import ConsensusLean.ProtocolBlocks.Lemmas.Growing.Compose.Trees
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

public section

/-! # The root of a node in the world and in the run of nodes

`Slots/World` asks whether a block extends the root of a node (`Today.rooted`), and the run of nodes
(`TodayRun`) compares names. `rooted_of_below`: what lies above the root by name extends it. So what
a good slot of the world says about blocks holds for all blocks above the root. -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

/-- **A block above the root of a node extends this root.** -/
theorem rooted_of_below (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision) {v : V} {t : Time}
    (ht : 0 ≤ t) (hvt : rho.point.HonestAt v t) {b : Nat}
    (h : Below S rho hn ⟨(Today.stateAt S rho v t hn).node.fg.F.root⟩ ⟨b⟩) :
    b ∈ Today.rooted S rho v t := by
  intro hn' B hB hb
  have hs := hv.toStructuralValid
  have hrun := simTraceAt_goldilocksRun S rho hn hv
  have hU : Coherent (Today.blocks S rho hn) := by
    rw [blocks_eq S rho hn hv]
    exact Compose.Growing.honest_blocks_coherent_local hrun.toLocalRun
      (noCollRun_simTraceAt S rho hn hs hc)
  have facts : ∀ (u : V) (t' : Time), 0 ≤ t' → rho.point.HonestAt u t' →
      (Today.stateAt S rho u t' hn).node.fg.Reachable
        (goldilocksNode (S.params (pubOf E) hn)).genesisPayload := by
    intro u t' ht' hu
    have hI : (reads rho).endCut t' ≤ rho.events.length := Nat.findGreatest_le _
    rw [today_stateAt, simTraceAt_state_all S rho hn hs u _ hI,
      ← Trace.upTo_state _ _ fun k hk =>
        (time_le_of_lt_cutMap S rho hn hs hI hk).trans (cutTime_endCut_le S rho ht')]
    exact Compose.fg_reachable (hrun.upTo ht').toLocalRun (mem_honest S rho hu) _
  have hF : (Today.stateAt S rho v t hn).node.fg.F ∈ Today.blocks S rho hn :=
    ⟨v, t, ht, hvt, (Store.cache_invariants _ _ _ _ (facts v t ht hvt)).1⟩
  rcases h with h | h | ⟨A, B', ⟨hA, hAr⟩, ⟨hB', hBr⟩, hAB⟩
  · obtain rfl := hU.1 hF hB ((Name.mk.inj h).trans hb.symm)
    exact Relation.ReflTransGen.refl
  · obtain ⟨u, t', ht', hu, hBt⟩ := hB
    have hT := Store.accepted_tree _ _ _ _ (facts u t' ht' hu)
    have hg : (Today.stateAt S rho v t hn).node.fg.F = _ :=
      hU.1 hF ⟨u, t', ht', hu, hT.2.2.1⟩ h
    rw [hg]
    exact Anc.mono (fun X hX => ⟨u, t', ht', hu, hX⟩) (hT.2.2.2 B hBt)
  · change _ ∈ (simTraceAt S rho hn).HonestBlocksAt _ at hA hB'
    change Goldilocks.Anc ((simTraceAt S rho hn).HonestBlocksAt _) _ _ at hAB
    rw [← blocks_eq S rho hn hv] at hA hB' hAB
    obtain rfl := hU.1 hA hF hAr
    obtain rfl := hU.1 hB' hB (hBr.trans hb.symm)
    exact hAB

end Consensus.Layers.Slots.TodayRun
end

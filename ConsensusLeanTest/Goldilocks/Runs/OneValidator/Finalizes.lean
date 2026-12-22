module
public import ConsensusLeanTest.Goldilocks.Regimes.Sleepy
public import ConsensusLean.Instances.Goldilocks.Statements.Obligations
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.CacheAcceptance
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.SignGap
@[expose] public section

/-! # A healthy Goldilocks run that finalizes a block

(a) `tickRun_finalizes`: the one-validator tick run (`Runs/OneValidator/Premises`) is a healthy
`GoldilocksRun`, and accepting its slot-`4` block at time `16` finalizes a non-genesis block, block
`2` or `3`. (a) `sp1_eq_params`, `assumptions_one`: its parameters are those of the setup
`setupOne` (`k = c = 2`, `δ_t = 6`, population voting) at one validator and `ΔAC = ΔFG = 1`, and
that setup meets the headline's `ContractAssumptions`.

Scope: a run of the node with one validator, no faults and no deliveries, not a run of the
engine. Open: an explicit engine run, of the compiled system the headline is about, that finalizes
a block. The headline gives such a run only by existence. -/

namespace Consensus.Goldilocks.Witness.One

open AC AsChainShape

/-- The setup of the run: `k = c = 2`, `δ_t = 6`, population voting. -/
def setupOne : Setup where
  genesisRoot := 0
  δt := 6
  k := 2
  two_le_k := le_rfl
  c := 2
  two_le_c := le_rfl
  vote := stock

/-- (a) The run's parameters are `setupOne`'s at one validator and unit delays. -/
theorem sp1_eq_params : setupOne.params ⟨1, 1, one_pos, 1, one_pos⟩ le_rfl = sp1 := by
  have h : (fun s : Nat => 4 * (1 : Time) * (s : Time)) = fun s : Nat => 4 * (s : Time) := by
    funext s; ring
  simp only [Setup.params, setupOne, sp1, P1, h]
  rfl

/-- (a) `setupOne` meets the headline's assumptions, with `fgSlots = 2` and no signing or release
gap. -/
theorem assumptions_one : Nonempty (ContractAssumptions setupOne) := ⟨{
  fgSlots := 2
  two_le_fgSlots := le_rfl
  sign_liveness := fun pub y t ht => by
    obtain ⟨t', h1, h2, h3, -⟩ := signGapAt_true (setupOne.params pub y.pos).toParams 0 y t ht
    exact ⟨t', h1, h2, h3, rfl⟩
  release_liveness := fun _ _ t _ => ⟨t, le_rfl, by simp, rfl⟩
  timeout := by decide }⟩

/-- (a) **A healthy run finalizes**: `v0` accepts block `4` at time `16`, and its finalized block is
then block `2` or `3`, not genesis. -/
theorem tickRun_finalizes :
    GoldilocksRun (sp := sp1) (fun _ => v0) dg1 Set.univ (tickRun N1 dg1) ∧
    (tickRun N1 dg1).HealthyRun Set.univ 1 0 ∧ (tickRun N1 dg1).time 130 = 16 ∧
    (tickRun N1 dg1).AcceptAt v0 130 (blk 4) ∧
    ∃ f, 2 ≤ f ∧ f ≤ 3 ∧ (tickRun N1 dg1).finalizedAt v0 131 = blk f ∧
      (blk f).root ≠ sp1.toParams.genesisRoot := by
  have hacc : (tickRun N1 dg1).AcceptAt v0 130 (blk 4) := by
    obtain ⟨fg', e, -, -, hc, -⟩ := tickCuts_A 3
    refine ⟨rfl, ?_⟩
    rw [tickRun_label]
    change (tickCuts N1 dg1 (4 * (3 + 1)))[2]? = _
    rw [hc]; rfl
  have hg : FGGood ((tickRun N1 dg1).state v0 131).fg 4 := by
    have h := state_fgGood 131
    rwa [show stTip 131 = 4 by simp [stTip, tip]] at h
  have hF := Healing.Growing.cache_acceptance sp1 (fun _ => v0) dg1 (fun _ => Set.univ)
    (tickRun N1 dg1) _ tickRun_growingRun (dg1_noColl _) v0 130 (blk 4) (Set.mem_univ _)
    (by simp) hacc (blk 2)
  rw [← (tickRun N1 dg1).state_succ_of_call hacc] at hF
  have hF := hF ((mem_tree_iff hg.blocks).2 ⟨2, by decide, rfl⟩) (hg.sigma 4 le_rfl).F.symm
  obtain ⟨f, hf, hfe⟩ := hg.F
  rw [hfe] at hF
  have hon : OnChain ((tickRun N1 dg1).state v0 131).fg.tree := fun B hB => by
    obtain ⟨m, -, h⟩ := (mem_tree_iff hg.blocks).1 hB; exact ⟨m, h⟩
  obtain ⟨a, ha, he, -⟩ := anc_blk_inv hon hF
  have h2 : 2 = a := blk_inj he
  refine ⟨tickRun_goldilocksRun, tickRun_healthy 0, by rfl, hacc, f, by omega, hf, hfe,
    fun h => ?_⟩
  have : f = 0 := blk_root_inj (m' := 0) h
  omega

end Consensus.Goldilocks.Witness.One

end

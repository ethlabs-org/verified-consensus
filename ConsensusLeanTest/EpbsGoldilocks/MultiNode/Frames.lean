module
public import ConsensusLeanTest.EpbsGoldilocks.MultiNode.Run
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Transition

@[expose] public section

/-! # Two validators: FG stores

A node's FG store is the initial one until it accepts the slot-1 block `B` (`onBlock_init`), and
then holds genesis and `B` with genesis finalized (`Store1`). `blk it` is the beacon of an item
proposed by key `k0`. -/

namespace Consensus.EpbsGoldilocks.MultiNode

open Goldilocks

/-- The node's blocks. -/
noncomputable abbrev Blk := NodeBlock sp2.toParams (Header sp2.n)

/-- Genesis. -/
noncomputable abbrev Gen : Blk := sp2.toParams.genesisBlock ac2.genesisPayload

noncomputable abbrev st0 : Store sp2.toParams (Header sp2.n) := Store.init ac2.genesisPayload

theorem st0_blocks (r : Nat) : st0.blocks r = if r = 0 then some Gen else none := rfl

theorem mem_tree_st0 {C : Blk} : C ∈ st0.tree ↔ C = Gen := by
  change st0.blocks C.root = some C ↔ _
  rw [st0_blocks]
  split_ifs with h
  · simp only [Option.some.injEq]; exact eq_comm
  · simp only [false_iff]; rintro rfl; exact h rfl

/-- The blocks of a store that holds genesis and `B`. -/
noncomputable def blocks1 (B : Blk) : Nat → Option (Blk) :=
  Function.update st0.blocks B.root (some B)

/-- A store with genesis finalized, holding genesis and `B` (other fields free). -/
def Store1 (B : Blk) (st : Store sp2.toParams (Header sp2.n)) : Prop :=
  st.blocks = blocks1 B ∧ st.F = Gen

section Block

variable {B : Blk} (hr : B.root ≠ 0) (hp : B.parent = some 0) (hs : B.slot = 1)
  (hf : B.fgPayload = [])
include hr

theorem blocks1_Gen : blocks1 B 0 = some Gen := by
  rw [blocks1, Function.update_of_ne (Ne.symm hr)]; rfl

include hp hs hf in
/-- The initial store, whatever its attestation pool, accepts `B`: genesis stays finalized. -/
theorem onBlock_init (as : List (FG.Att sp2.toParams.n)) :
    ∃ st, ({st0 with atts := as} : Store sp2.toParams (Header sp2.n)).onBlock B = some st ∧
      Store1 B st := by
  classical
  unfold Store.onBlock
  rw [hp]
  dsimp only
  have hnone : st0.blocks B.root = none := by rw [st0_blocks, ite_eq_right_iff.2 (absurd · hr)]
  have hanc : Goldilocks.Anc (insert B st0.tree) st0.F B :=
    Relation.ReflTransGen.single ⟨Set.mem_insert_of_mem _ (mem_tree_st0.2 rfl),
      Set.mem_insert _ _, hp⟩
  rw [ite_eq_right_iff.2 (absurd · (by simp [hnone, st0_blocks]; exact hanc))]
  obtain ⟨σ', ht, hJ, hF, hhj⟩ : ∃ σ', sp2.toParams.fg.stateTransition (st0.σ 0) B.fgView =
      some σ' ∧ σ'.J = 0 ∧ σ'.F = 0 ∧ σ'.hj = 0 := by
    have hc : (st0.σ 0).s < (Block.fgView B).slot ∧ ∀ a ∈ (Block.fgView B).atts,
        a.WellFormed ∧ (st0.σ 0).validAtt a := by
      simp [Block.fgView, hs, hf, st0, Store.init, FG.ChainState.init]
    have hq : ¬ (2 * sp2.toParams.n + 2) / 3 ≤ 0 := by decide
    have hg : sp2.toParams.genesisRoot = 0 := rfl
    refine ⟨_, by
      unfold FG.FGParams.stateTransition; split
      · rfl
      · contradiction, ?_⟩
    simp only [Block.fgView, hf, FG.QuorumStep.heightEvents, FG.QuorumStep.finalize,
      FG.QuorumStep.justifies, FG.QuorumStep.timesOut, FG.ChainState.init,
      Goldilocks.Params.fg, st0, Store.init, List.foldl_nil, lt_irrefl, false_and, ↓reduceIte]
    split_ifs with h1 h2
    · exact absurd ((FG.QuorumRule.stock_on (hn := sp2.toParams.hn)).1 h1.1) hq
    · exact absurd ((FG.QuorumRule.stock_on (hn := sp2.toParams.hn)).1 h2.1) hq
    · exact ⟨rfl, rfl, rfl⟩
  rw [ht]
  dsimp only
  refine ⟨_, rfl, ?_⟩
  simp only [Store.addAtts, hf, List.foldl_nil]
  unfold Store.updateFinality
  simp only [hJ, hF, hhj]
  simp only [Function.update_of_ne (Ne.symm hr), st0_blocks, ↓reduceIte, Store.LexLt]
  have hg : sp2.toParams.genesisRoot = 0 := rfl
  have hr' : (0 : Nat) ≠ B.root := Ne.symm hr
  simp [st0, Store.init, Store1, blocks1, hr', hg]

end Block

/-- The beacon of an item proposed by key `k0`, as a node admits it. -/
noncomputable def blk (it : Wire.Item pub2.n) : Blk :=
  it.beacon ep2.genesisRoot (hash2 it) k0

theorem blk_root_ne (it : Wire.Item pub2.n) : (blk it).root ≠ 0 := by
  simp [blk, Wire.Item.beacon, Wire.taggedRoot, ep2]

end Consensus.EpbsGoldilocks.MultiNode

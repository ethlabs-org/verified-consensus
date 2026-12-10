module
public import ConsensusLeanTest.Goldilocks.Run.Conflict
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Handlers
@[expose] public section

/-! # An off-frame block on a run enters `K` and not `Σ.T`

Kind (a) for the dependency store `K` (CONTRIBUTING "Statements"): its off-frame premises are met
on a reachable state of a run, not only assumed. In `conflictRun` (`Goldilocks/Run/Conflict`)
honest node `4` accepts chain A and finalizes its first block, and honest node `5` accepts chain
B and finalizes `blk false 1`. Delivering `blk false 1` to node `4` after its last cut runs the
node's own block handler on its run state, where the block does not extend `Σ.F`
(`off_frame_not_extends`) but its parent (genesis) is kept, the gate names no root and the
transition succeeds:

* `off_frame_onBlock_none`: `fg_on_block` rejects it for `Σ.T`;
* `off_frame_kept_on_run`: the handler's only cut is `fg_on_block(B) = false`, the root was not
  kept before, and the block is kept after: a fresh entry into `K` (the trigger of forwarding,
  `Simulation.Test.off_frame_kept_forwarded`). -/

namespace Consensus.Goldilocks.ConflictRun

open FG

theorem addAtts_keptσ {P : Params} {ACP : Type} (st : Store P ACP) (l : List (Att P.n)) :
    (st.addAtts l).keptσ = st.keptσ := by
  obtain ⟨atts, h⟩ := st.addAtts_eq l; rw [h]

theorem s₃_kept (c : Bool) :
    (s₃ c).kept = Function.update (s₂ c).kept (rt c 3) (some (blk c 3)) := by
  rw [s₃, addAtts_kept]; rfl

/-- Chain A's stores keep the genesis state at the genesis root. -/
theorem s₃_keptσ_genesis : (s₃ true).keptσ 0 = s₀.σ 0 := by
  rw [s₃, addAtts_keptσ]
  simp only [u₃, Function.update_apply, blk, rt, ite_true, show (0 : Nat) ≠ 3 by decide,
    ite_false]
  rw [s₂, addAtts_keptσ]
  simp only [u₂, Function.update_apply, blk, rt, ite_true, show (0 : Nat) ≠ 2 by decide,
    ite_false]
  rw [s₁, addAtts_keptσ]
  simp only [u₁, Function.update_apply, blk, rt, ite_true, show (0 : Nat) ≠ 1 by decide,
    ite_false]
  rfl

theorem s₃_blocks_at (r : Nat) (h : r ≠ 1 ∧ r ≠ 2 ∧ r ≠ 3) :
    (s₃ true).blocks r = s₀.blocks r := by
  rw [s₃_blocks, s₂_blocks, s₁_blocks]
  simp only [Function.update_apply, rt, ite_true, h.1, h.2.1, h.2.2, ite_false]

theorem s₃_kept_at (r : Nat) (h : r ≠ 1 ∧ r ≠ 2 ∧ r ≠ 3) :
    (s₃ true).kept r = s₀.kept r := by
  rw [s₃_kept, s₂_kept, s₁_kept]
  simp only [Function.update_apply, rt, ite_true, h.1, h.2.1, h.2.2, ite_false]

/-- **Off the frame**: chain B's first block does not extend chain A's finalized block. -/
theorem off_frame_not_extends :
    ¬ Goldilocks.Anc (insert (blk false 1) (s₃ true).tree) (s₃ true).F (blk false 1) := by
  rw [F_s₃]
  intro h
  -- Every block reached from chain A's first block has a parent.
  have hpar : ∀ Z, Goldilocks.Anc (insert (blk false 1) (s₃ true).tree) (blk true 1) Z →
      Z.parent ≠ none := by
    intro Z hZ
    induction hZ with
    | refl => simp [blk]
    | tail _ he _ => rw [he.2.2]; simp
  rcases Relation.ReflTransGen.cases_tail h with heq | ⟨Y, hY, he⟩
  · exact absurd (congrArg Block.root heq) (by simp [blk, rt])
  · have hr : Y.root = 0 := by
      have := he.2.2
      simp only [blk, par, ↓reduceIte, Option.some.injEq] at this
      exact this.symm
    rcases he.1 with rfl | hYt
    · simp [blk, rt] at hr
    · have hb : (s₃ true).blocks Y.root = some Y := hYt
      rw [hr, s₃_blocks_at 0 (by decide), s₀_blocks, ite_pos rfl] at hb
      exact hpar Y hY (by rw [← Option.some.inj hb]; rfl)

/-- `fg_on_block` rejects chain B's first block for `Σ.T` at chain A's store. -/
theorem off_frame_onBlock_none : (s₃ true).onBlock (blk false 1) = none := by
  have hpar : (blk false 1).parent = some 0 := rfl
  unfold Store.onBlock
  simp only [hpar]
  exact ite_pos (Or.inr (Or.inr (Or.inl off_frame_not_extends))) _ _

/-- The block passes every test of `K` at chain A's store, and `keep` writes it. -/
theorem off_frame_keep :
    ∃ st', (s₃ true).keep (blk false 1) = some st' ∧
      st'.kept (blk false 1).root = some (blk false 1) := by
  have hknew : (s₃ true).kept (blk false 1).root = none := by
    rw [show (blk false 1).root = 11 from rfl, s₃_kept_at 11 (by decide)]; rfl
  have hkpr : ((s₃ true).kept 0).isSome := by
    rw [s₃_kept_at 0 (by decide)]; rfl
  have hσ : P6.fg.stateTransition ((s₃ true).keptσ 0) (blk false 1).fgView = some (σ₁ false) := by
    rw [s₃_keptσ_genesis]; exact stateTransition₁ false
  obtain ⟨st', hst'⟩ := Option.isSome_iff_exists.mp
    (Store.keep_isSome_of_guards (B := blk false 1) (pr := 0) rfl hknew hkpr
      (by rw [gated_blk]; simp) hσ)
  refine ⟨st', hst', ?_⟩
  obtain ⟨-, -, -, -, -, -, -, rfl⟩ := Store.keep_eq_some hst'
  simp

/-- **A fresh entry into `K` on the run, off the frame.** Node `4`'s state after its last cut of
`conflictRun` has finalized chain A's first block, while honest node `5` finalized chain B's.
Delivering chain B's first block to node `4` at its time `25` runs its block handler on that run
state: the handler's only cut is `fg_on_block(B) = false` (rejected for `Σ.T`), the block's root
is not kept before, and the block is kept after. -/
theorem off_frame_kept_on_run :
    conflictRun.finalizedAt 5 14 = blk false 1 ∧
      (conflictRun.state 4 7).fg.F = blk true 1 ∧
      ¬ Goldilocks.Anc (insert (blk false 1) (conflictRun.state 4 7).fg.tree)
        (conflictRun.state 4 7).fg.F (blk false 1) ∧
      (Node.onBlock 4 (conflictRun.state 4 7) 25 (blk false 1)).2 =
        [.fg (.block (blk false 1) false)] ∧
      (conflictRun.state 4 7).fg.kept (blk false 1).root = none ∧
      (Node.onBlock 4 (conflictRun.state 4 7) 25 (blk false 1)).1.fg.kept (blk false 1).root =
        some (blk false 1) := by
  have hst : conflictRun.state 4 7 = stK true 4 25 3 := by
    rw [state_y, ite_neg (by decide)]
    exact pst_even true 4 25 3
  have hfg : (conflictRun.state 4 7).fg = s₃ true := by rw [hst, stK_fg]; rfl
  obtain ⟨st', hkeep, hkept⟩ := off_frame_keep
  have hnode : Node.onBlock 4 (conflictRun.state 4 7) 25 (blk false 1) =
      ({ conflictRun.state 4 7 with fg := st' }, [.fg (.block (blk false 1) false)]) := by
    unfold Node.onBlock
    rw [hfg, slotOf_25, ite_neg (by simp [blk]), off_frame_onBlock_none]
    simp [hkeep]
  refine ⟨finalized_five, by rw [hfg, F_s₃], by rw [hfg]; exact off_frame_not_extends,
    by rw [hnode], ?_, by rw [hnode]; exact hkept⟩
  rw [hfg, show (blk false 1).root = 11 from rfl, s₃_kept_at 11 (by decide)]
  rfl

end Consensus.Goldilocks.ConflictRun

end

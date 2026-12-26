module
public import ConsensusLeanTest.Layers.Check.TodayRuns
public import ConsensusLeanTest.Layers.Combined.TodayRecovery
import all ConsensusLeanTest.Layers.Check.TodayRuns

public section

/-! # A run in which the chain is renewed after a confirmed block was overturned

Not part of the design and not measured. The tables are read as in `TodayRuns`.

In slots 1 to 3 validators 1 and 2 hear only each other and vote for `x`, and 3 votes for `y`. In
slot 3 the faulty validator 0 gets all three to vote for `y` next. From slot 4 on all slots are
good, and all confirm `y`. In slot 7 the faulty validator proposes `x2`. The chain of `x2` has left
height 2 with the old votes for `x`, so `y` is ruled out, and all confirm `x2`. In slot 8 they hold
locks on `x2`, which is above all old votes. In slot 10 a chain has left height 3 with new votes. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Today
open Chain Finality Framed Tab

namespace Third

inductive Blk | g | x | x2 | x3 | y
  deriving DecidableEq
open Blk
instance : Fintype Blk := ⟨{g, x, x2, x3, y}, fun z => by cases z <;> decide⟩

abbrev le : Blk → Blk → Prop
  | g, _ => True
  | x, z => z = x ∨ z = x2 ∨ z = x3
  | x2, z => z = x2 ∨ z = x3
  | x3, z => z = x3
  | y, z => z = y

instance : DecidableRel le := fun a b => by cases a <;> unfold le <;> infer_instance
instance : PartialOrder Blk where
  le := le
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
instance : DecidableRel (α := Blk) (· ≤ ·) := fun a b => inferInstanceAs (Decidable (le a b))
instance : OrderBot Blk where
  bot := g
  bot_le := by decide

/-- A function on the five blocks. -/
def five (p q r t w : Blk) : Blk → Blk
  | g => p | x => q | x2 => r | x3 => t | y => w

def vote (s : Nat) (v : N4) : Blk :=
  match s with
    | 0 => g
    | 1 => if v = 3 then y else x
    | 2 => if v = 3 then y else x
    | 3 => if v = 3 then y else x
    | 4 => y
    | 5 => y
    | 6 => y
    | 7 => x2
    | 8 => x2
    | 9 => x2
    | 10 => x3
    | 11 => x3
    | 12 => x3
    | _ => x3

def tab : Tab Blk where
  N := 13
  vote := vote
  sees s v u X := match s with
    | 0 => u ≠ 0 ∧ X = g
    | 1 | 2 => if v = 3 then X = y ∧ (u = 3 ∨ u = 0) else X = x ∧ (u = 1 ∨ u = 2)
    | 3 => X = y ∧ (u = 3 ∨ u = 0) ∨ v ≠ 3 ∧ X = x ∧ (if v = 1 then u = 1 else u = 2)
    | s => u ≠ 0 ∧ X = vote s u
  res s v := match s with
    | 0 => g
    | 1 => if v = 3 then y else x
    | 2 => if v = 3 then y else x
    | 3 => y
    | 4 => y
    | 5 => y
    | 6 => y
    | 7 => x2
    | 8 => x2
    | 9 => x2
    | 10 => x3
    | 11 => x3
    | 12 => x3
    | _ => x3
  fast s v := match s with
    | 0 => none
    | 1 => if v = 3 then some y else some x
    | 2 => if v = 3 then some y else some x
    | 3 => some y
    | 4 => some y
    | 5 => some y
    | 6 => some y
    | 7 => some x2
    | 8 => some x2
    | 9 => some x2
    | 10 => some x3
    | 11 => some x3
    | 12 => some x3
    | _ => some x3
  root _ _ := g
  chains s v X := match X with
    | g => true | x => if v = 3 then 8 ≤ s else 2 ≤ s | y => if v = 3 then 2 ≤ s else 7 ≤ s | x2 => 14 ≤ s | x3 => 20 ≤ s
  just s _ := if s < 2 then none else if s < 14 then some (1, g) else if s < 20 then some (2, x) else some (3, x2)
  got s v := match s with
    | 1 => if v = 3 then some (y, g) else some (x, g)
    | 7 => some (x2, x)
    | 10 => some (x3, x2)
    | _ => none
  leads s := s = 10
  give s v X := match s with
    | 0 => five g x x2 x3 y X
    | 1 => if v = 3 then five g g g g y X else five g x x2 x3 g X
    | 2 => if v = 3 then five g g g g y X else five g x x2 x3 g X
    | 3 => five g g g g y X
    | 4 => five g g g g y X
    | 5 => five g g g g y X
    | 6 => five g g g g y X
    | 7 => five g x x2 x3 g X
    | 8 => five g x x2 x3 g X
    | 9 => five g x x2 x3 g X
    | 10 => five g x x2 x3 g X
    | 11 => five g x x2 x3 g X
    | 12 => five g x x2 x3 g X
    | _ => five g x x2 x3 g X
  move s v X := match s with
    | 0 => if v = 3 then five g g g g y X else five g x x x g X
    | 1 => if v = 3 then five g g g g y X else five g x x x g X
    | 2 => if v = 3 then five g g g g y X else five g x x x g X
    | 3 => five g g g g y X
    | 4 => five g g g g y X
    | 5 => five g g g g y X
    | 6 => five g g g g g X
    | 7 => five g x x2 x2 g X
    | 8 => five g x x2 x2 g X
    | 9 => five g x x2 x3 g X
    | 10 => five g x x2 x3 g X
    | 11 => five g x x2 x3 g X
    | 12 => five g x x2 x3 g X
    | _ => five g x x2 x3 g X
  trim s v X := match s with
    | 0 => if v = 3 then five g g g g y X else five g x x x g X
    | 1 => if v = 3 then five g g g g y X else five g x x x g X
    | 2 => if v = 3 then five g g g g y X else five g x x x y X
    | 3 => five g x x x y X
    | 4 => five g x x x y X
    | 5 => five g x x x y X
    | 6 => five g x x2 x2 g X
    | 7 => five g x x2 x2 g X
    | 8 => five g x x2 x2 g X
    | 9 => five g x x2 x3 g X
    | 10 => five g x x2 x3 g X
    | 11 => five g x x2 x3 g X
    | 12 => five g x x2 x3 g X
    | _ => five g x x2 x3 g X
  start s v := match s with
    | 0 => g
    | 1 => g
    | 2 => if v = 3 then y else x
    | 3 => if v = 3 then y else g
    | 4 => y
    | 5 => y
    | 6 => g
    | 7 => g
    | 8 => x2
    | 9 => x2
    | 10 => x2
    | 11 => x3
    | 12 => x3
    | _ => x3
  mid s v := match s with
    | 0 => g
    | 1 => if v = 3 then y else x
    | 2 => if v = 3 then y else x
    | 3 => y
    | 4 => y
    | 5 => y
    | 6 => x
    | 7 => x
    | 8 => x2
    | 9 => x2
    | 10 => x3
    | 11 => x3
    | 12 => x3
    | _ => x3
  head s v := match s with
    | 0 => g
    | 1 => if v = 3 then y else x
    | 2 => if v = 3 then y else x
    | 3 => y
    | 4 => y
    | 5 => y
    | 6 => x
    | 7 => x2
    | 8 => x2
    | 9 => x2
    | 10 => x3
    | 11 => x3
    | 12 => x3
    | _ => x3
  height X := match X with | g => 1 | x => 2 | y => 2 | x2 => 3 | x3 => 4
  final _ := none
  justified X := match X with | g => none | x => some (1, g) | y => some (1, g) | x2 => some (2, x) | x3 => some (3, x2)
  leaving b u h X := b ≠ g ∧ h = 1 ∧ X = g ∨ (b = x2 ∨ b = x3) ∧ h = 2 ∧ X = x ∧ u ≠ 3 ∨ b = x3 ∧ h = 3 ∧ X = x2
  finalizing _ _ _ _ := false
  cast _ h _ := match h with | 1 => 0 | 2 => 3 | _ => 9
  rank X := match X with | g => 0 | x => 1 | x2 => 2 | x3 => 3 | y => 4

theorem checks : tab.Checks where
  fixed := by decide +kernel
  signs := by decide +kernel
  high := by
    intro b u h X hh
    simp only [tab, decide_eq_true_eq] at hh ⊢
    revert hh; cases b <;> rintro (⟨h1, rfl, -⟩ | ⟨h1, rfl, -⟩ | ⟨h1, rfl, -⟩) <;> revert h1 <;> decide
  slots := by decide +kernel
  voted := by decide +kernel
  known := by decide +kernel
  starts := by decide +kernel
  listed := by decide +kernel
  ranks := by decide
  tree := by decide

theorem offend : 3 * {v | tab.record.Offends v}.ncard < Nat.card N4 := by
  have h : {v | tab.record.Offends v} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun v ⟨_, _, _, _, _, _, h1, _⟩ => Bool.false_ne_true h1
  rw [h, Set.ncard_empty]; simp

theorem good {s : Nat} (hs : 4 ≤ s) : tab.run.Good tab.P.toCount s := by
  refine Tab.good checks ?_
  have h : ∀ q ≤ tab.N, 4 ≤ q → tab.GoodAt q (min (q + 1) tab.N) := by decide +kernel
  have := h (tab.ix s) (min_le_right _ _) (by change 4 ≤ min s 13; omega)
  rwa [show min (tab.ix s + 1) tab.N = tab.ix (s + 1) by change min (min s 13 + 1) 13 = min (s + 1) 13; omega] at this

/-- In slot 8 every node holds a lock on `x2`. -/
theorem lock_x2 {u : N4} (hu : u ≠ 0) : ∃ X ∈ tab.P.holds tab.run u 8, x2 ≤ X := by
  rcases (start_ok checks hu 8 (t := 37) rfl).1 with h | ⟨_, ⟨L, hL, rfl⟩, h⟩
  · exact absurd h (by revert u; decide +kernel)
  · refine ⟨L.block, ⟨L, hL, rfl⟩, ?_⟩
    have e : ∀ u : N4, u ≠ 0 → tab.start (tab.ix 8) u = x2 := by decide +kernel
    exact ((e u hu).symm.trans h.symm).le.trans (highestUpTo_le _ _)

theorem renewed : Renewed tab.record tab.K tab.P tab.run {v | v ≠ 0} 2 4 2 8 where
  later := by omega
  good _ h _ := good h
  stayed _ _ _ hv _ _ _ := hv
  fresh := by
    intro v t b hb h X hh u hu hX
    have hX : tab.leaving b u h X = true := hX
    simp only [tab, decide_eq_true_eq] at hX
    obtain ⟨rfl, rfl⟩ : b = x3 ∧ X = x2 := by
      rcases hX with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨h1, -, h2⟩
      · omega
      · omega
      · exact ⟨h1, h2⟩
    have hs : 20 ≤ tab.jx (t / 2) := of_decide_eq_true hb
    have : tab.jx (t / 2) ≤ t / 2 := min_le_left _ _
    exact ⟨34, by omega, by omega, Or.inl ⟨by omega, lock_x2 hu⟩⟩
  raised := let ⟨X, hX, h⟩ := lock_x2 (u := 1) (by decide); ⟨1, X, hX, (by decide : 2 < tab.height x2).trans_le (checks.fixed.2.2.2.2.2.2.1 _ _ h)⟩

end Third

theorem renewalHappens : RenewalHappens := by
  have c := Third.checks
  refine ⟨N4, Third.Blk, inferInstance, inferInstance, inferInstance, 2, 2, com, Third.tab.rank, Third.tab.run, Third.tab.record, Third.tab.justified, Third.tab.K,
    {v | v ≠ 0}, 4, 2, 8, le_rfl, runs c, fun _ => Set.subset_univ _, Third.offend, Third.renewed, fun _ h => Third.good h,
    6, .y, .x2, by omega, by omega, (by decide : ¬ (Third.Blk.y ≤ .x2 ∨ Third.Blk.x2 ≤ .y)), ⟨1, (by decide : (1 : N4) ≠ 0), ?_⟩, ⟨1, (by decide : (1 : N4) ≠ 0)⟩, fun v hv => ?_⟩
  · exact Tab.confirms c (by decide) (by decide +kernel) (by decide +kernel)
  · have h : ∀ v : N4, v ≠ 0 → Third.Blk.x2 ≤ Third.tab.res (Third.tab.ix 7) v ∧ Third.tab.start (Third.tab.ix 7) v ≤ .x2 := by decide +kernel
    exact Tab.confirms c hv (h v hv).1 (h v hv).2

end Consensus.Layers.Today
end

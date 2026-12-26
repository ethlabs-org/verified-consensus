module
public import ConsensusLeanTest.Layers.Check.LongestChain
import Mathlib.Order.Interval.Finset.Nat

public section

/-! # An outage of the longest chain in which a block is lost

Alice and Bob are honest and always awake. The network does not work in the slots `N + 1` and
`N + 2`, and the others have a right to slot `N + 1`.

- In the slots from 1 to `N` Alice makes one chain. The first block has the transaction.
- Slot `N + 1`: Alice makes the next block. The others make one on the same parent, and show it to
  Bob only.
- Slot `N + 2`: Alice's block has not reached Bob. He follows the block of the others, which is as
  high as hers. Nobody makes a block.
- Slot `N + 3`: the network works again. Both know both blocks, and keep their own. Bob makes a
  block on that of the others.
- From slot `N + 4` on both follow Bob's chain, on which he makes a block in every slot. Alice's
  block from the outage is on no tip any more.

What both had read by slot `depth + 2` lasts through this, if `N` is at least `depth + 3`
(`cut_outage`).

Not part of the design and not measured. -/

namespace Consensus.Layers.LongestChain

/-- `(n, 0)` is the `n`-th block of the chain that wins, and `(N, 1)` is Alice's block from the
outage. -/
@[expose] def Cut (N : Nat) : Type := {x : Nat × Nat // x.2 ≤ 1 ∧ (x.2 = 1 → x.1 = N)}

namespace Cut
variable {N : Nat}

instance : PartialOrder (Cut N) := inferInstanceAs (PartialOrder (Subtype _))

instance : OrderBot (Cut N) where
  bot := ⟨(0, 0), by simp⟩
  bot_le _ := ⟨Nat.zero_le _, Nat.zero_le _⟩

theorem le_iff {a b : Cut N} : a ≤ b ↔ a.1.1 ≤ b.1.1 ∧ a.1.2 ≤ b.1.2 := Iff.rfl

theorem lt_iff {a b : Cut N} :
    a < b ↔ a.1.1 ≤ b.1.1 ∧ a.1.2 ≤ b.1.2 ∧ a.1.1 + a.1.2 < b.1.1 + b.1.2 := by
  rw [lt_iff_le_not_ge, le_iff, le_iff]; omega

theorem ext {a b : Cut N} (h₁ : a.1.1 = b.1.1) (h₂ : a.1.2 = b.1.2) : a = b :=
  Subtype.ext (Prod.ext h₁ h₂)

/-- The `n`-th block of the chain that wins. -/
@[expose] def main (n : Nat) : Cut N := ⟨(n, 0), by simp⟩

/-- Alice's block from the outage. -/
@[expose] def lost : Cut N := ⟨(N, 1), by simp⟩

@[expose] def slot (b : Cut N) : Nat := if b.1.1 ≤ N + 1 then b.1.1 + b.1.2 else b.1.1 + 1

theorem slot_eq (b : Cut N) : b.1.1 ≤ N + 1 ∧ b.slot = b.1.1 + b.1.2 ∨
    N + 1 < b.1.1 ∧ b.slot = b.1.1 + 1 := by
  unfold slot; split <;> omega

theorem ncard_below (b : Cut N) : b.1.1 + b.1.2 = {a | a < b}.ncard ∧ {a | a < b}.Finite := by
  have hb := b.2
  have hf : {a | a < b} = main '' (Finset.range (b.1.1 + b.1.2) : Set Nat) := by
    ext a
    have ha := a.2
    simp only [Set.mem_ofPred_eq, lt_iff, Set.mem_image, Finset.coe_range, Set.mem_Iio]
    constructor
    · intro h
      exact ⟨a.1.1, by omega, ext rfl (show 0 = a.1.2 by omega)⟩
    · rintro ⟨n, hn, rfl⟩
      simp only [main]; omega
  have hi : Function.Injective (main (N := N)) := fun m n h => congrArg (fun x : Cut N => x.1.1) h
  rw [hf]
  exact ⟨by rw [Set.ncard_image_of_injective _ hi, Set.ncard_coe_finset, Finset.card_range],
    (Finset.finite_toSet _).image _⟩

/-- The tip of a node: `true` is Alice and `false` is Bob. -/
@[expose] def tip (v : Bool) (s : Nat) : Cut N :=
  if s ≤ N + 1 then main (s - 1) else if s ≤ N + 3 then if v = true then lost else main (N + 1)
    else main (s - 2)

/-- The run. -/
@[expose] def cut (N : Nat) : Run Bool (Cut N) where
  makers s := {v | 1 ≤ s ∧ s ≠ N + 2 ∧ (v = true ↔ s ≤ N + 1)}
  others := {N + 1}
  height b := b.1.1 + b.1.2
  awake _ := Set.univ
  made s := {p | p.2.slot = s ∧ p.2.1.1 ≠ N + 1 ∧ 1 ≤ s ∧ s ≠ N + 2 ∧ (p.1 = true ↔ s ≤ N + 1)}
  slot := slot
  known v s := {b | b.1.1 + b.1.2 = 0 ∨ b.slot < s ∧
    (s = N + 2 → (b.1.2 = 1 → v = true) ∧ (b.1.1 = N + 1 → v = false))}
  tip := tip

theorem tip_eq (v : Bool) (s : Nat) :
    s ≤ N + 1 ∧ (tip v s : Cut N).1.1 = s - 1 ∧ (tip v s : Cut N).1.2 = 0 ∨
    (s = N + 2 ∨ s = N + 3) ∧ v = true ∧ (tip v s : Cut N).1.1 = N ∧ (tip v s : Cut N).1.2 = 1 ∨
    (s = N + 2 ∨ s = N + 3) ∧ v = false ∧ (tip v s : Cut N).1.1 = N + 1 ∧
      (tip v s : Cut N).1.2 = 0 ∨
    N + 3 < s ∧ (tip v s : Cut N).1.1 = s - 2 ∧ (tip v s : Cut N).1.2 = 0 := by
  cases v <;> unfold tip <;> split_ifs <;> simp_all [main, lost] <;> omega

theorem mem_known {v : Bool} {s : Nat} {b : Cut N} : b ∈ (cut N).known v s ↔
    b.1.1 + b.1.2 = 0 ∨ b.slot < s ∧
      (s = N + 2 → (b.1.2 = 1 → v = true) ∧ (b.1.1 = N + 1 → v = false)) := Iff.rfl

theorem mem_made {v : Bool} {s : Nat} {b : Cut N} : (v, b) ∈ (cut N).made s ↔
    b.slot = s ∧ b.1.1 ≠ N + 1 ∧ 1 ≤ s ∧ s ≠ N + 2 ∧ (v = true ↔ s ≤ N + 1) := Iff.rfl

theorem follows : Follows (cut N) where
  tree a b c ha hb := by
    have := a.2; have := b.2; have := c.2
    rw [le_iff] at *
    rw [le_iff]; omega
  height := ncard_below
  slots a b h := by
    have := a.2; have := b.2; have := slot_eq a; have := slot_eq b
    rw [lt_iff] at h
    change a.slot < b.slot; omega
  past s v b hb := (mem_known.mp hb).imp
    (fun h => ext (show b.1.1 = 0 by omega) (show b.1.2 = 0 by omega)) And.left
  longest s v _ := by
    have ht := tip_eq (N := N) v s
    have hs := slot_eq (tip v s : Cut N)
    refine ⟨?_, fun b hb => ?_⟩
    · change tip v s ∈ (cut N).known v s
      rw [mem_known]
      cases v <;> simp only [reduceCtorEq, false_and, true_and, false_or, and_false, imp_false,
        implies_true, and_true] at * <;> omega
    · have := mem_known.mp hb; have := slot_eq b; have := b.2
      change b.1.1 + b.1.2 ≤ (tip v s : Cut N).1.1 + (tip v s : Cut N).1.2
      cases v <;> simp only [reduceCtorEq, false_and, true_and, false_or, and_false, imp_false,
        implies_true, and_true] at * <;> omega
  keeps s v _ _ b hb := by
    have := mem_known.mp hb; have := slot_eq b; have := b.2
    refine mem_known.mpr ?_
    omega
  stays s v _ _ h := by
    change (tip v (s + 1) : Cut N).1.1 + (tip v (s + 1) : Cut N).1.2 =
      (tip v s : Cut N).1.1 + (tip v s : Cut N).1.2 at h
    have := tip_eq (N := N) v s; have := tip_eq (N := N) v (s + 1)
    change (tip v (s + 1) : Cut N) = tip v s
    cases v <;> simp only [reduceCtorEq, false_and, true_and, false_or, and_false]
      at * <;> apply ext <;> omega
  makes s v hv := by
    obtain ⟨h₁, h₂, h₃⟩ : 1 ≤ s ∧ s ≠ N + 2 ∧ (v = true ↔ s ≤ N + 1) := hv
    refine ⟨trivial, if s ≤ N then main s else if s = N + 1 then lost else main (s - 1),
      fun b => ?_⟩
    have := slot_eq b; have := b.2
    rw [mem_made]
    split_ifs
    all_goals
      refine ⟨fun h => ?_, ?_⟩
      · apply ext <;> simp only [main, lost] <;> omega
      · rintro rfl
        simp only [main, lost] at *
        exact ⟨by omega, by omega, h₁, h₂, h₃⟩
  builds s v b h := by
    obtain ⟨h₀, h, h₁, h₂, h₃⟩ := mem_made.mp h
    have := slot_eq b; have := b.2; have := tip_eq (N := N) v s
    refine ⟨⟨h₁, h₂, h₃⟩, h₀, ?_⟩
    change tip v s ⋖ b
    have he : (tip v s : Cut N).1.1 + (tip v s : Cut N).1.2 + 1 = b.1.1 + b.1.2 ∧
        (tip v s : Cut N).1.1 ≤ b.1.1 ∧ (tip v s : Cut N).1.2 ≤ b.1.2 := by
      cases v <;> simp only [reduceCtorEq, false_and, true_and, false_or, and_false,
        true_iff, false_iff] at * <;> omega
    refine ⟨lt_iff.mpr (by omega), fun c h₄ h₅ => ?_⟩
    rw [lt_iff] at h₄ h₅
    omega
  rights _ _ _ _ b _ h0 := by
    have hs := slot_eq b
    have hb := b.2
    have h1 : b.1.1 + b.1.2 ≠ 0 := fun h =>
      h0 (ext (show b.1.1 = 0 by omega) (show b.1.2 = 0 by omega))
    by_cases h : b.1.1 = N + 1
    · exact .inr (show b.slot = N + 1 by omega)
    · exact .inl ⟨decide (b.slot ≤ N + 1), rfl, h, show 1 ≤ b.slot by omega,
        show b.slot ≠ N + 2 by omega, decide_eq_true_iff⟩

/-- The first block has the transaction. -/
@[expose] def txs (b : Cut N) : Set Unit := {_x | b.1.1 = 1}

/-- **An outage in which a block is lost**, and the read at slot `depth + 2` is protected. It has
the transaction in it, which genesis has not. -/
theorem cut_outage {depth : Nat} (hd : 1 ≤ depth) (hN : depth + 3 ≤ N) :
    let S := system Bool (Cut N) Unit txs depth
    let r := (cut N, order () 1)
    S.Clean r ∧ Outage depth r.1 r.2 (depth + 2 : Nat) (N + 1 : Nat) (N + 2 : Nat) ∧
      () ∉ txs (⊥ : Cut N) ∧ ∀ v, ∃ b ≤ (cut N).tip v (depth + 2),
        (cut N).height b + depth ≤ (cut N).height ((cut N).tip v (depth + 2)) ∧ () ∈ txs b := by
  refine ⟨⟨⟨follows, fun _ _ _ => subset_rfl, fun s v b h _ _ => ?_⟩, not_false⟩,
    ⟨by omega, by omega, by omega, ?_, fun a b h₁ h₂ h => ?_⟩, nofun, fun v => ?_⟩
  · have := mem_made.mp h; have := slot_eq b; have := b.2
    exact ⟨main 1, le_iff.mpr (by simp only [main]; omega), rfl⟩
  · intro s t hst hc v _ u _
    refine ⟨fun b hb => ?_, fun b hb => ?_, fun _ h => ⟨h.1, h.2.trans hst.le⟩⟩
    · have := mem_known.mp hb; have := slot_eq b; have := b.2
      exact mem_known.mpr (by omega)
    · have := mem_made.mp hb; have := slot_eq b; have := b.2
      exact mem_known.mpr (by omega)
  · have hl {s : Nat} (h₁ : 1 ≤ s) (h₂ : s ≠ N + 2) : ((cut N).makers s).ncard = 1 := by
      rw [show (cut N).makers s = {decide (s ≤ N + 1)} by
        ext v
        change 1 ≤ s ∧ s ≠ N + 2 ∧ (v = true ↔ s ≤ N + 1) ↔ v = decide (s ≤ N + 1)
        cases v <;> simp [h₁, h₂], Set.ncard_singleton]
    have h₃ : theirs (cut N).toDrawn a b ≤ 1 :=
      (Set.ncard_le_ncard (t := {N + 1}) (fun _ h => h.2.2) (Set.finite_singleton _)).trans
        (Set.ncard_singleton _).le
    -- the lone blocks before the outage are enough
    have h₄ : min b N + 1 - max a 1 ≤ lone (cut N).toDrawn a (min b N) := by
      have := Set.ncard_le_ncard (s := (Finset.Icc (max a 1) (min b N) : Set Nat))
        (t := {s | a ≤ s ∧ s ≤ min b N ∧ ((cut N).makers s).ncard = 1 ∧ s ∉ (cut N).others})
        (fun s h => by
          rw [Finset.mem_coe, Finset.mem_Icc] at h
          exact ⟨by omega, h.2, hl (by omega) (by omega), show s ≠ N + 1 by omega⟩) finite_slots
      rwa [Set.ncard_coe_finset, Nat.card_Icc] at this
    change 2 * theirs (cut N).toDrawn a b < lone (cut N).toDrawn a (min b (N + 1 - 1)) + _
    rw [Nat.add_sub_cancel]
    by_cases hb : N < b
    · omega
    · have h₅ : theirs (cut N).toDrawn a b = 0 := (Set.ncard_eq_zero finite_slots).mpr
        (Set.eq_empty_iff_forall_notMem.mpr fun s ⟨_, h₆, (h₇ : s = N + 1)⟩ => by omega)
      omega
  · have := tip_eq (N := N) v (depth + 2)
    refine ⟨main 1, le_iff.mpr ?_, ?_, rfl⟩
    · change 1 ≤ (tip v (depth + 2) : Cut N).1.1 ∧ 0 ≤ (tip v (depth + 2) : Cut N).1.2
      omega
    · change 1 + 0 + depth ≤ (tip v (depth + 2) : Cut N).1.1 + (tip v (depth + 2) : Cut N).1.2
      omega

/-- **What is lost.** Alice makes a block in the outage, and it does not reach Bob, who is awake in
the next slot. The two follow blocks that conflict until the network works again. From slot `N + 4`
on Alice's block is on no tip, and that of the others is on every tip. -/
theorem cut_loses : (true, lost) ∈ (cut N).made (N + 1) ∧ lost ∉ (cut N).known false (N + 2) ∧
    (∀ s v, (v, main (N + 1)) ∉ (cut N).made s) ∧
      (cut N).tip true (N + 2) = lost ∧ (cut N).tip false (N + 2) = main (N + 1) ∧
        ∀ s ≥ N + 4, ∀ v, main (N + 1) ≤ (cut N).tip v s ∧ ¬ lost ≤ (cut N).tip v s := by
  have hs := slot_eq (lost : Cut N)
  simp only [lost] at hs
  refine ⟨⟨by simp only [lost]; omega, by simp [lost], by omega, by omega, by simp⟩, fun h => ?_,
    fun s v h => (mem_made.mp h).2.1 rfl, by simp [cut, tip], by simp [cut, tip], fun s hs v => ?_⟩
  · rcases mem_known.mp h with h | h
    · simp [lost] at h
    · exact absurd ((h.2 rfl).1 rfl) (by simp)
  · have := tip_eq (N := N) v s
    change main (N + 1) ≤ tip v s ∧ ¬ lost ≤ tip v s
    refine ⟨le_iff.mpr (by simp only [main]; omega), fun h => ?_⟩
    have := (le_iff.mp h).2
    simp only [lost] at this
    omega

end Cut

end Consensus.Layers.LongestChain

set_option linter.style.whitespace false
set_option linter.style.longLine false

/-- info: 'Consensus.Layers.LongestChain.Cut.cut_outage' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.LongestChain.Cut.cut_outage
end

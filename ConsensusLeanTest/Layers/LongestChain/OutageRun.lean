module
public import ConsensusLeanTest.Layers.LongestChain.Proof
import Mathlib.Order.Interval.Finset.Nat

public section

/-! # What survives an outage of the longest chain, and what does not

Alice and Bob are honest and always awake. The network does not work in the slots from `N + 1` to
`N + k + 1`, and the others have a right to the first `k` of them.

- In the slots from 1 to `N` Alice makes one chain. The first block has the transaction.
- Slot `N + 1`: Alice makes the next block. The others make one on the same parent, and show it to
  Bob only. Also, on genesis, they start a branch of their own.
- Until slot `N + k` the others make one block after the other on their branch, and show each to Bob
  at once. Bob does not know Alice's last block. He follows the block of the others beside it, which
  is as high as hers. No honest node makes a block.
- Slot `N + k + 2`: the network works again. Both know all blocks, and keep their own tips. Bob
  makes a block on his.
- From the next slot on both follow Bob's chain, on which he makes a block in every slot. Alice's
  block from the outage is on no tip any more.

What both had read by slot `depth + 2` survives, if `N` is at least `depth + 2 * k + 1`
(`cut_survives`). It is in danger: the branch of the others does not have it. If `k` is more than
`depth`, a node that followed this branch would confirm a block that conflicts with it
(`cut_rival`). -/

namespace Consensus.Layers.LongestChain

/-- `(n, 0, 0)` is the `n`-th block of the chain that wins, `(N, 1, 0)` is Alice's block from the
outage, and `(0, 0, j)` is the `j`-th block on the branch of the others. -/
@[expose] def Cut (N : Nat) : Type :=
  {x : Nat × Nat × Nat // x.2.1 ≤ 1 ∧ (x.2.1 = 1 → x.1 = N) ∧ (x.2.2 = 0 ∨ x.1 = 0 ∧ x.2.1 = 0)}

namespace Cut
variable {N k e : Nat}

instance : PartialOrder (Cut N) := inferInstanceAs (PartialOrder (Subtype _))

instance : OrderBot (Cut N) where
  bot := ⟨(0, 0, 0), by simp⟩
  bot_le _ := ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

theorem le_iff {a b : Cut N} :
    a ≤ b ↔ a.1.1 ≤ b.1.1 ∧ a.1.2.1 ≤ b.1.2.1 ∧ a.1.2.2 ≤ b.1.2.2 := Iff.rfl

@[expose] def height (b : Cut N) : Nat := b.1.1 + b.1.2.1 + b.1.2.2

theorem height_eq (b : Cut N) : b.height = b.1.1 + b.1.2.1 + b.1.2.2 := rfl

theorem lt_iff {a b : Cut N} : a < b ↔
    a.1.1 ≤ b.1.1 ∧ a.1.2.1 ≤ b.1.2.1 ∧ a.1.2.2 ≤ b.1.2.2 ∧ a.height < b.height := by
  rw [lt_iff_le_not_ge, le_iff, le_iff, height_eq, height_eq]; omega

theorem ext {a b : Cut N} (h₁ : a.1.1 = b.1.1) (h₂ : a.1.2.1 = b.1.2.1)
    (h₃ : a.1.2.2 = b.1.2.2) : a = b :=
  Subtype.ext (Prod.ext h₁ (Prod.ext h₂ h₃))

/-- The `n`-th block of the chain that wins. -/
@[expose] def main (n : Nat) : Cut N := ⟨(n, 0, 0), by simp⟩

/-- Alice's block from the outage. -/
@[expose] def lost : Cut N := ⟨(N, 1, 0), by simp⟩

/-- The `j`-th block on the branch of the others. -/
@[expose] def rival (j : Nat) : Cut N := ⟨(0, 0, j), by simp⟩

@[expose] def slot (k : Nat) (b : Cut N) : Nat :=
  if b.1.2.2 ≠ 0 then N + b.1.2.2 else if b.1.1 ≤ N + 1 then b.1.1 + b.1.2.1 else b.1.1 + k

theorem slot_eq (k : Nat) (b : Cut N) : b.1.2.2 ≠ 0 ∧ b.slot k = N + b.1.2.2 ∨
    b.1.2.2 = 0 ∧ b.1.1 ≤ N + 1 ∧ b.slot k = b.1.1 + b.1.2.1 ∨
      b.1.2.2 = 0 ∧ N + 1 < b.1.1 ∧ b.slot k = b.1.1 + k := by
  unfold slot; split_ifs <;> omega

theorem ncard_below (b : Cut N) : b.height = {a | a < b}.ncard ∧ {a | a < b}.Finite := by
  have hb := b.2
  have hh := height_eq b
  let f (n : Nat) : Cut N := if b.1.2.2 = 0 then main n else rival n
  have hf : {a | a < b} = f '' (Finset.range b.height : Set Nat) := by
    ext a
    have ha := a.2
    have hh' := height_eq a
    simp only [Set.mem_ofPred_eq, lt_iff, Set.mem_image, Finset.coe_range, Set.mem_Iio]
    constructor
    · intro h
      refine ⟨a.height, h.2.2.2, ?_⟩
      simp only [f]
      split_ifs <;> apply ext <;> simp only [main, rival] <;> omega
    · rintro ⟨n, hn, rfl⟩
      simp only [f, height_eq] at *
      split_ifs at * <;> simp only [main, rival] at * <;> omega
  have hi : Function.Injective f := fun m n h => by
    simp only [f] at h
    split_ifs at h
    · exact congrArg (fun x : Cut N => x.1.1) h
    · exact congrArg (fun x : Cut N => x.1.2.2) h
  rw [hf]
  exact ⟨by rw [Set.ncard_image_of_injective _ hi, Set.ncard_coe_finset, Finset.card_range],
    (Finset.finite_toSet _).image _⟩

/-- The tip of a node: `true` is Alice and `false` is Bob. -/
@[expose] def tip (k : Nat) (v : Bool) (s : Nat) : Cut N :=
  if s ≤ N + 1 then main (s - 1) else if s ≤ N + k + 2 then
    if v = true then lost else main (N + 1) else main (s - 1 - k)

/-- The run. -/
@[expose] def cut (N k e : Nat) : Run Bool (Cut N) where
  makers s := {v | 1 ≤ s ∧ (v = true ∧ s ≤ N + 1 ∨ v = false ∧ N + k + 1 < s)}
  others := {s | N + 1 ≤ s ∧ s ≤ N + k}
  height := height
  awake _ := Set.univ
  made s := {p | p.2.slot k = s ∧ p.2.1.1 ≠ N + 1 ∧ p.2.1.2.2 = 0 ∧
    1 ≤ s ∧ (p.1 = true ∧ s ≤ N + 1 ∨ p.1 = false ∧ N + k + 1 < s)}
  slot := slot k
  known v s := {b | b.height = 0 ∨ b.slot k < s ∧ b.1.2.2 ≤ k ∧
    (s ≤ N + k + 1 → (b.1.2.1 = 1 → v = true) ∧ (b.1.1 = N + 1 ∨ b.1.2.2 ≠ 0 → v = false))}
  tip := tip k
  stop := e

theorem tip_eq (k : Nat) (v : Bool) (s : Nat) : (tip k v s : Cut N).1.2.2 = 0 ∧
    (s ≤ N + 1 ∧ (tip k v s : Cut N).1.1 = s - 1 ∧ (tip k v s : Cut N).1.2.1 = 0 ∨
    (N + 1 < s ∧ s ≤ N + k + 2) ∧ v = true ∧ (tip k v s : Cut N).1.1 = N ∧
      (tip k v s : Cut N).1.2.1 = 1 ∨
    (N + 1 < s ∧ s ≤ N + k + 2) ∧ v = false ∧ (tip k v s : Cut N).1.1 = N + 1 ∧
      (tip k v s : Cut N).1.2.1 = 0 ∨
    (N + 1 < s ∧ N + k + 2 < s) ∧ (tip k v s : Cut N).1.1 = s - 1 - k ∧
      (tip k v s : Cut N).1.2.1 = 0) := by
  cases v <;> unfold tip <;> split_ifs <;> simp_all [main, lost]

theorem mem_known {v : Bool} {s : Nat} {b : Cut N} : b ∈ (cut N k e).known v s ↔
    b.height = 0 ∨ b.slot k < s ∧ b.1.2.2 ≤ k ∧ (s ≤ N + k + 1 →
      (b.1.2.1 = 1 → v = true) ∧ (b.1.1 = N + 1 ∨ b.1.2.2 ≠ 0 → v = false)) := Iff.rfl

theorem mem_made {v : Bool} {s : Nat} {b : Cut N} : (v, b) ∈ (cut N k e).made s ↔
    b.slot k = s ∧ b.1.1 ≠ N + 1 ∧ b.1.2.2 = 0 ∧
      1 ≤ s ∧ (v = true ∧ s ≤ N + 1 ∨ v = false ∧ N + k + 1 < s) := Iff.rfl

theorem follows (hk : 1 ≤ k) (hN : k ≤ N) : Follows (cut N k e) where
  tree a b c ha hb := by
    have := a.2; have := b.2; have := c.2
    rw [le_iff] at *
    rw [le_iff]; omega
  height := ncard_below
  slots a b h := by
    have := a.2; have := b.2; have := slot_eq k a; have := slot_eq k b
    rw [lt_iff, height_eq, height_eq] at h
    change a.slot k < b.slot k; omega
  past s v b hb := (mem_known.mp hb).imp (fun h => by
    rw [height_eq] at h
    exact ext (show b.1.1 = 0 by omega) (show b.1.2.1 = 0 by omega) (show b.1.2.2 = 0 by omega))
    And.left
  longest s v _ := by
    have ht := tip_eq (N := N) k v s
    have hs := slot_eq k (tip k v s : Cut N)
    have hh := height_eq (tip k v s : Cut N)
    refine ⟨?_, fun b hb => ?_⟩
    · change tip k v s ∈ (cut N k e).known v s
      rw [mem_known]
      cases v <;> simp only [reduceCtorEq, false_and, true_and, false_or, and_false, imp_false,
        implies_true, and_true] at * <;> omega
    · have := mem_known.mp hb; have := slot_eq k b; have := b.2; have := height_eq b
      change b.height ≤ (tip k v s : Cut N).height
      cases v <;> simp only [reduceCtorEq, false_and, true_and, false_or, and_false, imp_false,
        implies_true, and_true] at * <;> omega
  keeps s v _ _ b hb := mem_known.mpr <| (mem_known.mp hb).imp_right fun ⟨h₁, h₂, h₃⟩ =>
    ⟨h₁.trans (Nat.lt_succ_self s), h₂, fun h => h₃ ((Nat.le_succ s).trans h)⟩
  stays s v _ _ h := by
    change (tip k v (s + 1) : Cut N).height = (tip k v s : Cut N).height at h
    rw [height_eq, height_eq] at h
    have := tip_eq (N := N) k v s; have := tip_eq (N := N) k v (s + 1)
    change (tip k v (s + 1) : Cut N) = tip k v s
    cases v <;> simp only [reduceCtorEq, false_and, true_and, false_or, and_false] at * <;>
      apply ext <;> omega
  makes s v hv := by
    have hv : 1 ≤ s ∧ (v = true ∧ s ≤ N + 1 ∨ v = false ∧ N + k + 1 < s) := hv
    refine ⟨trivial, if s ≤ N then main s else if s = N + 1 then lost else main (s - k),
      fun b => ?_⟩
    have := slot_eq k b; have := b.2
    rw [mem_made]
    split_ifs
    all_goals
      refine ⟨fun h => ?_, ?_⟩
      · apply ext <;> simp only [main, lost] <;> omega
      · rintro rfl
        simp only [main, lost] at *
        exact ⟨by omega, by omega, by trivial, hv⟩
  builds s v b h := by
    obtain ⟨h₀, h, h', hv⟩ := mem_made.mp h
    have := slot_eq k b; have := b.2; have := tip_eq (N := N) k v s
    refine ⟨hv, h₀, ?_⟩
    change tip k v s ⋖ b
    have hb := height_eq b
    have ht := height_eq (tip k v s : Cut N)
    have he : (tip k v s : Cut N).height + 1 = b.height ∧ (tip k v s : Cut N).1.1 ≤ b.1.1 ∧
        (tip k v s : Cut N).1.2.1 ≤ b.1.2.1 ∧ (tip k v s : Cut N).1.2.2 ≤ b.1.2.2 := by
      cases v <;> simp only [reduceCtorEq, false_and, true_and, false_or, or_false, and_false]
        at * <;> omega
    refine ⟨lt_iff.mpr (by omega), fun c h₄ h₅ => ?_⟩
    rw [lt_iff] at h₄ h₅
    omega
  rights v s c hc b hbc h0 := by
    have := mem_known.mp hc; have := slot_eq k b; have := b.2; have := c.2
    rw [le_iff] at hbc
    have hh := height_eq c
    have h1 : b.1.1 + b.1.2.1 + b.1.2.2 ≠ 0 := fun h => h0
      (ext (show b.1.1 = 0 by omega) (show b.1.2.1 = 0 by omega) (show b.1.2.2 = 0 by omega))
    by_cases h : b.1.1 = N + 1 ∨ b.1.2.2 ≠ 0
    · exact .inr (show N + 1 ≤ b.slot k ∧ b.slot k ≤ N + k by omega)
    · refine .inl ⟨decide (b.slot k ≤ N + 1), rfl, show b.1.1 ≠ N + 1 by omega,
        show b.1.2.2 = 0 by omega, show 1 ≤ b.slot k by omega, ?_⟩
      change decide (b.slot k ≤ N + 1) = true ∧ b.slot k ≤ N + 1 ∨
        decide (b.slot k ≤ N + 1) = false ∧ N + k + 1 < b.slot k
      simp only [decide_eq_true_eq, decide_eq_false_iff_not]
      omega

/-- Users give everybody the transaction by slot 1. The first block of the chain that wins has
it. -/
@[expose] def order (N : Nat) : Intake Bool (Cut N) Unit where
  txs b := {_x | b.1.1 = 1}
  asked _ s := {_x | 1 ≤ s}
  has _ s := {_x | 1 ≤ s}

section Outage
variable {depth : Nat} (hk : 1 ≤ k) (hd : 1 ≤ depth) (hN : depth + 2 * k + 1 ≤ N)
include hk hN

theorem cut_clean : (system Bool (Cut N) Unit depth).Clean (cut N k e, order N) := by
  refine ⟨⟨follows hk (by omega), fun s v _ => ⟨subset_rfl, fun _ h => ⟨s, le_rfl, v, trivial, h⟩⟩,
    fun s v b h _ _ => ?_, Set.eq_empty_iff_forall_notMem.mpr fun _ => nofun, fun s v b h _ _ =>
      (mem_made.mp h).2.2.2.1⟩, not_false⟩
  have := mem_made.mp h; have := slot_eq k b; have := b.2
  exact ⟨main 1, le_iff.mpr (by simp only [main]; omega), rfl⟩

include hd

/-- **It is an outage**, in which messages are lost and the others have a right to `k` slots. -/
theorem cut_outage : Outage depth (cut N k e) (order N) (depth + 2 : Nat) (N + 1 : Nat)
    (N + k + 1 : Nat) := by
  refine ⟨by omega, by omega, by omega, ?_, fun a b h₁ h₂ _ _ => ?_⟩
  · intro s t hst _ hc v _ u _
    refine ⟨fun b hb => ?_, fun b hb => ?_, fun _ h => le_trans h hst.le⟩
    · have := mem_known.mp hb; have := slot_eq k b; have := b.2
      exact mem_known.mpr (by omega)
    · have := mem_made.mp hb; have := slot_eq k b; have := b.2
      exact mem_known.mpr (by omega)
  · have hl {s : Nat} (h₁ : 1 ≤ s) (h₂ : s ≤ N) : ((cut N k e).makers s).ncard = 1 := by
      rw [show (cut N k e).makers s = {true} by
        ext v
        change 1 ≤ s ∧ (v = true ∧ s ≤ N + 1 ∨ v = false ∧ N + k + 1 < s) ↔ v = true
        cases v <;> simp <;> omega, Set.ncard_singleton]
    -- the lone blocks before the outage are enough
    have h₄ : min b N + 1 - max a 1 ≤ lone (cut N k e).toDrawn a (min b N) := by
      have := Set.ncard_le_ncard (s := (Finset.Icc (max a 1) (min b N) : Set Nat))
        (t := {s | a ≤ s ∧ s ≤ min b N ∧ ((cut N k e).makers s).ncard = 1 ∧ s ∉ (cut N k e).others})
        (fun s h => by
          rw [Finset.mem_coe, Finset.mem_Icc] at h
          exact ⟨by omega, h.2, hl (by omega) (by omega),
            show ¬ (N + 1 ≤ s ∧ s ≤ N + k) by omega⟩) finite_slots
      rwa [Set.ncard_coe_finset, Nat.card_Icc] at this
    have h₃ : theirs (cut N k e).toDrawn a b ≤ min b (N + k) + 1 - (N + 1) := by
      have := Set.ncard_le_ncard (t := (Finset.Icc (N + 1) (min b (N + k)) : Set Nat))
        (fun s (h : a ≤ s ∧ s ≤ b ∧ (N + 1 ≤ s ∧ s ≤ N + k)) =>
          Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega))) (Finset.finite_toSet _)
      rwa [Set.ncard_coe_finset, Nat.card_Icc] at this
    change 2 * theirs (cut N k e).toDrawn a b < lone (cut N k e).toDrawn a (min b (N + 1 - 1)) + _
    rw [Nat.add_sub_cancel]
    omega

/-- **The protected read survives.** By slot `depth + 2` both have read the first block of Alice's
chain, which has a new transaction. By `Lasts` everybody reads it in every slot from the end of the
outage until the run ends. -/
theorem cut_survives : (() ∈ (order N).txs (main 1 : Cut N) ∧ () ∉ (order N).txs (⊥ : Cut N)) ∧
    ∀ v, main 1 ∈ reads (depth := depth) (cut N k e, order N) v (depth + 2) ∧
      ∀ t ≥ N + k + 1, t ≤ e → main 1 ∈ reads (depth := depth) (cut N k e, order N) v t := by
  refine ⟨⟨rfl, nofun⟩, fun v => ?_⟩
  have h : main 1 ∈ reads (depth := depth) (cut N k e, order N) v (depth + 2) := by
    have ht := tip_eq (N := N) k v (depth + 2)
    have hh := height_eq (tip k v (depth + 2) : Cut N)
    refine ⟨le_iff.mpr ?_, ?_⟩
    · change 1 ≤ (tip k v (depth + 2) : Cut N).1.1 ∧ 0 ≤ (tip k v (depth + 2) : Cut N).1.2.1 ∧
        0 ≤ (tip k v (depth + 2) : Cut N).1.2.2
      omega
    · change 1 + 0 + 0 + depth ≤ (tip k v (depth + 2) : Cut N).height
      omega
  refine ⟨h, fun t ht he => ?_⟩
  have hl := (lasts depth _ rfl _ (cut_clean (e := e) (depth := depth) hk hN).1).resolve_left id
    _ _ _ (cut_outage hk hd hN)
  exact hl v trivial t (by change _ + (0 : Int) * _ ≤ _; omega) (Int.ofNat_le.2 he) v trivial h

end Outage

/-- **The branch of the others.** Bob knows all of it in the last slot of the outage. It conflicts
with the protected block. If it has more than `depth` blocks, a node that followed it would confirm
its first one. But it is shorter than the chain from before the outage, and is on no tip. -/
theorem cut_rival (hk : 1 ≤ k) : rival k ∈ (cut N k e).known false (N + k + 1) ∧
    ¬ main 1 ≤ (rival k : Cut N) ∧ ¬ (rival 1 : Cut N) ≤ main 1 ∧
      (rival 1 : Cut N) ≤ rival k ∧ (rival k : Cut N).height = (rival 1 : Cut N).height + (k - 1) ∧
        ∀ v s, ¬ rival 1 ≤ (cut N k e).tip v s := by
  have hs := slot_eq k (rival k : Cut N)
  simp only [rival] at hs
  refine ⟨mem_known.mpr (.inr ⟨by simp only [rival]; omega, le_rfl, fun _ => by simp [rival]⟩),
    fun h => absurd (le_iff.mp h).1 (Nat.not_succ_le_zero 0),
    fun h => absurd (le_iff.mp h).2.2 (Nat.not_succ_le_zero 0),
    le_iff.mpr ⟨le_rfl, le_rfl, hk⟩, by simp only [height, rival]; omega, fun v s h => ?_⟩
  have := (tip_eq (N := N) k v s).1
  have := (le_iff.mp h).2.2
  change 1 ≤ (tip k v s : Cut N).1.2.2 at this
  omega

/-- **What is lost.** Alice makes a block in the outage, and it does not reach Bob, who is awake in
every slot. The two follow blocks that conflict until the network works again. Soon after that
Alice's block is on no tip, and the block of the others beside it is on every tip. -/
theorem cut_loses (hk : 1 ≤ k) : (true, lost) ∈ (cut N k e).made (N + 1) ∧
    (∀ s ≤ N + k + 1, lost ∉ (cut N k e).known false s) ∧
    (∀ s v, (v, main (N + 1)) ∉ (cut N k e).made s) ∧
      (∀ s, N + 1 < s → s ≤ N + k + 2 →
        (cut N k e).tip true s = lost ∧ (cut N k e).tip false s = main (N + 1)) ∧
        ∀ s > N + k + 2, ∀ v,
          main (N + 1) ≤ (cut N k e).tip v s ∧ ¬ lost ≤ (cut N k e).tip v s := by
  have hs := slot_eq k (lost : Cut N)
  simp only [lost] at hs
  refine ⟨mem_made.mpr ⟨by simp only [lost]; omega, by simp [lost], rfl, by omega, by simp⟩,
    fun s hs h => ?_, fun s v h => (mem_made.mp h).2.1 rfl, fun s h₁ h₂ => ?_, fun s hs v => ?_⟩
  · rcases mem_known.mp h with h | h
    · simp [height, lost] at h
    · exact absurd ((h.2.2 hs).1 rfl) (by simp)
  · simp only [cut, tip, ite_eq_right (not_le.mpr h₁), ite_eq_left h₂]
    exact ⟨rfl, rfl⟩
  · have := tip_eq (N := N) k v s
    change main (N + 1) ≤ tip k v s ∧ ¬ lost ≤ tip k v s
    refine ⟨le_iff.mpr (by simp only [main]; omega), fun h => ?_⟩
    have := (le_iff.mp h).2.1
    simp only [lost] at this
    omega

end Cut

end Consensus.Layers.LongestChain

set_option linter.style.whitespace false
set_option linter.style.longLine false

/-- info: 'Consensus.Layers.LongestChain.Cut.cut_survives' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.LongestChain.Cut.cut_survives
end

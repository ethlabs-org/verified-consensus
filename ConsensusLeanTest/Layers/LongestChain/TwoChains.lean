module
public import ConsensusLeanTest.Layers.LongestChain.Proof
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

public section

/-! # Why the condition on the longest chain counts a slot twice

`Sleepy` asks for more than two lone honest blocks for every slot of the others. Here is a run with
a lone honest block in two of every three slots, and the others in the third, in which
two chains grow side by side for as long as it lasts. So no depth makes it safe (`two_chains`), and
no factor below two is enough (`two_needed`).

Alice and Bob are honest, and each has a chain. The slots repeat in threes.

- The first slot is Alice's. The chains are equally high, and she makes her chain one higher.
- The second slot is the others', and Bob sleeps through it. With one right they make a block
  on each chain. They show the one on Bob's chain and keep back the one on Alice's.
- The third slot is Bob's. He wakes up to two chains of one height, follows his own and makes a
  block on it. Now the others show the block that they kept back, and the chains are equally high
  again. -/

namespace Consensus.Layers.LongestChain

/-- **The named condition with another factor**: `p` times the slots of the others are less than
`q` times the lone slots. `Sleepy` has the factor two, `p = 2` and `q = 1` (`sleepyAt_two`). -/
@[expose] def SleepyAt {V B Tx : Type} (p q depth : Nat) (r : Run V B)
    (I : Intake V B Tx) : Prop :=
  (∀ s t, s < t → t ≤ r.stop → ∀ v ∈ r.awake s, ∀ u ∈ r.awake t,
    r.known v s ⊆ r.known u t ∧ (∀ b, (v, b) ∈ r.made s → b ∈ r.known u t) ∧
      I.asked v s ⊆ I.has u t) ∧
  ∀ a b, b ≤ r.stop → Long depth r.toDrawn a b →
    p * theirs r.toDrawn a b < q * lone r.toDrawn a b

theorem sleepyAt_two {V B Tx : Type} {depth : Nat} {r : Run V B} {I : Intake V B Tx} :
    SleepyAt 2 1 depth r I ↔ Sleepy depth r I := by
  unfold SleepyAt Sleepy Delivers FewOthers
  simp only [Nat.one_mul, true_or, forall_const, Nat.zero_le]

/-- `(n, 0)` is the `n`-th block of Alice's chain and `(0, n)` that of Bob's. -/
@[expose] def Pair : Type := {x : Nat × Nat // x.1 = 0 ∨ x.2 = 0}

instance : PartialOrder Pair := inferInstanceAs (PartialOrder (Subtype _))

instance : OrderBot Pair where
  bot := ⟨(0, 0), .inl rfl⟩
  bot_le _ := ⟨Nat.zero_le _, Nat.zero_le _⟩

namespace Pair
variable {e : Nat}

theorem le_iff {a b : Pair} : a ≤ b ↔ a.1.1 ≤ b.1.1 ∧ a.1.2 ≤ b.1.2 := Iff.rfl

theorem lt_iff {a b : Pair} :
    a < b ↔ a.1.1 ≤ b.1.1 ∧ a.1.2 ≤ b.1.2 ∧ a.1.1 + a.1.2 < b.1.1 + b.1.2 := by
  rw [lt_iff_le_not_ge, le_iff, le_iff]; omega

theorem ext {a b : Pair} (h₁ : a.1.1 = b.1.1) (h₂ : a.1.2 = b.1.2) : a = b :=
  Subtype.ext (Prod.ext h₁ h₂)

/-- Alice's blocks are of the slots 1, 2, 4, 5, 7, …, and Bob's of 2, 3, 5, 6, 8, …. -/
@[expose] def slot (b : Pair) : Nat :=
  b.1.1 + b.1.2 + if b.1.1 = 0 then (b.1.2 + 1) / 2 else (b.1.1 - 1) / 2

theorem slot_eq (b : Pair) : b.1.1 = 0 ∧ b.slot = b.1.2 + (b.1.2 + 1) / 2 ∨
    b.1.1 ≠ 0 ∧ b.1.2 = 0 ∧ b.slot = b.1.1 + (b.1.1 - 1) / 2 := by
  have := b.2
  unfold slot; split <;> omega

/-- The `n`-th block on the chain of Alice (`true`) or Bob (`false`). -/
@[expose] def on (v : Bool) (n : Nat) : Pair :=
  if v = true then ⟨(n, 0), .inr rfl⟩ else ⟨(0, n), .inl rfl⟩

theorem on_eq (v : Bool) (n : Nat) : v = true ∧ (on v n).1.1 = n ∧ (on v n).1.2 = 0 ∨
    v = false ∧ (on v n).1.1 = 0 ∧ (on v n).1.2 = n := by
  cases v <;> simp [on]

theorem ncard_below (b : Pair) : b.1.1 + b.1.2 = {a | a < b}.ncard ∧ {a | a < b}.Finite := by
  have hb := b.2
  have he : {a | a < b} = on (decide (b.1.1 ≠ 0)) '' (Finset.range (b.1.1 + b.1.2) : Set Nat) := by
    ext a
    have ha := a.2
    simp only [Set.mem_ofPred_eq, lt_iff, Set.mem_image, Finset.coe_range, Set.mem_Iio]
    constructor
    · intro h
      refine ⟨a.1.1 + a.1.2, h.2.2, ?_⟩
      have := on_eq (decide (b.1.1 ≠ 0)) (a.1.1 + a.1.2)
      simp only [decide_eq_true_eq, decide_eq_false_iff_not] at this
      apply ext <;> omega
    · rintro ⟨n, hn, rfl⟩
      have := on_eq (decide (b.1.1 ≠ 0)) n
      simp only [decide_eq_true_eq, decide_eq_false_iff_not] at this
      omega
  have hi : Function.Injective (on (decide (b.1.1 ≠ 0))) := fun m n h => by
    have h₁ := on_eq (decide (b.1.1 ≠ 0)) m
    have h₂ := on_eq (decide (b.1.1 ≠ 0)) n
    rw [h] at h₁
    omega
  rw [he]
  exact ⟨by rw [Set.ncard_image_of_injective _ hi, Set.ncard_coe_finset, Finset.card_range],
    (Finset.finite_toSet _).image _⟩

/-- The run. Both chains have height `s - 1 - s / 3` at the start of slot `s`, for all who are
awake. The others keep back their blocks on Alice's chain, those at even heights, for one slot. -/
@[expose] def twins (e : Nat) : Run Bool Pair where
  makers s := {v | v = true ∧ s % 3 = 1 ∨ v = false ∧ s % 3 = 0 ∧ s ≠ 0}
  others := {s | s % 3 = 2}
  height b := b.1.1 + b.1.2
  awake s := {v | v = true ∨ s % 3 ≠ 2}
  made s := {p | p.2.slot = s ∧ (p.1 = true ∧ s % 3 = 1 ∨ p.1 = false ∧ s % 3 = 0 ∧ s ≠ 0)}
  slot := slot
  known _ s := {b | b.1.1 + b.1.2 = 0 ∨
    b.slot < s ∧ (b.1.1 ≠ 0 → b.1.1 % 2 = 0 → b.slot + 1 < s)}
  tip v s := on v (s - 1 - s / 3)
  stop := e

theorem mem_known {v : Bool} {s : Nat} {b : Pair} : b ∈ (twins e).known v s ↔ b.1.1 + b.1.2 = 0 ∨
    b.slot < s ∧ (b.1.1 ≠ 0 → b.1.1 % 2 = 0 → b.slot + 1 < s) := Iff.rfl

theorem mem_made {v : Bool} {s : Nat} {b : Pair} : (v, b) ∈ (twins e).made s ↔
    b.slot = s ∧ (v = true ∧ s % 3 = 1 ∨ v = false ∧ s % 3 = 0 ∧ s ≠ 0) := Iff.rfl

theorem follows : Follows (twins e) where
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
  longest s v hv := by
    change v = true ∨ s % 3 ≠ 2 at hv
    have ht := on_eq v (s - 1 - s / 3)
    have hs := slot_eq (on v (s - 1 - s / 3))
    refine ⟨?_, fun b hb => ?_⟩
    · change on v (s - 1 - s / 3) ∈ (twins e).known v s
      rw [mem_known]
      cases v <;> simp only [reduceCtorEq, false_and, true_and, false_or, or_false] at * <;> omega
    · have := mem_known.mp hb; have := slot_eq b; have := b.2
      change b.1.1 + b.1.2 ≤ (on v (s - 1 - s / 3)).1.1 + (on v (s - 1 - s / 3)).1.2
      omega
  keeps s v _ _ b hb := by
    have := mem_known.mp hb
    exact mem_known.mpr (by omega)
  stays s v _ _ h := by
    change (on v (s + 1 - 1 - (s + 1) / 3)).1.1 + (on v (s + 1 - 1 - (s + 1) / 3)).1.2 =
      (on v (s - 1 - s / 3)).1.1 + (on v (s - 1 - s / 3)).1.2 at h
    have h₁ := on_eq v (s + 1 - 1 - (s + 1) / 3)
    have h₂ := on_eq v (s - 1 - s / 3)
    exact congrArg (on v) (show s + 1 - 1 - (s + 1) / 3 = s - 1 - s / 3 by omega)
  makes s v hv := by
    have hv : v = true ∧ s % 3 = 1 ∨ v = false ∧ s % 3 = 0 ∧ s ≠ 0 := hv
    have ho := on_eq v (s - s / 3)
    have hs := slot_eq (on v (s - s / 3))
    refine ⟨show v = true ∨ s % 3 ≠ 2 by omega, on v (s - s / 3), fun b => ?_⟩
    rw [mem_made]
    have := slot_eq b; have := b.2
    refine ⟨fun h => ?_, ?_⟩
    · cases v <;> simp only [reduceCtorEq, false_and, true_and, false_or, or_false] at * <;>
        apply ext <;> omega
    · rintro rfl
      cases v <;> simp only [reduceCtorEq, false_and, true_and, false_or, or_false] at * <;> omega
  builds s v b h := by
    obtain ⟨h₀, h₁⟩ := mem_made.mp h
    have := slot_eq b; have := b.2; have ho := on_eq v (s - 1 - s / 3)
    refine ⟨h₁, h₀, ?_⟩
    change on v (s - 1 - s / 3) ⋖ b
    have he : (on v (s - 1 - s / 3)).1.1 + (on v (s - 1 - s / 3)).1.2 + 1 = b.1.1 + b.1.2 ∧
        (on v (s - 1 - s / 3)).1.1 ≤ b.1.1 ∧ (on v (s - 1 - s / 3)).1.2 ≤ b.1.2 := by
      cases v <;> simp only [reduceCtorEq, false_and, true_and, false_or, or_false] at * <;> omega
    refine ⟨lt_iff.mpr (by omega), fun c h₄ h₅ => ?_⟩
    rw [lt_iff] at h₄ h₅
    omega
  rights _ _ _ _ b _ h0 := by
    have hs : b.slot ≠ 0 := fun h => by
      have := slot_eq b
      exact h0 (ext (show b.1.1 = 0 by omega) (show b.1.2 = 0 by omega))
    by_cases h2 : b.slot % 3 = 2
    · exact .inr h2
    · refine .inl ⟨decide (b.slot % 3 = 1), rfl, ?_⟩
      change decide (b.slot % 3 = 1) = true ∧ b.slot % 3 = 1 ∨
        decide (b.slot % 3 = 1) = false ∧ b.slot % 3 = 0 ∧ b.slot ≠ 0
      simp only [decide_eq_true_eq, decide_eq_false_iff_not]
      omega

/-- **Two chains side by side.** The slots are as described above, and yet
at every depth Alice and Bob confirm blocks that conflict: each confirms the first block of the own
chain. -/
theorem two_chains (Tx : Type) (depth : Nat) (he : 3 * (depth + 1) + 1 ≤ e)
    (I : Intake Bool Pair Tx)
    (f : (system Bool Pair Tx depth).Run → Bool → Nat → Set Pair)
    (hf : (system Bool Pair Tx depth).read .available = some f) :
    ¬ ((system Bool Pair Tx depth).shown (twins e, I)).Safe (f (twins e, I)) 0 := by
  obtain rfl := Option.some.inj hf
  intro h
  have ht (v : Bool) : (twins e).tip v (3 * (depth + 1) + 1) = on v (2 * (depth + 1)) :=
    congrArg (on v) (by omega)
  have haw (v : Bool) : v ∈ (twins e).awake (3 * (depth + 1) + 1) :=
    .inr (show (3 * (depth + 1) + 1) % 3 ≠ 2 by omega)
  -- each confirms the first block of the own chain, and not that of the other one
  have own (v : Bool) : on v 1 ≤ (twins e).tip v (3 * (depth + 1) + 1) ∧
      (twins e).height (on v 1) + depth ≤
        (twins e).height ((twins e).tip v (3 * (depth + 1) + 1)) := by
    rw [ht, le_iff]
    change _ ∧ (on v 1).1.1 + (on v 1).1.2 + depth ≤
      (on v (2 * (depth + 1))).1.1 + (on v (2 * (depth + 1))).1.2
    cases v <;> simp [on] <;> omega
  have foreign (v : Bool) : ¬ on v 1 ≤ (twins e).tip (!v) (3 * (depth + 1) + 1) := by
    rw [ht, le_iff]; cases v <;> simp [on]
  exact (h.agree true false (3 * (depth + 1) + 1) (3 * (depth + 1) + 1) he
    (Int.natCast_nonneg _) he (Int.natCast_nonneg _) (haw _) (haw _)).elim
      (fun h => foreign true (h (own true)).1) fun h => foreign false (h (own false)).1

/-- **The numbers of the run.** Every slot from 1 on is lone or one of the others, and
of a stretch one in three is theirs, up to the ends of the stretch. -/
theorem count (a b : Nat) (hab : a ≤ b) :
    theirs (twins e).toDrawn a b = (b + 1) / 3 - a / 3 ∧
      {s | a ≤ s ∧ s ≤ b ∧ ((twins e).makers s).Nonempty}.ncard = lone (twins e).toDrawn a b ∧
      lone (twins e).toDrawn a b + theirs (twins e).toDrawn a b + max a 1 = b + 1 := by
  have hm {s : Nat} (h : ((twins e).makers s).Nonempty) : s ≠ 0 ∧ s % 3 ≠ 2 := by
    obtain ⟨v, h⟩ := h
    have h : v = true ∧ s % 3 = 1 ∨ v = false ∧ s % 3 = 0 ∧ s ≠ 0 := h
    omega
  have hl {s : Nat} (h : s ≠ 0 ∧ s % 3 ≠ 2) :
      ((twins e).makers s).ncard = 1 ∧ s ∉ (twins e).others := by
    refine ⟨?_, h.2⟩
    rw [show (twins e).makers s = {decide (s % 3 = 1)} by
      ext v
      change v = true ∧ s % 3 = 1 ∨ v = false ∧ s % 3 = 0 ∧ s ≠ 0 ↔ v = decide (s % 3 = 1)
      cases v <;> simp
      omega, Set.ncard_singleton]
  have hn {s : Nat} (h : ((twins e).makers s).ncard = 1) : ((twins e).makers s).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [h]; exact one_ne_zero)
  have h₁ : {s | a ≤ s ∧ s ≤ b ∧ ((twins e).makers s).ncard = 1 ∧ s ∉ (twins e).others} =
      ((Finset.Icc (max a 1) b).filter fun s => s % 3 ≠ 2 : Finset Nat) := by
    ext s
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_Icc]
    exact ⟨fun h => by have := hm (hn h.2.2.1); omega,
      fun h => ⟨by omega, h.1.2, hl (by omega)⟩⟩
  have h₂ : {s | a ≤ s ∧ s ≤ b ∧ ((twins e).makers s).Nonempty} =
      {s | a ≤ s ∧ s ≤ b ∧ ((twins e).makers s).ncard = 1 ∧ s ∉ (twins e).others} := by
    ext s
    exact ⟨fun h => ⟨h.1, h.2.1, hl (hm h.2.2)⟩, fun h => ⟨h.1, h.2.1, hn h.2.2.1⟩⟩
  have hr (c d : Nat) (hc : c ≤ d) :
      ((Finset.Icc c d).filter fun s => s % 3 = 2).card = (d + 1) / 3 - c / 3 := by
    induction d, hc using Nat.le_induction with
    | base =>
      rw [Finset.Icc_self, Finset.filter_singleton]
      split <;> simp only [Finset.card_singleton, Finset.card_empty] <;> omega
    | succ d hd ih =>
      rw [show Finset.Icc c (d + 1) = insert (d + 1) (Finset.Icc c d) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.filter_insert]
      split
      · rw [Finset.card_insert_of_notMem (by simp), ih]; omega
      · rw [ih]; omega
  have hR : LongestChain.theirs (twins e).toDrawn a b = (b + 1) / 3 - a / 3 := by
    rw [← hr a b hab, ← Set.ncard_coe_finset]
    refine congrArg Set.ncard (Set.ext fun s => ?_)
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq, and_assoc]
    rfl
  refine ⟨hR, congrArg Set.ncard h₂, ?_⟩
  have h₃ : lone (twins e).toDrawn a b = _ := (congrArg Set.ncard h₁).trans (Set.ncard_coe_finset _)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · obtain rfl : a = 0 := by omega
    rw [hR, h₃]; rfl
  have h₄ := Finset.card_filter_add_card_filter_not (s := Finset.Icc (max a 1) b) (· % 3 = 2)
  rw [hr _ _ (by omega), Nat.card_Icc] at h₄
  rw [hR, h₃]
  change _ + (Finset.filter (fun s => s % 3 ≠ 2) _).card = _ at h₄
  omega

/-- What `Sleepy` asks of the network holds in the run, if users ask for nothing. -/
theorem heard : ∀ s t, s < t → ∀ v ∈ (twins e).awake s, ∀ u ∈ (twins e).awake t,
    (twins e).known v s ⊆ (twins e).known u t ∧
      ∀ b, (v, b) ∈ (twins e).made s → b ∈ (twins e).known u t := by
  refine fun s t hst v _ u _ => ⟨fun b hb => ?_, fun b hb => ?_⟩
  · have := mem_known.mp hb
    exact mem_known.mpr (by omega)
  · have := mem_made.mp hb; have := slot_eq b
    exact mem_known.mpr (by omega)

end Pair

/-- The run, until just after the chains are deep enough. -/
private def run (depth : Nat) : Run Bool Pair := Pair.twins (3 * (depth + 1) + 1)

/-- **No factor below two is enough.** Take any factor `p / q` below two in the named condition. At
every depth from some point on there is a run that meets this weaker condition and in which honest
nodes confirm conflicting blocks. -/
theorem two_needed {p q : Nat} (hpq : p < 2 * q) : ∃ D, ∀ depth ≥ D, ∀ Tx : Type,
    ∃ r, (system Bool Pair Tx depth).Rules r ∧
      SleepyAt p q depth r.1 r.2 ∧ ∀ f, (system Bool Pair Tx depth).read .available = some f →
        ¬ ((system Bool Pair Tx depth).shown r).Safe (f r) 0 := by
  refine ⟨2 * p + 2 * q + 1, fun depth hd Tx => ⟨(run depth,
    ⟨fun _ => ∅, fun _ _ => ∅, fun _ _ => ∅⟩),
    ⟨Pair.follows, fun _ _ _ => ⟨subset_rfl, fun _ h => h.elim⟩, fun _ _ _ _ _ h => h.elim, rfl,
      fun _ _ _ _ => subset_rfl⟩,
    ⟨fun s t hst _ v hv u hu => ⟨(Pair.heard s t hst v hv u hu).1, (Pair.heard s t hst v hv u hu).2,
      Set.empty_subset _⟩, fun a b _ h => ?_⟩, Pair.two_chains Tx depth le_rfl _⟩⟩
  replace h : depth ≤ {s | a ≤ s ∧ s ≤ b ∧ ((run depth).makers s).Nonempty}.ncard +
    theirs (run depth).toDrawn a b := h.le
  change p * theirs (run depth).toDrawn a b < q * lone (run depth).toDrawn a b
  by_cases hab : a ≤ b
  · have hc := Pair.count (e := 3 * (depth + 1) + 1) a b hab
    change theirs (run depth).toDrawn a b = _ ∧
      {s | a ≤ s ∧ s ≤ b ∧ ((run depth).makers s).Nonempty}.ncard = lone (run depth).toDrawn a b ∧
        lone (run depth).toDrawn a b + theirs (run depth).toDrawn a b + _ = _ at hc
    obtain ⟨h₁, h₂, h₃⟩ := hc
    rw [h₂] at h
    have h₄ : 2 * theirs (run depth).toDrawn a b ≤ lone (run depth).toDrawn a b + 2 := by omega
    generalize theirs (run depth).toDrawn a b = R at *
    generalize lone (run depth).toDrawn a b = L at *
    by_cases hR : R ≤ 2 * q
    · -- the stretch is long, so it has many lone slots
      have h₅ := Nat.mul_le_mul_left p hR
      have h₆ := Nat.mul_le_mul_left q (show 2 * p + 1 ≤ L by omega)
      have : q * (2 * p + 1) = p * (2 * q) + q := by ring
      omega
    · -- the others have many slots, and the factor saves one lone slot for each
      have h₅ := Nat.mul_le_mul_right R (show p + 1 ≤ 2 * q by omega)
      have h₆ := Nat.mul_le_mul_left q h₄
      have : (p + 1) * R = p * R + R := by ring
      have : q * (2 * R) = 2 * q * R := by ring
      have : q * (L + 2) = q * L + 2 * q := by ring
      omega
  · have h₁ : {s | a ≤ s ∧ s ≤ b ∧ ((run depth).makers s).Nonempty} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun s hs => hab (hs.1.trans hs.2.1)
    rw [h₁, Set.ncard_empty, theirs_empty _ (not_le.mp hab)] at h
    omega

end Consensus.Layers.LongestChain

set_option linter.style.whitespace false
set_option linter.style.longLine false

/-- info: 'Consensus.Layers.LongestChain.two_needed' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.LongestChain.two_needed
end

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
/-!
# Prototype 1: accountable safety once, for vote power that depends on the chain

`finPowers c j` and `crossPowers c j` are the power functions that the finality quorum for height `j`
and the quorum that leaves height `j` must pass on chain `c`, each at two thirds of its own total.
They are separate because a finality quorum for `j` can be counted after the chain has left `j`,
under a later configuration. Stock: both `{1}`. Dynasties: the previous and the current snapshot.

`accountable` asks for one thing, `Linked`: at the first height where a finalized block and a
crossing disagree, the two quorums were tested against some common power function. Nothing is asked of chains that
already disagree lower down, because those are accountable there.
-/
open Finset
namespace Proto.Account

variable {V Chain Block : Type} [Fintype V] [DecidableEq V]

abbrev Power (V : Type) := V → Nat
def mass (p : Power V) (A : Finset V) : Nat := ∑ v ∈ A, p v
def Quorum (p : Power V) (A : Finset V) : Prop := 2 * mass p univ ≤ 3 * mass p A

theorem quorum_inter {p : Power V} {A B : Finset V} (hA : Quorum p A) (hB : Quorum p B) :
    mass p univ ≤ 3 * mass p (A ∩ B) := by
  have h1 : mass p (A ∪ B) + mass p (A ∩ B) = mass p A + mass p B := sum_union_inter
  have h2 : mass p (A ∪ B) ≤ mass p univ := sum_le_sum_of_subset (subset_univ _)
  unfold Quorum at *; omega

/-- What the state transition gives about one accepted chain. -/
structure Gadget (V Chain Block : Type) [Fintype V] [DecidableEq V] where
  On : Block → Chain → Prop
  /-- the current height -/
  h : Chain → Nat
  /-- the block that brought the chain into height `j` -/
  entry : Chain → Nat → Block
  finPowers : Chain → Nat → Set (Power V)
  crossPowers : Chain → Nat → Set (Power V)
  /-- the chain finalized `x` at height `j` -/
  Fin : Chain → Nat → Block → Prop
  /-- validator `v` signed, on this chain, the finality pair `(j, x)` -/
  SFin : Chain → V → Nat → Block → Prop
  /-- validator `v` signed, on this chain, a target or timeout at `j` that names `y` -/
  SHeight : Chain → V → Nat → Block → Prop
  fin_lt : ∀ {c j x}, Fin c j x → j < h c
  fin_quorum : ∀ {c j x}, Fin c j x →
    ∃ A, (∀ p ∈ finPowers c j, Quorum p A) ∧ ∀ v ∈ A, SFin c v j x
  cross_quorum : ∀ {c j}, 1 ≤ j → j < h c →
    ∃ B, (∀ p ∈ crossPowers c j, Quorum p B) ∧ ∀ v ∈ B, SHeight c v j (entry c j)
  entry_on : ∀ {c j}, 1 ≤ j → j < h c → On (entry c j) c
  fin_pos : ∀ {c j x}, Fin c j x → 1 ≤ j

namespace Gadget
variable (G : Gadget V Chain Block)

/-- E1: a finality pair and a height pair at one height that name different blocks. -/
def Slashable (c d : Chain) (v : V) (j : Nat) : Prop :=
  ∃ x y, x ≠ y ∧ ((G.SFin c v j x ∧ G.SHeight d v j y) ∨ (G.SFin d v j x ∧ G.SHeight c v j y))

/-- `x` is finalized at `j` on `c`, and `d` left height `j` without holding `x`. -/
def Clash (c d : Chain) (j : Nat) : Prop := ∃ x, G.Fin c j x ∧ ¬ G.On x d ∧ j < G.h d

/-- No clash, in either direction, at any height below `j`. -/
def AgreeBelow (c d : Chain) (j : Nat) : Prop := ∀ i < j, ¬ G.Clash c d i ∧ ¬ G.Clash d c i

/-- **The condition on vote power.** -/
def Linked : Prop := ∀ c d j, G.Clash c d j → G.AgreeBelow c d j →
  ∃ p, p ∈ G.finPowers c j ∧ p ∈ G.crossPowers d j

/-- A third of some power function that both quorums were tested against is slashable, at a height
up to `j`. -/
def BadUpTo (c d : Chain) (j : Nat) : Prop := ∃ i ≤ j, ∃ p,
  ((p ∈ G.finPowers c i ∧ p ∈ G.crossPowers d i) ∨ (p ∈ G.finPowers d i ∧ p ∈ G.crossPowers c i)) ∧
  ∃ E : Finset V, mass p univ ≤ 3 * mass p E ∧ ∀ v ∈ E, G.Slashable c d v i

theorem Slashable.symm {c d : Chain} {v : V} {j : Nat} (h : G.Slashable c d v j) :
    G.Slashable d c v j := by
  obtain ⟨x, y, hne, h⟩ := h; exact ⟨x, y, hne, h.symm⟩

theorem BadUpTo.symm {c d : Chain} {j : Nat} (h : G.BadUpTo c d j) : G.BadUpTo d c j := by
  obtain ⟨i, hi, p, h1, E, hE, hs⟩ := h
  exact ⟨i, hi, p, h1.symm, E, hE, fun v hv => Slashable.symm G (hs v hv)⟩

theorem clash_bad (link : G.Linked) : ∀ j c d, G.Clash c d j → G.BadUpTo c d j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro c d hcl
    by_cases ha : G.AgreeBelow c d j
    · obtain ⟨p, hc, hd⟩ := link c d j hcl ha
      obtain ⟨x, hx, hoff, hj⟩ := hcl
      obtain ⟨A, hA, hsA⟩ := G.fin_quorum hx
      obtain ⟨B, hB, hsB⟩ := G.cross_quorum (G.fin_pos hx) hj
      refine ⟨j, le_rfl, p, Or.inl ⟨hc, hd⟩, A ∩ B, quorum_inter (hA p hc) (hB p hd), fun v hv => ?_⟩
      obtain ⟨h1, h2⟩ := mem_inter.1 hv
      refine ⟨x, G.entry d j, ?_, Or.inl ⟨hsA v h1, hsB v h2⟩⟩
      rintro rfl; exact hoff (G.entry_on (G.fin_pos hx) hj)
    · unfold AgreeBelow at ha; push Not at ha
      obtain ⟨i, hi, h⟩ := ha
      have : G.BadUpTo c d i := by
        by_cases h1 : G.Clash c d i
        · exact ih i hi c d h1
        · exact BadUpTo.symm G (ih i hi d c (h h1))
      obtain ⟨k, hk, rest⟩ := this
      exact ⟨k, hk.trans hi.le, rest⟩

/-- **Accountable safety.** Two chains that finalized blocks missing from each other make a third
of a power function they both test slashable, at or below the lower finalized height. -/
theorem accountable (link : G.Linked) {c d : Chain} {j k : Nat} {x y : Block}
    (hx : G.Fin c j x) (hy : G.Fin d k y) (h1 : ¬ G.On x d) (h2 : ¬ G.On y c) :
    G.BadUpTo c d (min j k) := by
  rcases le_total j k with h | h
  · rw [min_eq_left h]; exact G.clash_bad link j c d ⟨x, hx, h1, h.trans_lt (G.fin_lt hy)⟩
  · rw [min_eq_right h]
    exact BadUpTo.symm G (G.clash_bad link k d c ⟨y, hy, h2, h.trans_lt (G.fin_lt hx)⟩)

/-- Stock: one constant power function. -/
theorem linked_const (w : Power V) (hf : ∀ c j, G.finPowers c j = {w})
    (hc : ∀ c j, G.crossPowers c j = {w}) : G.Linked :=
  fun c d j _ _ => ⟨w, by simp [hf], by simp [hc]⟩

/-- **A local rule that is enough**, for power that changes along the chain. `dyn c j` is the dynasty
at the entry of height `j`, `snap c i` the power captured for dynasty `i`. A count for height `j` may
use any configuration `e` that `InForce c j e` admits. -/
structure Rotation where
  dyn : Chain → Nat → Nat
  snap : Chain → Nat → Power V
  InForce : Chain → Nat → Nat → Prop
  /-- a quorum passes in the previous and in the current dynasty of its configuration -/
  fin_dual : ∀ {c j x}, G.Fin c j x →
    ∃ e, InForce c j e ∧ G.finPowers c j = {snap c (e - 1), snap c e}
  cross_dual : ∀ {c j}, j < G.h c → ∃ e, InForce c j e ∧ G.crossPowers c j = {snap c (e - 1), snap c e}
  /-- dynasties do not go back -/
  mono : ∀ {c i j e}, i < j → j < G.h c → InForce c j e → dyn c i ≤ e
  /-- a dynasty that counts height `j` was started by a block finalized on this chain at a height
  below `j`, in the dynasty before it -/
  trigger : ∀ {c j e}, j < G.h c → InForce c j e → 0 < e →
    ∃ i < j, ∃ y, G.Fin c i y ∧ dyn c i + 1 = e
  /-- two chains that hold the same block finalized at `i` have the same dynasty at that entry, and
  the power of every dynasty up to the next one is already captured there -/
  shared : ∀ {c d i y}, G.Fin c i y → G.On y d → i < G.h d →
    dyn d i = dyn c i ∧ ∀ k ≤ dyn c i + 1, snap d k = snap c k
  /-- the first dynasty is fixed -/
  zero : ∀ c d, snap c 0 = snap d 0

theorem Rotation.linked (R : G.Rotation) : G.Linked := by
  -- `a` in force on `c`, `b` in force on `d`, `b ≤ a`: a common snapshot
  have key : ∀ c d j a b, j < G.h c → j < G.h d → R.InForce c j a → R.InForce d j b →
      (∀ i < j, ¬ G.Clash c d i) → b ≤ a →
      ∃ p, (p = R.snap c (a - 1) ∨ p = R.snap c a) ∧ (p = R.snap d (b - 1) ∨ p = R.snap d b) := by
    intro c d j a b hc hd ia ib ha hle
    rcases Nat.eq_zero_or_pos a with h0 | hpos
    · have hb : b = 0 := by omega
      exact ⟨R.snap c 0, Or.inr (by rw [h0]), Or.inr (by rw [hb, R.zero c d])⟩
    · obtain ⟨i, hi, y, hy, hs⟩ := R.trigger hc ia hpos
      have hon : G.On y d := by
        by_contra hn; exact ha i hi ⟨y, hy, hn, hi.trans hd⟩
      obtain ⟨hdy, hsn⟩ := R.shared hy hon (hi.trans hd)
      have hm := R.mono hi hd ib
      rcases Nat.lt_or_ge b a with hlt | hge
      · have e : b = a - 1 := by omega
        exact ⟨_, Or.inl rfl, Or.inr (by rw [← hsn _ (by omega), e])⟩
      · have e : b = a := by omega
        exact ⟨_, Or.inr rfl, Or.inr (by rw [← hsn _ (by omega), e])⟩
  intro c d j ⟨x, hx, _, hj⟩ ha
  obtain ⟨a, ia, ea⟩ := R.fin_dual hx
  obtain ⟨b, ib, eb⟩ := R.cross_dual hj
  rw [ea, eb]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases le_total b a with h | h
  · exact key c d j a b (G.fin_lt hx) hj ia ib (fun i hi => (ha i hi).1) h
  · obtain ⟨p, h1, h2⟩ := key d c j b a hj (G.fin_lt hx) ib ia (fun i hi => (ha i hi).2) h
    exact ⟨p, h2, h1⟩

end Gadget
end Proto.Account
#print axioms Proto.Account.Gadget.accountable
#print axioms Proto.Account.Gadget.Rotation.linked

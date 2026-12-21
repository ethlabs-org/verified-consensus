import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
/-!
# Prototype 2a: one vote-transfer argument for the block tree and the ePBS tree

A candidate is the path from genesis to it, newest label first. Ancestry is "is a suffix of".
Plain Goldilocks labels a step with a block. ePBS also labels a step with a payload status. The
walk, the vote transfer and the unlocking argument read only paths, so they are proved once.
-/
namespace Proto.Walk

variable {V L : Type} [DecidableEq V]

abbrev Path (L : Type) := List L

/-- What a reader counts: the participants, the equivocators, and who supports a candidate. -/
structure Tally (V L : Type) [DecidableEq V] where
  voters : Finset V
  equiv : Finset V
  supp : Path L → Finset V
  supp_voters : ∀ c, supp c ⊆ voters \ equiv
  equiv_voters : equiv ⊆ voters
  /-- Support for a candidate is support for each of its ancestors. -/
  mono : ∀ {a b}, a <:+ b → supp b ⊆ supp a
  /-- One validator does not support two conflicting candidates. -/
  disj : ∀ {p x y}, x ≠ y → Disjoint (supp (x :: p)) (supp (y :: p))

namespace Tally
variable (T : Tally V L)

def score (c : Path L) : Nat := T.equiv.card + (T.supp c).card
/-- A strict majority of the participants, each with one vote. This is the confirmation test. -/
def Majority (c : Path L) : Prop := T.voters.card < 2 * (T.supp c).card
/-- The candidate beats every sibling whichever way the equivocators go. This is weaker than
`Majority`, and it is what three quarters of a committee gives when equivocators are included. -/
def Strong (c : Path L) : Prop := T.voters.card < 2 * (T.supp c).card + T.equiv.card

variable {T}
theorem Majority.strong {c : Path L} (h : T.Majority c) : T.Strong c := by
  unfold Majority at h; unfold Strong; omega

theorem Strong.mono {a b : Path L} (h : a <:+ b) (hb : T.Strong b) : T.Strong a := by
  have := Finset.card_le_card (T.mono h); unfold Strong at *; omega

theorem Majority.mono {a b : Path L} (h : a <:+ b) (hb : T.Majority b) : T.Majority a := by
  have := Finset.card_le_card (T.mono h); unfold Majority at *; omega

/-- A strong candidate has more than half of the participants as score, and each sibling has
strictly less score. -/
theorem Strong.beats {p : Path L} {x y : L} (hxy : x ≠ y) (h : T.Strong (x :: p)) :
    T.voters.card < 2 * T.score (x :: p) ∧ T.score (y :: p) < T.score (x :: p) := by
  have h1 : (T.supp (x :: p) ∪ T.supp (y :: p)) ⊆ T.voters \ T.equiv :=
    Finset.union_subset (T.supp_voters _) (T.supp_voters _)
  have h2 := Finset.card_le_card h1
  rw [Finset.card_union_of_disjoint (T.disj hxy), Finset.card_sdiff_of_subset T.equiv_voters] at h2
  have h3 := Finset.card_le_card T.equiv_voters
  unfold Strong at h; unfold score; omega

/-- Three quarters of the committee cast a vote for `c`, equivocators included, and fewer than
half equivocate: then `c` is strong. -/
theorem strong_of_optimistic {c : Path L} {n : Nat} (cast : Finset V) (h34 : 3 * n ≤ 4 * cast.card)
    (hcast : cast \ T.equiv ⊆ T.supp c) (hn : T.voters.card ≤ n) (he : 2 * T.equiv.card < n) :
    T.Strong c := by
  have h1 := Finset.card_le_card hcast
  have h2 := Finset.le_card_sdiff T.equiv cast
  unfold Strong; omega
end Tally

/-- **The interface.** A fork-choice rule says which child a walk may take and when it stops.
`sound` is the only property the safety argument reads: the rule follows a strong child that is in
the walk's domain. -/
structure Rule (V L : Type) [DecidableEq V] where
  dom : Path L → Prop
  tally : Tally V L
  Picks : Path L → L → Prop
  Stops : Path L → Prop
  sound : ∀ {p x}, dom (x :: p) → tally.Strong (x :: p) →
    (∀ y, Picks p y → y = x) ∧ ¬ Stops p

/-- The walk from `a` ends at `h`. -/
inductive Rule.Head (R : Rule V L) : Path L → Path L → Prop
  | stop {a} : R.Stops a → R.Head a a
  | step {a x h} : R.Picks a x → R.Head (x :: a) h → R.Head a h

theorem Rule.Head.extends_start {R : Rule V L} {a h : Path L} (w : R.Head a h) : a <:+ h := by
  induction w with
  | stop _ => exact List.suffix_refl _
  | step _ _ ih => exact (List.suffix_cons _ _).trans ih

theorem step_toward {a b : Path L} (h : a <:+ b) (hne : a ≠ b) : ∃ x, (x :: a) <:+ b := by
  obtain ⟨t, rfl⟩ := h
  rcases List.eq_nil_or_concat t with rfl | ⟨t', x, rfl⟩
  · simp at hne
  · exact ⟨x, t', by simp⟩

/-- **Vote transfer.** If `B` is strong in the reader's tally, the domain holds `B`'s path, and the walk starts
at a block compatible with `B`, then the head extends `B`. -/
theorem Rule.transfer (R : Rule V L) {a h B : Path L} (w : R.Head a h)
    (hdom : ∀ c, c <:+ B → R.dom c) (hmaj : R.tally.Strong B)
    (hc : a <:+ B ∨ B <:+ a) : B <:+ h := by
  induction w with
  | @stop a hs =>
      rcases hc with hc | hc
      · by_cases he : a = B
        · exact he ▸ List.suffix_refl _
        · obtain ⟨x, hx⟩ := step_toward hc he
          exact absurd hs (R.sound (hdom _ hx) (hmaj.mono hx)).2
      · exact hc
  | @step a x h hp w ih =>
      rcases hc with hc | hc
      · by_cases he : a = B
        · subst he; exact (List.suffix_cons _ _).trans w.extends_start
        · obtain ⟨y, hy⟩ := step_toward hc he
          have := (R.sound (hdom _ hy) (hmaj.mono hy)).1 x hp
          subst this; exact ih (Or.inl hy)
      · exact ih (Or.inr (hc.trans (List.suffix_cons _ _)))

/-! ### Unlocking, for any tree -/

def Conflict (a b : Path L) : Prop := ¬ a <:+ b ∧ ¬ b <:+ a

/-- If half of the committee voted for descendants of `B`, a lock that conflicts with `B`
has at least half of the committee as opponents, so unlocking moves it back. -/
theorem unlock_retreats (cast : V → Option (Path L)) (S opp : Finset V) (committee : Nat)
    {B K : Path L} (hopp : ∀ v ∈ S, ∀ h, cast v = some h → Conflict h K → v ∈ opp)
    (hS : ∀ v ∈ S, ∃ h, cast v = some h ∧ B <:+ h) (half : committee ≤ 2 * S.card)
    (hK : Conflict B K) : ¬ 2 * opp.card < committee := by
  have : S ⊆ opp := by
    intro v hv
    obtain ⟨h, hh, hB⟩ := hS v hv
    refine hopp v hv h hh ⟨fun h1 => hK.1 (hB.trans h1), fun h1 => ?_⟩
    rcases List.suffix_or_suffix_of_suffix hB h1 with h2 | h2
    · exact hK.1 h2
    · exact hK.2 h2
  have := Finset.card_le_card this; omega

/-! ### Instance 1: the plain block tree -/

section Blocks
variable {B : Type}

/-- Take an eligible child of greatest score; stop when no child is eligible. -/
def blockRule (dom : Path B → Prop) (T : Tally V B) (free : Path B → Prop)
    (small : Path B → Path B → Prop) : Rule V B where
  dom := dom
  tally := T
  Picks p x := (dom (x :: p) ∧ (free (x :: p) ∨ T.voters.card < 2 * T.score (x :: p))) ∧
    ∀ y, dom (y :: p) → (free (y :: p) ∨ T.voters.card < 2 * T.score (y :: p)) → y ≠ x →
      T.score (y :: p) < T.score (x :: p) ∨
        (T.score (y :: p) = T.score (x :: p) ∧ small (x :: p) (y :: p))
  Stops p := ∀ x, dom (x :: p) → ¬ (free (x :: p) ∨ T.voters.card < 2 * T.score (x :: p))
  sound := by
    intro p x hd hm
    have he : T.voters.card < 2 * T.score (x :: p) := by
      unfold Tally.Strong at hm; unfold Tally.score; omega
    refine ⟨fun y hy => ?_, fun hs => hs x hd (Or.inr he)⟩
    by_contra hne
    have h1 := (hm.beats (Ne.symm hne)).2
    rcases hy.2 x hd (Or.inr he) (Ne.symm hne) with h | ⟨h, _⟩ <;> omega

end Blocks

/-! ### Instance 2: ePBS -/

section Epbs
variable {B : Type}

inductive Lab (B : Type) where
  | beacon (b : B)
  | full
  | empty
deriving DecidableEq

/-- The payload-status choice after a beacon. `fresh`: the block is from the previous slot, so the
higher score wins and the payload committee breaks a tie. Otherwise FULL needs a strict majority
and at least EMPTY's score. A status outside the domain is never taken. -/
def statusPick (dF dE fresh ptc : Prop) (n f e : Nat) : Lab B → Prop
  | .full => dF ∧ (¬ dE ∨ (fresh ∧ (e < f ∨ (e = f ∧ ptc))) ∨ (¬ fresh ∧ n < 2 * f ∧ e ≤ f))
  | .empty => dE ∧ (¬ dF ∨ (fresh ∧ (f < e ∨ (e = f ∧ ¬ ptc))) ∨ (¬ fresh ∧ ¬ (n < 2 * f ∧ e ≤ f)))
  | .beacon _ => False

def atBeacon : Path (Lab B) → Prop
  | .beacon _ :: _ => True
  | _ => False

/-- The ePBS walk: a status step after a beacon, the ordinary step after a status. `wf` says the
domain alternates beacons and statuses. -/
def epbsRule (dom : Path (Lab B) → Prop) (T : Tally V (Lab B)) (free : Path (Lab B) → Prop)
    (small : Path (Lab B) → Path (Lab B) → Prop) (fresh ptc : Path (Lab B) → Prop)
    (wf : ∀ p b, dom (.beacon b :: p) → ¬ atBeacon p) : Rule V (Lab B) where
  dom := dom
  tally := T
  Picks p x := (atBeacon p ∧ statusPick (dom (.full :: p)) (dom (.empty :: p)) (fresh p) (ptc p)
      T.voters.card (T.score (.full :: p)) (T.score (.empty :: p)) x) ∨
    (¬ atBeacon p ∧ (blockRule dom T free small).Picks p x)
  Stops p := (atBeacon p ∧ ¬ dom (.full :: p) ∧ ¬ dom (.empty :: p)) ∨
    (¬ atBeacon p ∧ (blockRule dom T free small).Stops p)
  sound := by
    intro p x hd hm
    by_cases hp : atBeacon p
    · have he : T.voters.card < 2 * T.score (x :: p) := by
        unfold Tally.Strong at hm; unfold Tally.score; omega
      cases x with
      | beacon b => exact absurd hp (wf p b hd)
      | full =>
          have hs := hm.beats (y := Lab.empty) (by simp)
          refine ⟨fun y hy => ?_, ?_⟩
          · rcases hy with ⟨_, hy⟩ | ⟨h, _⟩
            · cases y with
              | beacon _ => exact hy.elim
              | full => rfl
              | empty =>
                  exfalso
                  rcases hy.2 with h | ⟨_, h | h⟩ | ⟨_, h⟩
                  · exact h hd
                  · omega
                  · omega
                  · exact h ⟨he, by omega⟩
            · exact absurd hp h
          · rintro (⟨_, h, _⟩ | ⟨h, _⟩)
            · exact h hd
            · exact h hp
      | empty =>
          have hs := hm.beats (y := Lab.full) (by simp)
          refine ⟨fun y hy => ?_, ?_⟩
          · rcases hy with ⟨_, hy⟩ | ⟨h, _⟩
            · cases y with
              | beacon _ => exact hy.elim
              | empty => rfl
              | full =>
                  exfalso
                  rcases hy.2 with h | ⟨_, h | h⟩ | ⟨_, h, _⟩
                  · exact h hd
                  · omega
                  · omega
                  · omega
            · exact absurd hp h
          · rintro (⟨_, _, h⟩ | ⟨h, _⟩)
            · exact h hd
            · exact h hp
    · have hb := (blockRule dom T free small).sound hd hm
      refine ⟨fun y hy => ?_, ?_⟩
      · rcases hy with ⟨h, _⟩ | ⟨_, h⟩
        · exact absurd h hp
        · exact hb.1 y h
      · rintro (⟨h, _⟩ | ⟨_, h⟩)
        · exact hp h
        · exact hb.2 h

/-- What the finality gadget sees of an ePBS candidate: its beacons only. -/
def beacons : Path (Lab B) → Path B := List.filterMap fun | .beacon b => some b | _ => none

/-- Ancestry survives the projection, so facts the finality gadget states about blocks apply to
refined candidates. -/
theorem beacons_mono {a b : Path (Lab B)} (h : a <:+ b) : beacons a <:+ beacons b := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨beacons t, by simp [beacons]⟩

end Epbs
end Proto.Walk

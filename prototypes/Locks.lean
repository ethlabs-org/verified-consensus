import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
/-!
# Prototype 2b: locks, unlocking, veto and confirmation over candidate paths

Compiled after `Walk.lean`'s text by the check script; it uses nothing of the block tree or ePBS.
-/
namespace Proto.Walk

variable {V L : Type} [DecidableEq V]

theorem conflict_symm {a b : Path L} (h : Conflict a b) : Conflict b a := ⟨h.2, h.1⟩

/-- Two candidates lie on one chain. -/
def Compat (a b : Path L) : Prop := a <:+ b ∨ b <:+ a

theorem compat_iff {a b : Path L} : Compat a b ↔ ¬ Conflict a b := by
  unfold Compat Conflict; tauto

theorem Compat.symm {a b : Path L} (h : Compat a b) : Compat b a := Or.symm h

/-- Moving both candidates back to ancestors keeps them on one chain. -/
theorem Compat.back {a b a' b' : Path L} (h : Compat a b) (ha : a' <:+ a) (hb : b' <:+ b) :
    Compat a' b' := by
  rcases h with h | h
  · exact List.suffix_or_suffix_of_suffix (ha.trans h) hb
  · exact List.suffix_or_suffix_of_suffix ha (hb.trans h)

/-- A lock: a candidate, the slot whose confirmation wrote it, the fast bit and the expiry. -/
structure Lock (L : Type) where
  node : Path L
  slot : Nat
  fast : Bool
  exp : Nat

abbrev Locks (L : Type) := List (Lock L)

/-- All locks on one chain. This is the invariant behind the anchor and the veto. -/
def OneChain (K : Locks L) : Prop := ∀ a ∈ K, ∀ b ∈ K, Compat a.node b.node

/-- `H` is the highest lock: every lock is at or below it. -/
def Highest (K : Locks L) (H : Path L) : Prop := (∃ a ∈ K, a.node = H) ∧ ∀ a ∈ K, a.node <:+ H

/-- Moving locks back: the frame projection (`viable_ancestor`) and unlocking are both of this
form. A rule only has to say where a lock goes, and that it goes to an ancestor. -/
def moveBack (up : Lock L → Path L) (K : Locks L) : Locks L := K.map fun a => { a with node := up a }

theorem OneChain.moveBack {K : Locks L} (h : OneChain K) {up : Lock L → Path L}
    (hup : ∀ a ∈ K, up a <:+ a.node) : OneChain (moveBack up K) := by
  intro a ha b hb
  obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.1 ha
  obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.1 hb
  exact (h a₀ ha₀ b₀ hb₀).back (hup a₀ ha₀) (hup b₀ hb₀)

theorem OneChain.filter {K : Locks L} (h : OneChain K) (p : Lock L → Bool) :
    OneChain (K.filter p) := fun a ha b hb => h a (List.mem_filter.1 ha).1 b (List.mem_filter.1 hb).1

/-- The highest lock exists when there is a lock and the locks lie on one chain. -/
theorem OneChain.exists_highest {K : Locks L} (h : OneChain K) (hne : K ≠ []) :
    ∃ H, Highest K H := by
  induction K with
  | nil => exact absurd rfl hne
  | cons a K ih =>
      by_cases hK : K = []
      · subst hK; exact ⟨a.node, ⟨a, by simp, rfl⟩, by simp⟩
      · obtain ⟨H, ⟨b, hb, rfl⟩, hH⟩ := ih (fun x hx y hy => h x (.tail _ hx) y (.tail _ hy)) hK
        rcases h a (.head _) b (.tail _ hb) with h1 | h1
        · exact ⟨b.node, ⟨b, .tail _ hb, rfl⟩, by
            intro x hx; rcases List.mem_cons.1 hx with rfl | hx
            · exact h1
            · exact hH x hx⟩
        · exact ⟨a.node, ⟨a, .head _, rfl⟩, by
            intro x hx; rcases List.mem_cons.1 hx with rfl | hx
            · exact List.suffix_refl _
            · exact (hH x hx).trans h1⟩

/-! ### The veto and the write of a confirmation -/

/-- A result conflicts with the highest live lock. With no lock nothing is vetoed. -/
def Vetoed (K : Locks L) (C : Path L) : Prop := ∃ H, Highest K H ∧ Conflict C H

/-- The locks a confirmation of `C` may write: on `C`'s chain and not vetoed themselves. -/
def Writable (K : Locks L) (C x : Path L) : Prop := x <:+ C ∧ ¬ Vetoed K x

theorem compat_of_not_vetoed {K : Locks L} (h : OneChain K) {x : Path L} (hx : ¬ Vetoed K x)
    {a : Lock L} (ha : a ∈ K) : Compat x a.node := by
  obtain ⟨H, hH⟩ := h.exists_highest (List.ne_nil_of_mem ha)
  have : Compat x H := compat_iff.2 fun hc => hx ⟨H, hH, hc⟩
  exact this.back (List.suffix_refl _) (hH.2 a ha)

/-- **Writing locks keeps one chain**, whether or not the result itself is vetoed. -/
theorem OneChain.write {K N : Locks L} (h : OneChain K) {C : Path L}
    (hN : ∀ a ∈ N, Writable K C a.node) : OneChain (K ++ N) := by
  intro a ha b hb
  rcases List.mem_append.1 ha with ha | ha <;> rcases List.mem_append.1 hb with hb | hb
  · exact h a ha b hb
  · exact (compat_of_not_vetoed h (hN b hb).2 ha).symm
  · exact compat_of_not_vetoed h (hN a ha).2 hb
  · exact List.suffix_or_suffix_of_suffix (hN a ha).1 (hN b hb).1

/-- The record after a confirmation: a vetoed result and an ancestor of the record change nothing. -/
inductive RecordStep (K : Locks L) (C E : Path L) : Path L → Prop
  | vetoed : Vetoed K C → RecordStep K C E E
  | behind : ¬ Vetoed K C → C <:+ E → RecordStep K C E E
  | moves : ¬ Vetoed K C → ¬ C <:+ E → RecordStep K C E C

/-- **Lock to tip.** The record extends every lock, and a confirmation keeps it so. -/
theorem lock_to_tip {K N : Locks L} (h : OneChain K) {C E E' : Path L}
    (hE : ∀ a ∈ K, a.node <:+ E) (hN : ∀ a ∈ N, Writable K C a.node) (hr : RecordStep K C E E') :
    ∀ a ∈ K ++ N, a.node <:+ E' := by
  intro a ha
  rcases List.mem_append.1 ha with ha | ha
  · cases hr with
    | vetoed _ => exact hE a ha
    | behind _ _ => exact hE a ha
    | moves hv hb =>
        rcases compat_of_not_vetoed h hv ha with h1 | h1
        · exact absurd (h1.trans (hE a ha)) hb
        · exact h1
  · cases hr with
    | behind _ hb => exact (hN a ha).1.trans hb
    | moves _ _ => exact (hN a ha).1
    | vetoed hv =>
        obtain ⟨H, hH, hc⟩ := hv
        obtain ⟨b, hb, rfl⟩ := hH.1
        rcases compat_of_not_vetoed h (hN a ha).2 hb with h1 | h1
        · exact h1.trans (hE b hb)
        · exact absurd (h1.trans (hN a ha).1) hc.2

/-! ### Unlocking -/

/-- The deepest ancestor of `c` that passes `ok` and is at or above `F`, or `F`. -/
noncomputable def retreat (ok : Path L → Prop) (F c : Path L) : Path L :=
  open Classical in (c.tails.find? fun x => decide (F <:+ x ∧ ok x)).getD F

theorem retreat_suffix (ok : Path L → Prop) {F c : Path L} (hF : F <:+ c) :
    retreat ok F c <:+ c := by
  classical
  unfold retreat
  cases h : c.tails.find? (fun x => decide (F <:+ x ∧ ok x)) with
  | none => simpa using hF
  | some x => simpa using (List.mem_tails _ _).1 (List.mem_of_find?_eq_some h)

theorem retreat_ok (ok : Path L → Prop) (F c : Path L) : ok (retreat ok F c) ∨ retreat ok F c = F := by
  classical
  unfold retreat
  cases h : c.tails.find? (fun x => decide (F <:+ x ∧ ok x)) with
  | none => right; rfl
  | some x => left; have := List.find?_some h; simp only [decide_eq_true_eq] at this; exact this.2

/-- Unlocking against slot `s`: a lock of slot `s` or later stays, every other lock retreats to its
deepest ancestor with fewer than half of the committee as opponents. -/
noncomputable def unlock (opp : Path L → Finset V) (n : Nat) (F : Path L) (s : Nat) (K : Locks L) :
    Locks L :=
  moveBack (fun a => if a.slot < s then retreat (fun x => 2 * (opp x).card < n) F a.node else a.node) K

theorem OneChain.unlock {K : Locks L} (h : OneChain K) (opp : Path L → Finset V) (n s : Nat)
    {F : Path L} (hF : ∀ a ∈ K, F <:+ a.node) : OneChain (unlock opp n F s K) := by
  refine h.moveBack fun a ha => ?_
  split
  · exact retreat_suffix _ (hF a ha)
  · exact List.suffix_refl _

/-- **Unlocking clears the way.** Half of the committee cast for descendants of `B`, and the
opponents of a candidate include everyone who cast against it. Then every older lock ends
compatible with `B`. -/
theorem unlock_compat {K : Locks L} {opp : Path L → Finset V} {n s : Nat} {F B : Path L}
    (cast : V → Option (Path L)) (S : Finset V)
    (hopp : ∀ x, ∀ v ∈ S, ∀ h, cast v = some h → Conflict h x → v ∈ opp x)
    (hS : ∀ v ∈ S, ∃ h, cast v = some h ∧ B <:+ h) (half : n ≤ 2 * S.card) (hFB : Compat F B)
    (hnew : ∀ a ∈ K, s ≤ a.slot → Compat a.node B) :
    ∀ a ∈ unlock opp n F s K, Compat a.node B := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
  dsimp only; split
  · rcases retreat_ok (fun x => 2 * (opp x).card < n) F a.node with h | h
    · refine (compat_iff.2 fun hc => ?_).symm
      exact unlock_retreats cast S (opp _) n (hopp _) hS half hc h
    · rw [h]; exact hFB
  · exact hnew a ha (by omega)

/-- The anchor of a walk: the highest lock, or the finalized tip. -/
def Anchor (K : Locks L) (F A : Path L) : Prop := Highest K A ∨ (K = [] ∧ A = F)

/-- **The next vote.** Slot `s` gave `B` a lock's worth of votes. A voter of slot `s + 1` whose
tally makes `B` strong unlocks, walks from its anchor, and votes for a descendant of `B`.
One statement covers the first transfer (fast lock), the next transfer (honest votes), the
optimistic confirmation, the block tree and the ePBS tree. -/
theorem next_vote_extends (R : Rule V L) {K : Locks L} {opp : Path L → Finset V} {n s : Nat}
    {F B A h : Path L} (cast : V → Option (Path L)) (S : Finset V)
    (hopp : ∀ x, ∀ v ∈ S, ∀ h, cast v = some h → Conflict h x → v ∈ opp x)
    (hS : ∀ v ∈ S, ∃ h, cast v = some h ∧ B <:+ h) (half : n ≤ 2 * S.card)
    (hFB : Compat F B) (hnew : ∀ a ∈ K, s ≤ a.slot → Compat a.node B)
    (hA : Anchor (unlock opp n F s K) F A) (hdom : ∀ c, c <:+ B → R.dom c)
    (hstrong : R.tally.Strong B) (w : R.Head A h) : B <:+ h := by
  refine R.transfer w hdom hstrong ?_
  rcases hA with hA | ⟨_, rfl⟩
  · obtain ⟨a, ha, rfl⟩ := hA.1
    exact unlock_compat cast S hopp hS half hFB hnew a ha
  · exact hFB

/-! ### Confirmation -/

/-- Majority candidates lie on one chain, so "the deepest one" is well defined. -/
theorem Tally.Majority.compat {T : Tally V L} {a b : Path L} (ha : T.Majority a)
    (hb : T.Majority b) : Compat a b := by
  refine compat_iff.2 fun hc => ?_
  -- the branching point of two conflicting paths
  have key : ∀ (a b : Path L), Conflict a b →
      ∃ p x y, x ≠ y ∧ (x :: p) <:+ a ∧ (y :: p) <:+ b := by
    intro a
    induction a with
    | nil => intro b h; exact absurd (List.nil_suffix) h.1
    | cons z a ih =>
        intro b h
        by_cases hab : a <:+ b
        · have hne : a ≠ b := by rintro rfl; exact h.2 (List.suffix_cons _ _)
          obtain ⟨y, hy⟩ := step_toward hab hne
          exact ⟨a, z, y, fun he => h.1 (he ▸ hy), List.suffix_refl _, hy⟩
        · obtain ⟨p, x, y, hxy, h1, h2⟩ :=
            ih b ⟨hab, fun h' => h.2 (h'.trans (List.suffix_cons _ _))⟩
          exact ⟨p, x, y, hxy, h1.trans (List.suffix_cons _ _), h2⟩
  obtain ⟨p, x, y, hxy, h1, h2⟩ := key a b hc
  have h3 := (ha.mono h1).strong.beats hxy
  have h4 := (hb.mono h2).strong.beats (Ne.symm hxy)
  omega

/-- The result of a slot's update. `elig` is the tree's only say: which candidates the slot's votes
may confirm. The block tree takes every candidate; ePBS refuses a status of the slot itself. -/
structure IsResult (T : Tally V L) (elig : Path L → Prop) (F C : Path L) : Prop where
  mem : elig C
  above : F <:+ C
  maj : T.Majority C
  deepest : ∀ x, elig x → F <:+ x → T.Majority x → x.length ≤ C.length

/-- **The result extends a protected candidate.** -/
theorem IsResult.extends {T : Tally V L} {elig : Path L → Prop} {F B C : Path L}
    (h : IsResult T elig F C) (hB : T.Majority B) (he : elig B) (hF : Compat F B) : B <:+ C := by
  rcases hF with hF | hF
  · rcases h.maj.compat hB with h1 | h1
    · have := h.deepest B he hF hB
      rw [h1.eq_of_length_le this]
    · exact h1
  · exact hF.trans h.above

/-- **The veto spares a protected chain**: with every lock compatible with `B` or below it, a result
above `B` is not vetoed by a lock at or below `B`. -/
theorem not_vetoed_of_le {K : Locks L} {B C : Path L} (hK : ∀ a ∈ K, a.node <:+ B) (hC : B <:+ C) :
    ¬ Vetoed K C := by
  rintro ⟨H, hH, hc⟩
  obtain ⟨a, ha, rfl⟩ := hH.1
  exact hc.2 ((hK a ha).trans hC)

/-! ### Vote tallies from one reader to another -/

/-- **Result transfer.** The writer counted a majority for `C`. If the voter counts all of the
writer's supporters and sees no participant the writer did not see, `C` is a majority there too.
The condition mentions no participation bound and no tree. -/
theorem Tally.Majority.transfer {T U : Tally V L} {C : Path L} (h : T.Majority C)
    (hs : T.supp C ⊆ U.supp C) (hv : U.voters ⊆ T.voters) : U.Majority C := by
  have h1 := Finset.card_le_card hs
  have h2 := Finset.card_le_card hv
  unfold Tally.Majority at *; omega

/-- **Honest votes make a majority.** Every honest vote is for a descendant of `B`, no honest voter
equivocates, and the honest voters outnumber the others. -/
theorem Tally.majority_of_honest {T : Tally V L} {B : Path L} (H : Finset V) (hH : H ⊆ T.supp B)
    (hf : (T.voters \ H).card < H.card) : T.Majority B := by
  have h1 := Finset.card_le_card hH
  have h2 := Finset.card_le_card (T.voters.subset_union_left (s₂ := H))
  have h3 := Finset.card_sdiff_add_card T.voters H
  unfold Tally.Majority; omega

/-! ### The two trees, end to end

Both corollaries are the generic theorem applied to a rule. Nothing about locks, unlocking or
counting is proved again. -/

theorem block_next_vote {B' : Type} {dom : Path B' → Prop} {T : Tally V B'} {free small}
    {K : Locks B'} {opp : Path B' → Finset V} {n s : Nat} {F B A h : Path B'}
    (cast : V → Option (Path B')) (S : Finset V)
    (hopp : ∀ x, ∀ v ∈ S, ∀ h, cast v = some h → Conflict h x → v ∈ opp x)
    (hS : ∀ v ∈ S, ∃ h, cast v = some h ∧ B <:+ h) (half : n ≤ 2 * S.card)
    (hFB : Compat F B) (hnew : ∀ a ∈ K, s ≤ a.slot → Compat a.node B)
    (hA : Anchor (unlock opp n F s K) F A) (hdom : ∀ c, c <:+ B → dom c) (hB : T.Strong B)
    (w : (blockRule dom T free small).Head A h) : B <:+ h :=
  next_vote_extends _ cast S hopp hS half hFB hnew hA hdom hB w

theorem epbs_next_vote {B' : Type} {dom : Path (Lab B') → Prop} {T : Tally V (Lab B')}
    {free small fresh ptc wf} {K : Locks (Lab B')} {opp : Path (Lab B') → Finset V} {n s : Nat}
    {F B A h : Path (Lab B')} (cast : V → Option (Path (Lab B'))) (S : Finset V)
    (hopp : ∀ x, ∀ v ∈ S, ∀ h, cast v = some h → Conflict h x → v ∈ opp x)
    (hS : ∀ v ∈ S, ∃ h, cast v = some h ∧ B <:+ h) (half : n ≤ 2 * S.card)
    (hFB : Compat F B) (hnew : ∀ a ∈ K, s ≤ a.slot → Compat a.node B)
    (hA : Anchor (unlock opp n F s K) F A) (hdom : ∀ c, c <:+ B → dom c) (hB : T.Strong B)
    (w : (epbsRule dom T free small fresh ptc wf).Head A h) : B <:+ h :=
  next_vote_extends _ cast S hopp hS half hFB hnew hA hdom hB w

end Proto.Walk

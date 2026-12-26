module
public import ConsensusLeanTest.Layers.Steps.Check.Small
public import ConsensusLeanTest.Layers.Steps.Framed.Glue
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Set.Card.Arithmetic

public section

/-! # A check of the obligations when finality limits the chain

Not part of the design and not measured. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Steps.Chain
variable {V B : Type} [PartialOrder B] [OrderBot B]

theorem mem_heldBy {rules : Set (Writer V B)} {move : (Nat → Note V B) → Nat → B → B} {n : Nat → Note V B} {s j : Nat} {Y : B} :
    (j, Y) ∈ heldBy rules move n s ↔ j + 2 ≤ s ∧ ∃ w ∈ rules, s ≤ j + w.life ∧
      ∃ X ∈ w.writes n j (movingLocks rules move n (j + 1)), Y = movedBy (move n) j X (s - (j + 1)) := by
  rw [heldBy]
  exact exists_prop

theorem movedBy_le {move : Nat → B → B} (hm : ∀ i X, move i X ≤ X) (j : Nat) (X : B) {a b : Nat} (h : a ≤ b) :
    movedBy move j X b ≤ movedBy move j X a := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact (hm _ _).trans ih

theorem movedBy_eq {move : Nat → B → B} {j : Nat} {X : B} : ∀ {i}, (∀ i' < i, move (j + 1 + i') X = X) → movedBy move j X i = X
  | 0, _ => rfl
  | i + 1, h => by rw [movedBy, movedBy_eq fun i' hi => h i' (by omega), h i (by omega)]

theorem highestUpTo_le (stays : B → Prop) (X : B) : highestUpTo stays X ≤ X := by
  unfold highestUpTo
  split
  · rename_i h; exact h.choose_spec.1.1
  · exact bot_le

theorem highestUpTo_eq {stays : B → Prop} {X : B} (h : stays X) : highestUpTo stays X = X := by
  have hX : IsGreatest {C | C ≤ X ∧ stays C} X := ⟨⟨le_rfl, h⟩, fun _ h => h.1⟩
  unfold highestUpTo
  rw [dite_eq_left ⟨X, hX⟩]
  exact IsGreatest.unique (Exists.choose_spec (⟨X, hX⟩ : ∃ C, IsGreatest {C | C ≤ X ∧ stays C} C)) hX

theorem highestUpTo_stays {stays : B → Prop} (h : stays ⊥) (X : B) : stays (highestUpTo stays X) := by
  unfold highestUpTo
  split
  · rename_i h; exact h.choose_spec.1.2
  · exact h
end Consensus.Layers.Steps.Chain

namespace Consensus.Layers.Steps.Framed
open Chain Finality
section
variable {V B : Type} [PartialOrder B] [OrderBot B] {size : Nat → Set V → Nat} {k : Nat} {Φ : V → Nat → Frame B} {b : Ballot V B} {r : Run V B}

/-- An own lock was written as a slow lock, and has moved down. -/
theorem own_iff {v : V} {n : Nat → Note V B} {s : Nat} {Y : B} : Y ∈ ownLocks k Φ v n s ↔ ∃ j X, j + 2 ≤ s ∧ s ≤ j + k ∧ k ≤ j + 1 ∧
    (∀ i, j < i + k → i ≤ j → ∃ R, (n i).result = some R ∧ X ≤ R) ∧ Y = movedBy (fun i => highestUpTo (Φ v (i + 1)).Fits) j X (s - (j + 1)) := by
  constructor
  · rintro ⟨j, h⟩
    obtain ⟨h1, w, rfl, h2, X, ⟨h3, h4⟩, h5⟩ := mem_heldBy.1 h
    exact ⟨j, X, h1, h2, h3, h4, h5⟩
  · rintro ⟨j, X, h1, h2, h3, h4, h5⟩
    exact ⟨j, mem_heldBy.2 ⟨h1, _, rfl, h2, X, ⟨h3, h4⟩, h5⟩⟩

theorem own_slow {v : V} {n : Nat → Note V B} {s : Nat} {Y : B} (h : Y ∈ ownLocks k Φ v n s) : ∃ X ∈ slowLocks k n s, Y ≤ X := by
  obtain ⟨j, X, h1, h2, h3, h4, rfl⟩ := own_iff.1 h
  exact ⟨X, ⟨j, h1, h2, h3, h4⟩, movedBy_le (fun _ => highestUpTo_le _) j X (Nat.zero_le _)⟩

theorem own_fits {v : V} {n : Nat → Note V B} {s : Nat} {Y : B} (h : Y ∈ ownLocks k Φ v n s) : (Φ v s).Fits Y := by
  obtain ⟨j, X, h1, h2, h3, h4, rfl⟩ := own_iff.1 h
  obtain ⟨i, hi⟩ : ∃ i, s - (j + 1) = i + 1 := ⟨s - (j + 1) - 1, by omega⟩
  rw [hi, movedBy]
  have : j + 1 + i + 1 = s := by omega
  rw [this]
  exact highestUpTo_stays (show (Φ v s).Fits ⊥ from Or.inr bot_le) _

theorem finalIsLock : FinalIsLock := by
  intro V B _ _ _ k r f has Φ honest H hq v s
  refine (H.frames v s).final.imp (·.1) fun ⟨b, hb, h, hf, _⟩ => ?_
  have hS : twoThirds V B (Φ v s).final {x | (x, h, (Φ v s).final) ∈ f.leaving b} := (H.finality.finalize b h _ hf).2.2.2.1
  obtain ⟨u, hu, huh⟩ : ({x | (x, h, (Φ v s).final) ∈ f.leaving b} ∩ honest).Nonempty := by
    by_contra hne
    have := Set.ncard_le_ncard (t := honestᶜ) (fun x hx hh => hne ⟨x, hx, hh⟩) (Set.toFinite _)
    unfold twoThirds at hS
    omega
  obtain ⟨t, ht, hT⟩ := H.inTime v s b hb h _ u huh hu
  exact ⟨u, t, ht, hT⟩

theorem majority_mono {size : Nat → Set V → Nat} [Finite V] (hc : Counts size) {s} {E S : Votes V B} {C D : B} (h : C ≤ D) (hD : Majority size s E S D) : Majority size s E S C := by
  have := hc.mono s _ _ (show support E S D ⊆ support E S C from fun x ⟨⟨X, hX, hx⟩, ho⟩ => ⟨⟨X, hX, h.trans hx⟩, ho⟩)
  unfold Majority at hD ⊢
  omega

theorem framedChooses : FramedChooses := by
  intro V B _ _ _ size k Φ b r hc hU
  refine ⟨fun s v hv C hC => ?_, fun s v hv C hC hX => ?_, fun v s L S H hH => hH.2.1, fun s v hv H hH C hE hC hX => ?_⟩
  · rcases hC with hC | ⟨D, hCD, -, hD⟩
    · exact Or.inr ⟨_, Or.inl rfl, hC⟩
    · exact Or.inl (majority_mono hc hCD hD)
  · exact (hX _ (Or.inl rfl)).imp id fun h => ⟨C, le_rfl, h, hC⟩
  · rcases hU s s C v le_rfl hE hE hv (hX _ (Or.inl rfl)) with h | h
    · exact hH.2.2.1 C h hC hX
    · exact h.trans (hH.2.1 _ (Or.inl rfl))

theorem framedAgree : FramedAgree := by
  intro V B _ _ size k Φ b r s c h hs hsame p hp w hw L L' hL hL' H hH H' hH'
  have maj : ∀ {X}, (r.outcome (framed size k Φ b)).AllVoteFor s X → Majority size s (r.seen p s 4) (r.seen p s 4) X := fun hX =>
    c.all s _ hs hX p hp p 4 _ _ (h.keeps s p hp 2 4 (by omega)) le_rfl
  have m1 := hH.2.2.2.elim (fun h => maj (hL H h)) id
  have m2 := hH'.2.2.2.elim (fun h => maj (hL' H' h)) id
  have e := hsame p hp w hw
  exact (hH'.2.2.1 H (e ▸ hH.1) m1 fun X hX => c.one s _ _ _ m1 (maj (hL' X hX))).antisymm
    (hH.2.2.1 H' (e ▸ hH'.1) m2 fun X hX => c.one s _ _ _ m2 (maj (hL X hX)))

theorem framedLocks_ok : FramedLocks := by
  intro V B _ _ _ size k Φ b r h hF
  refine ⟨fun v s n hn X hX => ?_, fun c u m e O v s X hX => ?_, fun hU v m C hv hk hR s h1 h2 hE _ hX => ?_⟩
  · have own : ∀ {v t n} {X : B}, (∀ i, (n i).result = r.result v i) → t ≤ s → X ∈ ownLocks k Φ v n t → ∃ u j R, j + 2 ≤ s ∧ r.result u j = some R ∧ X ≤ R := by
      intro v t n X hn ht hX
      obtain ⟨Y, ⟨j, h1, h2, h3, h4⟩, hXY⟩ := own_slow hX
      obtain ⟨R, hR, hY⟩ := h4 j (by omega) le_rfl
      exact ⟨v, j, R, by omega, (hn j).symm.trans hR, hXY.trans hY⟩
    rcases hX with rfl | hX
    · exact (hF v s).imp id fun ⟨u, t, ht, hT⟩ => own (fun _ => rfl) ht hT
    · exact Or.inr (own hn le_rfl hX)
  · have own : ∀ {v t} {X : B}, t ≤ s → X ∈ ownLocks k Φ v (r.notes b v) t → X = ⊥ ∨ ∃ u j, j + 2 ≤ s ∧ (∃ R, r.result u j = some R ∧ X ≤ R) ∧
        (m < j → ∃ i, m ≤ i ∧ i ≤ j ∧ ∀ C, (r.outcome (framed size k Φ b)).AllVoteFor i C →
          (∀ w, ∀ Y ∈ r.locks (framed size k Φ b) w (i + 1), OneChain C Y) → OneChain C X) := by
      intro v t X ht hX
      obtain ⟨Y, hY, hXY⟩ := own_slow hX
      rcases Paper.slowLocksBacked V B _ r k h c u m e O v t Y hY with rfl | ⟨w, j, h1, ⟨R, hR, hYR⟩, hi⟩
      · exact Or.inl (le_bot_iff.1 hXY)
      · exact Or.inr ⟨w, j, by omega, ⟨R, hR, hXY.trans hYR⟩, fun hm => let ⟨i, a, d, hi⟩ := hi hm
          ⟨i, a, d, fun C h3 h4 => chain_down h hXY (hi C h3 h4)⟩⟩
    rcases hX with rfl | hX
    · rcases hF v s with hF | ⟨u', t, ht, hT⟩
      · exact Or.inl hF
      · exact own ht hT
    · exact own le_rfl hX
  · refine Or.inr (own_iff.2 ⟨m, C, h1, h2, hk, hR, (movedBy_eq fun i hi => highestUpTo_eq ?_).symm⟩)
    exact hU m (m + 1 + i) C v (by omega) (hE m le_rfl (by omega)) (hE _ (by omega) (by omega)) (hv m (by omega) le_rfl)
      (hX v (m + 1 + i + 1) (by omega) _ (Or.inl rfl))

theorem framedHeads : FramedHeads := by
  intro V B _ _ _ size k Φ b r hc ht hf ha fin v s votes
  let L : Set B := framedLocks k Φ v (r.notesFor b v s votes) (s + 1)
  let A := (Φ v (s + 1)).allowed
  have fmaj : {C | Majority size s votes votes C}.Finite := by
    refine (Set.finite_iUnion (f := fun v : V => {C | v ∈ support votes votes C}) fun v => ?_).subset fun C hC => ?_
    · by_cases hv : ∃ X, (v, X) ∈ votes
      · obtain ⟨X, hX⟩ := hv
        exact (fin X).subset fun C ⟨⟨Y, hY, hCY⟩, hone⟩ => hone Y X hY hX ▸ hCY
      · exact Set.finite_empty.subset fun C ⟨⟨X, hX, _⟩, _⟩ => hv ⟨X, hX⟩
    · obtain ⟨v, hv⟩ : (support votes votes C).Nonempty := by
        by_contra hn
        have hC : Majority size s votes votes C := hC
        rw [Majority, Set.not_nonempty_iff_eq_empty.1 hn, hc.empty] at hC; omega
      exact Set.mem_iUnion.2 ⟨v, hv⟩
  have hl := (Paper.slowLocks V B k ht).1
  have flock : L.Finite := by
    refine Set.Finite.insert _ (((Set.finite_Iio (s+1)).biUnion (t := fun j => {X | ∃ R, r.result v j = some R ∧ X ≤ R}) fun j _ => ?_).subset fun X hX => ?_)
    · rcases r.result v j with _ | R
      · exact Set.finite_empty.subset fun X ⟨R, hR, _⟩ => Option.some_ne_none R hR.symm
      · exact (fin R).subset fun X ⟨R', hR, hX⟩ => Option.some.inj hR ▸ hX
    · obtain ⟨Y, hY, hXY⟩ := own_slow hX
      obtain ⟨j, h1, h2, R, hR, hw⟩ := hl.rests _ _ Y hY
      exact Set.mem_biUnion (Set.mem_Iio.2 (by omega : j < s+1)) ⟨R, hR, hXY.trans hw⟩
  have lchain : ∀ X ∈ L, ∀ Y ∈ L, OneChain X Y := by
    have key : ∀ Y ∈ ownLocks k Φ v (r.notesFor b v s votes) (s + 1), OneChain (Φ v (s + 1)).final Y := fun Y hY =>
      (own_fits hY).elim (fun h => Or.inl (ha _ _ _ h)) Or.inr
    rintro X (rfl | hX) Y (rfl | hY)
    · exact Or.inl le_rfl
    · exact key Y hY
    · exact (key X hX).symm
    · obtain ⟨X', hX', h1⟩ := own_slow hX
      obtain ⟨Y', hY', h2⟩ := own_slow hY
      have down : ∀ {C D D' : B}, D' ≤ D → OneChain C D → OneChain C D' := fun hD hC => hC.elim (fun h1 => ht _ _ _ h1 hD) fun h1 => Or.inr (hD.trans h1)
      exact (down h1 (down h2 (hl.chain _ _ X' hX' Y' hY')).symm).symm
  let S : Set B := A ∩ (L ∪ {C | Majority size s votes votes C ∧ ∀ X ∈ L, OneChain C X})
  have hS : S.Finite := (flock.union (fmaj.subset fun C hC => hC.1)).subset fun _ h => h.2
  obtain ⟨H, hH⟩ := hS.exists_maximal ⟨(Φ v (s + 1)).final, hf _ _, Or.inl (Or.inl rfl)⟩
  have top : ∀ X ∈ S, OneChain X H → X ≤ H := fun X hX h => h.elim id fun h => hH.2 hX h
  have hfin : (Φ v (s + 1)).final ≤ H := ha _ _ _ hH.1.1
  have hLH : ∀ X ∈ L, OneChain X H := fun X hX => hH.1.2.elim (lchain X hX H) fun h => (h.2 X hX).symm
  refine ⟨H, hH.1.1, fun X hX => ?_, fun C hA hC hCL => top C ⟨hA, Or.inr ⟨hC, hCL⟩⟩ ?_, hH.1.2.imp id (·.1)⟩
  · rcases hX with rfl | hX'
    · exact hfin
    · rcases own_fits hX' with h | h
      · exact top X ⟨h, Or.inl (Or.inr hX')⟩ (hLH X (Or.inr hX'))
      · exact h.trans hfin
  · rcases hH.1.2 with h | h
    · exact hCL H h
    · have sub : ∀ C, support votes votes C ⊆ heard votes := fun C _ ⟨⟨X, hX, _⟩, _⟩ => ⟨X, hX⟩
      obtain ⟨x, ⟨⟨X, hX, hCX⟩, hv⟩, ⟨Y, hY, hDY⟩, -⟩ : (support votes votes C ∩ support votes votes H).Nonempty := by
        by_contra hn
        have h1 := hc.union s (support votes votes C) (support votes votes H)
        have h2 := hc.mono s _ _ (Set.union_subset (sub C) (sub H))
        rw [Set.not_nonempty_iff_eq_empty.1 hn, hc.empty] at h1
        have hH' := h.1
        unfold Majority at hC hH'; omega
      exact ht _ _ X hCX (hv X Y hX hY ▸ hDY)

end

/-! ### Without `KeepsUp`

One honest validator votes for `a`, and is then locked on it. The votes that it cast for genesis are
put on another branch `b`, which so gets ahead of `a`. From slot 4 on `a` is not allowed. -/

namespace Race

inductive Blk | g | a | b
  deriving DecidableEq
open Blk

instance : PartialOrder Blk where
  le x y := x = g ∨ x = y
  le_refl _ := Or.inr rfl
  le_trans x y z := by rintro (rfl | rfl) h; exacts [Or.inl rfl, h]
  le_antisymm x y := by rintro (rfl | rfl) (h | h) <;> simp_all
instance : OrderBot Blk where
  bot := g
  bot_le _ := Or.inl rfl
instance : Fintype Blk := ⟨{g, a, b}, fun x => by cases x <;> decide⟩
instance : DecidableRel (α := Blk) (· ≤ ·) := fun x y => inferInstanceAs (Decidable (x = g ∨ x = y))

def vote (s : Nat) : Blk := if 1 ≤ s ∧ s ≤ 3 then a else g
def votes (s : Nat) : Votes (Fin 1) Blk := {(0, vote s)}
def prop : Proposal (Fin 1) Blk := ⟨a, g, ∅⟩

def run : Run (Fin 1) Blk where
  voters _ := Set.univ
  others _ := ∅
  awake _ := Set.univ
  vote s _ := vote s
  seen _ s _ := votes s
  result _ s := some (vote s)
  received s _ := if s = 1 then {prop} else ∅
  leaders _ := ∅

def rec' : Record (Fin 1) Blk where
  height x := if x = b then 2 else 0
  final _ := none
  leaving x := if x = b then {(0, 1, g)} else ∅
  finalizing _ := ∅

def has (_ : Fin 1) (s : Nat) : Set Blk := if s ≤ 3 then {a} else {a, b}
def frame (_ : Fin 1) (s : Nat) : Frame Blk := ⟨g, if s ≤ 3 then {g, a} else {g, b}⟩

theorem major (s : Nat) (C : Blk) : Majority (fun _ A => A.ncard) s (votes s) (votes s) C ↔ C ≤ vote s := by
  have h1 : heard (votes s) = {0} := by ext v; simp [heard, votes, Fin.fin_one_eq_zero v]
  have h2 : ∀ v, v ∈ support (votes s) (votes s) C ↔ C ≤ vote s := by
    intro v
    obtain rfl := Fin.fin_one_eq_zero v
    simp [support, votes]
  unfold Majority
  dsimp only
  rw [h1, Set.ncard_singleton]
  by_cases h : C ≤ vote s
  · rw [show support (votes s) (votes s) C = {0} from Set.ext fun v => by simp [h2, h, Fin.fin_one_eq_zero v], Set.ncard_singleton]
    simp [h]
  · rw [show support (votes s) (votes s) C = ∅ from Set.ext fun v => by simp [h2, h], Set.ncard_empty]
    simp [h]

theorem view_eq (s : Nat) (v : Fin 1) : run.view oneProposal v s = votes s := Set.union_eq_self_of_subset_right fun _ h => h.1

/-- Every lock of the node is on genesis. -/
theorem lock_g {v : Fin 1} {n : Nat → Note (Fin 1) Blk} (hn : ∀ i, (n i).result = some (vote i)) {s : Nat} : ∀ X ∈ framedLocks 2 frame v n s, X = g := by
  rintro X (rfl | hX)
  · rfl
  obtain ⟨Y, ⟨j, h1, h2, h3, h4⟩, hXY⟩ := own_slow hX
  obtain ⟨R, hR, hY⟩ := h4 (j - 1) (by omega) (by omega)
  obtain ⟨R', hR', hY'⟩ := h4 j (by omega) le_rfl
  rw [hn] at hR hR'
  obtain rfl := Option.some.inj hR
  obtain rfl := Option.some.inj hR'
  have hfit := own_fits hX
  by_cases hs : s ≤ 3
  · have : vote (j - 1) = g := ite_eq_right (by omega)
    rw [this] at hY
    exact (hXY.trans hY).elim id id
  · have hab : X = g ∨ X = b := by
      rcases hfit with h | h
      · have h : X ∈ (if s ≤ 3 then ({g, a} : Set Blk) else {g, b}) := h
        rw [ite_eq_right hs] at h
        exact h
      · exact Or.inl (h.elim id id)
    refine hab.resolve_right fun hb => ?_
    have := hXY.trans hY'
    rw [hb] at this
    unfold vote at this
    split at this <;> revert this <;> decide

theorem own_g : (g : Blk) ∈ ownLocks 2 frame 0 (run.notes oneProposal 0) 3 :=
  own_iff.2 ⟨1, g, le_rfl, le_rfl, le_rfl, fun i _ _ => ⟨vote i, rfl, Or.inl rfl⟩, ((movedBy_le (fun _ => highestUpTo_le _) 1 g (Nat.zero_le _)).elim id id).symm⟩

theorem follows : Follows 2 run rec' has frame Set.univ where
  chain := {
    tree := by unfold Tree OneChain; decide
    start := fun _ _ => rfl
    genuine := fun v s d x X h => ⟨Or.inl trivial, fun _ => (Prod.mk.inj h).2⟩
    keeps := fun _ _ _ _ _ _ => subset_rfl
    joined := fun _ => subset_rfl
    results := fun s v _ C => by
      constructor
      · rintro (h | ⟨D, h, -, hD⟩)
        · exact ⟨_, rfl, Or.inl (h.elim id id)⟩
        · exact ⟨_, rfl, h.trans ((major s D).1 hD)⟩
      · rintro ⟨R, hR, h⟩
        obtain rfl := Option.some.inj hR
        exact Or.inr ⟨C, le_rfl, Or.inl rfl, (major s C).2 h⟩
    asleep := fun _ _ h => absurd trivial h
    onParent := fun s v Q hQ => by
      change Q ∈ (if s = 1 then _ else _) at hQ
      split at hQ
      · obtain rfl := hQ; exact lt_of_le_not_ge (Or.inl rfl) (by decide)
      · exact absurd hQ (Set.notMem_empty Q)
    votes := fun s v _ => by
      refine ⟨if s = 1 ∨ s = 2 then a else g, ⟨?_, fun X hX => ?_, fun C hA hC _ => ?_, ?_⟩, ?_⟩
      · change _ ∈ (if s + 1 ≤ 3 then ({g, a} : Set Blk) else {g, b})
        by_cases h : s = 1 ∨ s = 2
        · rw [ite_eq_left h, ite_eq_left (by omega)]; exact Or.inr rfl
        · rw [ite_eq_right h]; split <;> exact Or.inl rfl
      · exact Or.inl (lock_g (fun _ => rfl) X hX)
      · change Majority _ s (run.view oneProposal v s) (run.view oneProposal v s) C at hC
        rw [view_eq] at hC
        have hC := (major s C).1 hC
        have hA : C ∈ (if s + 1 ≤ 3 then ({g, a} : Set Blk) else {g, b}) := hA
        by_cases h : s = 1 ∨ s = 2
        · rwa [ite_eq_left h, ← show vote s = a from ite_eq_left (by omega)]
        · rw [ite_eq_right h]
          split at hA
          · rwa [show vote s = g from ite_eq_right (by omega)] at hC
          · rcases hA with rfl | rfl
            · exact le_rfl
            · unfold vote at hC; split at hC <;> revert hC <;> decide
      · by_cases h : s = 1 ∨ s = 2
        · refine Or.inr ?_
          rw [ite_eq_left h]
          change Majority _ s (run.view oneProposal v s) (run.view oneProposal v s) a
          rw [view_eq]
          exact (major s a).2 (Or.inr (ite_eq_left (by omega)).symm)
        · rw [ite_eq_right h]; exact Or.inl (Or.inl rfl)
      · rcases Nat.eq_zero_or_pos s with rfl | h0
        · exact Or.inl ⟨prop, rfl, rfl, rfl⟩
        · refine Or.inr ⟨fun Q hQ => ?_, ?_⟩
          · have hQ : (if s + 1 = 1 then _ else (∅ : Set (Proposal (Fin 1) Blk))) = {Q} := hQ
            rw [ite_eq_right (by omega)] at hQ
            exact absurd (hQ.superset rfl) (Set.notMem_empty Q)
          · change (if _ then a else g) = _
            by_cases h : s = 1 ∨ s = 2
            · rw [ite_eq_left h, ite_eq_left (by omega)]
            · rw [ite_eq_right h, ite_eq_right (by omega)]
    proposes := fun _ _ _ h => absurd h (Set.notMem_empty _) }
  finality := {
    tree := by unfold Tree OneChain; decide
    leave := fun x h h1 h2 => by
      change h < (if x = b then 2 else 0) at h2
      split at h2
      · rename_i hx
        subst hx
        obtain rfl : h = 1 := by omega
        refine ⟨g, Or.inl rfl, ?_⟩
        have : {v : Fin 1 | (v, 1, g) ∈ rec'.leaving b} = {0} := by
          ext v
          obtain rfl := Fin.fin_one_eq_zero v
          simp [rec']
        change 2 * Nat.card (Fin 1) ≤ 3 * {v : Fin 1 | (v, 1, g) ∈ rec'.leaving b}.ncard
        rw [this, Set.ncard_singleton]
        simp
      · omega
    finalize := fun _ _ _ h => absurd h (by simp [rec']) }
  frames v s := by
    refine ⟨Or.inl ⟨rfl, fun _ _ => rfl⟩, fun C => ?_⟩
    change C ∈ (if s ≤ 3 then ({g, a} : Set Blk) else {g, b}) ↔ C = g ∨ g ≤ C ∧ ∃ y ∈ (if s ≤ 3 then ({a} : Set Blk) else {a, b}), C ≤ y ∧
      ∀ y' ∈ (if s ≤ 3 then ({a} : Set Blk) else {a, b}), g ≤ y' → (if y' = b then 2 else 0) ≤ (if y = b then 2 else 0)
    split
    · cases C <;> simp [show ∀ x y : Blk, x ≤ y ↔ x = g ∨ x = y from fun _ _ => Iff.rfl]
    · cases C <;> simp [show ∀ x y : Blk, x ≤ y ↔ x = g ∨ x = y from fun _ _ => Iff.rfl]
  fromLocks x h T u _ hu := by
    change _ ∈ (if x = b then _ else _) at hu
    split at hu
    · obtain ⟨rfl, h2⟩ := Prod.mk.inj hu
      obtain ⟨-, rfl⟩ := Prod.mk.inj h2
      exact ⟨3, own_g⟩
    · exact absurd hu (Set.notMem_empty _)
  inTime v s x hx h T u _ hu := by
    change _ ∈ (if x = b then _ else _) at hu
    split at hu
    · rename_i hb
      subst hb
      obtain ⟨rfl, h2⟩ := Prod.mk.inj hu
      obtain ⟨-, rfl⟩ := Prod.mk.inj h2
      refine ⟨3, ?_, own_g⟩
      by_contra hs
      have hx : b ∈ (if s ≤ 3 then ({a} : Set Blk) else {a, b}) := hx
      rw [ite_eq_left (by omega)] at hx
      exact absurd hx (by decide)
    · exact absurd hu (Set.notMem_empty _)

end Race

theorem needsKeepsUp : NeedsKeepsUp := by
  have good : ∀ s, Race.run.Good (goldilocks 2 Race.frame).size s := fun s => ⟨fun x _ _ _ => Set.mem_singleton_iff.2 (Prod.ext (Fin.fin_one_eq_zero x) rfl), fun _ _ _ _ _ _ _ => subset_rfl,
    fun _ h => absurd h (Set.notMem_empty _), by
      change (∅ : Set (Fin 1)).ncard < (Set.univ : Set (Fin 1)).ncard
      rw [Set.ncard_empty, Set.ncard_univ]; simp⟩
  refine ⟨Fin 1, Race.Blk, inferInstance, inferInstance, inferInstance, Race.run, Race.rec', Race.has, Race.frame, Set.univ, Race.follows, by simp, fun h => ?_⟩
  have := (h 1 0 .a ⟨fun i _ => good i, Nat.zero_le _, Or.inl rfl⟩ ⟨⟨_, rfl, Or.inr rfl⟩, fun X hX => Or.inr (Or.inl (Race.lock_g (fun _ => rfl) X hX))⟩).1 4 (by omega) 0 trivial
  exact absurd this (by decide)

end Consensus.Layers.Steps.Framed
end

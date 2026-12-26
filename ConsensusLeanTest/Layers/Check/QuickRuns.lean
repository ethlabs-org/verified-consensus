module
public import ConsensusLeanTest.Layers.Check.QuickClaims
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card

@[expose] public section

/-! # Two runs with an optimistic lock

Not part of the design and not measured. The committee has 8 members. 0 to 4 are honest, and 5 to 7
are faulty. In slot 1 a faulty proposer sends block `b` to 0, 1 and 2, and `e` to 3 and 4. The
faulty members vote for both. Node 0 sees their votes for `b` in time and writes an optimistic lock.
In the first run all goes on well. In the second one (`l`) the votes of slot 2 are lost, and node 0
gets only faulty ones, for `e`. After that all votes are lost. -/

set_option linter.style.longLine false
set_option linter.unusedDecidableInType false
set_option synthInstance.maxSize 2000

namespace Consensus.Layers.Optimistic
open Chain Finality Framed Relation

namespace Runs8

inductive Blk | g | b | e
  deriving DecidableEq
open Blk
instance : Fintype Blk := ⟨{g, b, e}, fun x => by cases x <;> decide⟩
abbrev le (x y : Blk) : Prop := x = g ∨ x = y
instance : PartialOrder Blk where
  le := le
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
instance : DecidableRel (α := Blk) (· ≤ ·) := fun x y => inferInstanceAs (Decidable (le x y))
instance : OrderBot Blk where
  bot := g
  bot_le := by decide

abbrev N8 := Fin 8
abbrev card (p : N8 → Prop) [DecidablePred p] : Nat := (Finset.univ.filter p).card
theorem ncard_eq (p : N8 → Prop) [DecidablePred p] : ({x | p x} : Set N8).ncard = card p := by
  rw [Set.ncard_eq_toFinset_card']; congr 1; ext x; simp

abbrev up (v : N8) : Bool := v < 5
def voteAt (l : Bool) (q : Nat) (v : N8) : Blk := match q with
  | 0 => g
  | 1 => if v < 3 then b else e
  | 2 => b
  | 3 => if l ∧ v ≠ 0 then g else b
  | _ => if l then g else b
/-- The votes at node `v`, `d` delays after the start of a slot. -/
def S (l : Bool) (q : Nat) (v : N8) (d : Nat) (x : N8) (X : Blk) : Bool := decide (2 ≤ d) && match q with
  | 0 => decide (up x ∧ X = g)
  | 1 => decide (up x ∧ X = voteAt l 1 x ∨ ¬ up x ∧ (X = b ∧ (v = 0 ∨ 3 ≤ d) ∨ X = e ∧ 3 ≤ d))
  | 2 => if l then decide (v = 0 ∧ ¬ up x ∧ X = e) else decide (up x ∧ X = b)
  | _ => decide (¬ l ∧ up x ∧ X = b)
def res (l : Bool) (q : Nat) (v : N8) : Option Blk := match q with
  | 0 => some g
  | 1 => some g
  | 2 => if l then (if v = 0 then some e else Option.none) else some b
  | _ => if l then Option.none else some b
def hd (l : Bool) (q : Nat) (v : N8) : Blk := match q with
  | 0 => g
  | 1 => b
  | 2 => if l ∧ v ≠ 0 then g else b
  | _ => if l then g else b
def prop (v : N8) : Proposal N8 Blk := ⟨if v < 3 then b else e, g, full ∅ 0⟩

variable (l : Bool)

def run : Run N8 Blk where
  voters _ := {v | up v = true}
  others _ := {v | up v = false}
  up _ _ := {v | up v = true}
  vote s v := voteAt l (min s 4) v
  seen v s d := {x | S l (min s 3) v (min d 3) x.1 x.2 = true}
  has _ t := {X | X = g ∨ 5 ≤ t}
  root _ _ := ⊥
  early _ := ∅
  result v s := if up v = true then res l (min s 3) v else Option.none
  received s v := {R | R = prop v ∧ s = 1}
  leaders _ := ∅

/-- The optimistic lock of node 0. -/
def quick : Quick N8 Blk := fun v s d => {L | L = ⟨"fast", b, 3⟩ ∧ v = 0 ∧ s = 1 ∧ d = 2}

def record : Record N8 Blk := ⟨fun _ => 0, fun _ => Option.none, fun _ => ∅, fun _ => ∅⟩
def K (_ : N8) (t : Nat) : Known Blk := ⟨{X | X = g ∨ 5 ≤ t}, ⊥, Option.none⟩
abbrev Φ : N8 → Nat → Limits Blk := fun v t => (K v t).limits record
abbrev com (_ : Nat) : Set N8 := Set.univ
def rank (X : Blk) : Nat := match X with | g => 0 | b => 1 | e => 2
noncomputable abbrev P : Parts N8 Blk := goldilocks 2 2 com rank Φ (run l).domain quick

abbrev V (v : N8) (s d : Nat) : Votes N8 Blk := {x | S l (min s 3) v (min d 3) x.1 x.2 = true}

theorem tree : Tree Blk := by unfold Tree OneChain; decide

theorem look_eq (v s d t) : (run l).look v s d t = full (V l v s d) t := by
  refine congrArg (fun E => (⟨_, E, t⟩ : Look N8 Blk)) (Set.ext fun ⟨x, X⟩ => ⟨fun h => h.1, fun h => ⟨h, ?_, bot_le⟩⟩)
  change S l (min s 3) v (min d 3) x X = true at h
  have key : ∀ l, ∀ d ≤ 3, ∀ v x X, S l 0 v d x X = true → X = g := by decide +kernel
  have key' : ∀ l, ∀ q ≤ 3, ∀ d ≤ 3, ∀ v x X, S l q v d x X = true → 2 ≤ d := by decide +kernel
  have h2 := key' l _ (by omega) _ (by omega) v x X h
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact Or.inl (key l _ (by omega) v x X h)
  · exact Or.inr (by omega)

theorem view_eq (v s) : (run l).view twoProposals v s = full (V l v s 3) (4 * s + 5) := by
  have e : (run l).taken twoProposals v s = ∅ := Set.eq_empty_iff_forall_notMem.2 fun ⟨R, x⟩ ⟨h1, h2, _⟩ => by
    have h1 : (run l).received (s + 1) v = {R} := h1
    obtain ⟨h3, -⟩ : R ∈ (run l).received (s + 1) v := h1 ▸ rfl
    subst h3
    exact h2.elim
  unfold Run.view
  rw [e, look_eq]
  simp [full]

/-! ## What can be computed -/

abbrev hrd (q : Nat) (v : N8) (d : Nat) : Nat := card fun x => ∃ X, S l q v d x X = true
abbrev Once (q : Nat) (v : N8) (d : Nat) (x : N8) : Prop := ∀ X Y, S l q v d x X = true → S l q v d x Y = true → X = Y
abbrev sup (q : Nat) (v : N8) (d' d : Nat) (C : Blk) : Nat := card fun x => (∃ X, S l q v d' x X = true ∧ C ≤ X) ∧ Once l q v d x
abbrev sc (q : Nat) (v : N8) (d : Nat) (C : Blk) : Nat := card fun x => (∃ X Y, S l q v d x X = true ∧ S l q v d x Y = true ∧ X ≠ Y) ∨ (∃ X, S l q v d x X = true ∧ C ≤ X) ∧ Once l q v d x

theorem maj_iff {v s d' d C} (n : Nat) : Majority count n (V l v s d') (V l v s d) C ↔ hrd l (min s 3) v (min d 3) < 2 * sup l (min s 3) v (min d' 3) (min d 3) C := by
  unfold Majority hrd sup
  rw [← ncard_eq, ← ncard_eq]
  exact Iff.rfl
theorem score_eq {v s d t C} (n : Nat) : score count n (full (V l v s d) t) C = sc l (min s 3) v (min d 3) C := by
  unfold sc
  rw [← ncard_eq]
  exact rfl

theorem results_ok : ∀ l, ∀ q ≤ 3, ∀ v, up v = true → ∀ C, (hrd l q v 3 < 2 * sup l q v 2 3 C ↔ ∃ R, res l q v = some R ∧ C ≤ R) := by decide +kernel

theorem res_iff {v s C} (hv : up v = true) : Majority count s (V l v s 2) (V l v s 6) C ↔ ∃ R, res l (min s 3) v = some R ∧ C ≤ R := by
  rw [maj_iff]
  exact results_ok l (min s 3) (by omega) v hv C

/-! ## Locks -/

/-- The highest lock that a node can hold before the vote of slot `s + 1`. -/
abbrev cap (s : Nat) (v : N8) : Blk := if s = 0 then g else if l then (if v = 0 ∧ s < 3 then b else g) else b

theorem held_cap {v s} : ∀ L ∈ quick.held ((Today.locks count com 2 2).within Φ) (none.within Φ) twoProposals (run l) v s, L.block ≤ cap l s v := by
  intro L hL
  obtain ⟨h0, j, hj, ⟨E, ⟨rfl, rfl, rfl, -⟩, h1, h2⟩ | ⟨H, N, hN, h1, h2, h3⟩⟩ := held_own L hL
  · change L.last = 3 at h2
    refine h1.trans (le_of_eq ?_)
    unfold cap
    rw [ite_eq_right (by omega)]
    split
    · rw [ite_eq_left ⟨rfl, by omega⟩]
    · rfl
  refine h1.trans ?_
  have hr : ∀ i R, ((run l).notes v i).result = some R → res l (min i 3) v = some R := fun i R hR => by
    change (if up v = true then res l (min i 3) v else Option.none) = some R at hR
    split at hR
    · exact hR
    · cases hR
  obtain ⟨R, hR, h4⟩ := (Today.today_sound (Φ := Φ)).rests _ _ _ N hN h3
  have hR := hr j R hR
  unfold cap
  rw [ite_eq_right (by omega)]
  cases l
  · have key : ∀ q ≤ 3, ∀ v R, res false q v = some R → R ≤ b := by decide +kernel
    exact h4.trans (key _ (by omega) v R hR)
  · rw [ite_eq_left rfl]
    refine le_trans (?_ : N.block ≤ g) (Or.inl rfl)
    have low : ∀ q ≤ 1, ∀ v R, res true q v = some R → R ≤ g := by decide +kernel
    rcases Nat.lt_or_ge j 2 with h | h
    · exact h4.trans (low _ (by omega) v R hR)
    rcases hN with ⟨-, h5, -⟩ | ⟨-, -, -, ⟨⟨-, h5⟩, -⟩, -⟩
    · obtain ⟨R', hR', h6⟩ := h5.2 (j - 1) (by omega) (by omega)
      have hR' := hr _ R' hR'
      rcases h.eq_or_lt with rfl | h
      · exact h6.trans (low _ (by omega) v R' hR')
      · have key : ∀ v R, res true 3 v ≠ some R := by decide +kernel
        rw [show min j 3 = 3 by omega] at hR
        exact absurd hR (key v R)
    · -- less than half of the committee voted
      exfalso
      have h5 : (Set.univ : Set N8).ncard ≤ 2 * (support ((run true).look v j 2 (4 * j + 6)).resolved ((run true).seen v j 6) N.block).ncard := h5
      rw [look_eq] at h5
      change _ ≤ 2 * (support (V true v j 2) (V true v j 6) N.block).ncard at h5
      have e : (support (V true v j 2) (V true v j 6) N.block).ncard = sup true (min j 3) v 2 3 N.block := by unfold sup; rw [← ncard_eq]; exact rfl
      have key : ∀ q ≤ 3, 2 ≤ q → ∀ v C, 2 * sup true q v 2 3 C < 8 := by decide +kernel
      have := key (min j 3) (by omega) (by omega) v N.block
      rw [e, Set.ncard_univ] at h5
      simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at h5
      omega

theorem holds_cap {v s} : ∀ X ∈ (P l).holds (run l) v s, X ≤ cap l s v := by
  rintro _ ⟨L, hL | ⟨rfl, rfl, rfl, -⟩, rfl⟩
  · exact held_cap l L hL
  · cases l <;> decide
theorem binds_cap {v s St} : ∀ X ∈ (P l).binds (run l) v s St, X ≤ cap l s v := by
  intro X hX
  rcases binds_from hX with ⟨Y, hY, h⟩ | ⟨-, E, ⟨-, -, -, h⟩, -⟩
  · exact h.trans (holds_cap l Y hY)
  · omega
theorem vetoes_cap {v s} : ∀ X ∈ (P l).vetoes (run l) v s, X ≤ b := by
  intro X hX
  rcases vetoes_from hX with ⟨Y, hY, h⟩ | ⟨E, ⟨rfl, -⟩, h⟩
  · refine (h.trans (holds_cap l Y hY)).trans ?_
    unfold cap
    split
    · exact Or.inl rfl
    · split
      · split
        · exact le_rfl
        · exact Or.inl rfl
      · exact le_rfl
  · exact h

/-! ## Limits and heads -/

theorem stop_iff {v t C} : C ∈ (Φ v t).stop ↔ C = g ∨ 5 ≤ t :=
  ⟨fun h => h.1, fun h => ⟨h, bot_le, Or.inl fun _ _ => le_rfl⟩⟩
theorem fits {v t C} (h : C = g ∨ 5 ≤ t) : (Φ v t).Fits C := Or.inl ⟨bot_le, C, stop_iff.2 h, le_rfl⟩

abbrev cnt (q : Nat) (v : N8) (C : Blk) : Prop := hrd l q v 3 < 2 * sc l q v 3 C

/-- The walk of a voter ends at `H` if it starts there or can step there from genesis, and `H` has no child with enough votes. -/
theorem walk_end {v s : _} {L : Set Blk} {X H : Blk} (hX : IsGreatest (insert ⊥ L) X) (h1 : X = H ∨ X = g ∧ 1 ≤ s ∧ H ≠ g ∧ cnt l (min s 3) v H ∧ ∀ E, E ≠ g → E ≠ H → cnt l (min s 3) v E → sc l (min s 3) v 3 E < sc l (min s 3) v 3 H)
    (h2 : H = g → ∀ E, E ≠ g → ¬ cnt l (min s 3) v E) : let l' := (Φ v (4 * s + 5)).inside ((run l).domain v s)
    (byScore count rank l'.cross l'.stop s (full (V l v s 3) (4 * s + 5))).IsEnd (insert l'.root L) H := by
  intro l'
  have hc : ∀ C, (heard (V l v s 3)).ncard < 2 * score count s (full (V l v s 3) (4 * s + 5)) C ↔ cnt l (min s 3) v C := fun C => by
    rw [score_eq, show (heard (V l v s 3)).ncard = hrd l (min s 3) v (min 3 3) from ncard_eq _]
    exact Iff.rfl
  have dm : ∀ C : Blk, C = g ∨ 1 ≤ s → C ∈ (run l).domain v s := fun C h => ⟨h.imp id fun _ => by omega, Or.inl (h.imp id fun _ => by omega)⟩
  have st : ∀ C : Blk, C = g ∨ 1 ≤ s → C ∈ l'.stop := fun C h => ⟨stop_iff.2 (h.imp id fun _ => by omega), fun _ => dm C h⟩
  have cov : ∀ C : Blk, C ≠ g → g ⋖ C := by
    intro C hC
    refine ⟨lt_of_le_of_ne (Or.inl rfl) hC.symm, ?_⟩
    have key : ∀ C E : Blk, C ≠ g → g ≤ E → g ≠ E → E ≤ C → E = C := by decide +kernel
    exact fun E h1 h2 => h2.ne (key C E hC h1.le h1.ne h2.le)
  have up' : ∀ C E : Blk, C ≠ g → ¬ C ⋖ E := by
    intro C E hC h
    have key : ∀ C E : Blk, C ≠ g → C ≤ E → C = E := by decide +kernel
    exact h.1.ne (key C E hC h.1.le)
  have ends : (byScore count rank l'.cross l'.stop s (full (V l v s 3) (4 * s + 5))).children H = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun E hE => ?_
    by_cases hH : H = g
    · subst hH
      exact h2 rfl E (fun h => hE.1.1.ne h.symm) ((hc E).1 (hE.2.2 (st g (Or.inl rfl))))
    · exact up' H E hH hE.1
  refine ⟨X, hX, ?_, ends⟩
  rcases h1 with rfl | ⟨rfl, hs, hH, h3, h4⟩
  · exact .refl
  · refine .single ⟨⟨cov H hH, ⟨bot_le, H, st H (Or.inr hs), le_rfl⟩, fun _ => (hc H).2 h3⟩, fun E hE hne => Or.inl ?_⟩
    change score count s (full (V l v s 3) (4 * s + 5)) E < score count s (full (V l v s 3) (4 * s + 5)) H
    rw [score_eq, score_eq]
    exact h4 E (fun h => hE.1.1.ne h.symm) hne ((hc E).1 (hE.2.2 (st g (Or.inl rfl))))

/-- In the second run node 0 still has its lock when it votes in slot 3. -/
theorem lock_there : b ∈ (P true).binds (run true) 0 2 (full (V true 0 2 3) 13) := by
  have pull : ∀ {t} {L L' : Lock Blk}, 5 ≤ t → L.block = b → L'.block = b → ((Φ 0 t).pull L L').block = b := fun ht h h' =>
    (pull_eq (l := Φ 0 _) (fits (Or.inr ht)) (h.trans h'.symm).le).trans h
  have none' : ∀ s, ¬ (quick 0 (s + 2) 2).Nonempty := fun s ⟨L, h⟩ => by have := h.2.2.1; omega
  -- it joined the others at the count of slot 1
  obtain ⟨L, hL, hb⟩ : ∃ L ∈ quick.held ((Today.locks count com 2 2).within Φ) (none.within Φ) twoProposals (run true) 0 2, L.block = b := by
    classical
    set D := quick.diary 0 ((run true).diary twoProposals 0)
    set Λq := quick.beside ((Today.locks count com 2 2).within Φ) (none.within Φ) 0 D
    set M := (quick.storing (none.within Φ)).moves 0 1 (D.used 1) ⟨"fast", b, 3⟩
    have hM : M.block = b ∧ M.last = 3 := by
      have e : M = (none.within Φ).moves 0 1 (D.used 1) ⟨"fast", b, 3⟩ := ite_eq_right (none' 0)
      rw [e]
      exact ⟨pull (t := 9) (by omega) rfl rfl, rfl⟩
    have own : M ∈ (quick.storing (none.within Φ)).next 0 D 1 (quick 0 1 2) := by
      unfold Locks.next
      rw [ite_eq_left (show D.settles 1 from Or.inl (rfl : up 0 = true))]
      exact ⟨_, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
    refine ⟨Λq.trims 0 1 M, ⟨?_, hM.2.ge⟩, pull (t := 10) (by omega) hM.1 hM.1⟩
    unfold Locks.stored
    rw [ite_eq_right (show ¬ (D.notes 1).result = Option.none from fun h => by
      have h : (some g : Option Blk) = Option.none := h
      cases h)]
    exact ⟨M, Or.inr (Or.inl own), rfl⟩
  refine ⟨_, Or.inl ⟨L, hL, rfl⟩, pull (t := 13) (by omega) hb ?_⟩
  -- three opponents of eight are too few to give it up
  refine (highestUpTo_eq ?_).trans hb
  rw [hb]
  unfold Tolerated opponents
  change 2 * (({x | (∃ X, S true 2 0 3 x X = true ∧ ¬ (X ≤ b ∨ b ≤ X)) ∨ ∃ X Y, S true 2 0 3 x X = true ∧ S true 2 0 3 x Y = true ∧ X ≠ Y} : Set N8) ∩ Set.univ).ncard < (Set.univ : Set N8).ncard
  rw [Set.inter_univ, Set.ncard_univ, ncard_eq]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  decide +kernel

/-! ## The rules -/

/-- From `X` the walk of a voter ends at `H`. -/
def Goes8 (q : Nat) (v : N8) (X H : Blk) : Prop :=
  (X = H ∨ X = g ∧ 1 ≤ q ∧ H ≠ g ∧ cnt l q v H ∧ ∀ E, E ≠ g → E ≠ H → cnt l q v E → sc l q v 3 E < sc l q v 3 H) ∧ (H = g → ∀ E, E ≠ g → ¬ cnt l q v E)
instance (q v X H) : Decidable (Goes8 l q v X H) := by unfold Goes8; infer_instance
theorem heads_ok : ∀ l, ∀ q ≤ 3, ∀ v, up v = true → ∀ X, X ≤ cap l q v → (l = true ∧ q = 2 ∧ v = 0 → X = b) → Goes8 l q v X (hd l q v) := by decide +kernel

theorem cap_eq (s v) : cap l (min s 3) v = cap l s v := by
  unfold cap
  simp only [show min s 3 = 0 ↔ s = 0 by omega, show min s 3 < 3 ↔ s < 3 by omega]

theorem start {v s St} : ∃ X, IsGreatest (insert ⊥ ((P l).binds (run l) v s St)) X ∧ X ≤ cap l s v ∧ (b ∈ (P l).binds (run l) v s St → X = b) := by
  classical
  have below : ∀ X ∈ (P l).binds (run l) v s St, X = g ∨ X = b := fun X hX => by
    have h := binds_cap l X hX
    have key : ∀ X C : Blk, C = g ∨ C = b → X ≤ C → X = g ∨ X = b := by decide +kernel
    refine key X _ ?_ h
    unfold cap
    split
    · exact Or.inl rfl
    · split
      · split
        · exact Or.inr rfl
        · exact Or.inl rfl
      · exact Or.inr rfl
  by_cases hb : b ∈ (P l).binds (run l) v s St
  · refine ⟨b, ⟨Or.inr hb, ?_⟩, binds_cap l b hb, fun _ => rfl⟩
    rintro X (rfl | hX)
    · exact Or.inl rfl
    · exact (below X hX).elim (fun h => Or.inl h) fun h => h.le
  · refine ⟨g, ⟨Or.inl rfl, ?_⟩, Or.inl rfl, fun h => absurd h hb⟩
    rintro X (rfl | hX)
    · exact le_rfl
    · exact (below X hX).elim (fun h => h.le) fun h => absurd (h ▸ hX) hb

theorem head_ok {v : N8} (hv : up v = true) (s) : (run l).Head (P l) v s (full (V l v s 3) (4 * s + 5)) (hd l (min s 3) v) := by
  obtain ⟨X, h1, h2, h3⟩ := start l (v := v) (s := s) (St := full (V l v s 3) (4 * s + 5))
  obtain ⟨h4, h5⟩ := heads_ok l (min s 3) (by omega) v hv X (by rwa [cap_eq]) fun ⟨h4, h5, h6⟩ => h3 (by
    subst h4 h6
    obtain rfl : s = 2 := by omega
    exact lock_there)
  change (let L := forHead Φ (run l).domain v s (4 * s + 5); (byScore _ rank L.cross L.stop _ _).IsEnd (insert L.root _) _)
  rw [forHead_vote]
  exact walk_end l h1 (h4.imp id fun ⟨h, h', h''⟩ => ⟨h, by omega, h''⟩) h5

theorem cov : ∀ v, g ⋖ (prop v).block := by
  intro v
  have h : (prop v).block ≠ g := by revert v; decide +kernel
  refine ⟨lt_of_le_of_ne (Or.inl rfl) h.symm, fun E h1 h2 => ?_⟩
  have key : ∀ C E : Blk, C ≠ g → g ≤ E → g ≠ E → E ≤ C → E = C := by decide +kernel
  exact h2.ne (key _ E h h1.le h1.ne h2.le)

theorem follows : (run l).Follows (P l) where
  tree := tree
  start _ _ := rfl
  genuine v s d x X h := by
    change S l (min s 3) v (min d 3) x X = true at h
    refine ⟨?_, fun hx => ?_⟩
    · cases e : up x
      · exact Or.inr e
      · exact Or.inl e
    · have key : ∀ l, ∀ q ≤ 3, ∀ d ≤ 3, ∀ v x X, up x = true → S l q v d x X = true → X = voteAt l q x ∧ (q = 3 → X = voteAt l 4 x) := by decide +kernel
      obtain ⟨h1, h2⟩ := key l _ (by omega) _ (by omega) v x X hx h
      change X = voteAt l (min s 4) x
      rcases Nat.lt_or_ge s 4 with hs | hs
      · rwa [show min s 4 = min s 3 by omega]
      · rw [show min s 4 = 4 by omega]; exact h2 (by omega)
  before _ _ _ _ := subset_rfl
  keeps s d' _ v _ d hd := by
    rintro ⟨x, X⟩ h
    change S l (min s 3) v (min d 3) x X = true at h
    have key : ∀ l, ∀ q ≤ 3, ∀ d' ≤ 3, ∀ d ≤ d', ∀ v x X, S l q v d x X = true → S l q v d' x X = true := by decide +kernel
    exact key l _ (by omega) _ (by omega) _ (by omega) v x X h
  stores _ _ _ ht _ h := h.imp id fun h => h.trans ht
  roots _ _ := rfl
  climbs _ _ _ _ := le_rfl
  joined _ := subset_rfl
  results s v hv C := by
    change up v = true at hv
    rw [look_eq]
    refine ((exists_congr fun D => and_congr Iff.rfl ((and_iff_right bot_le).trans (res_iff l hv))).trans ?_)
    rw [show (run l).result v s = res l (min s 3) v from ite_eq_left hv]
    exact ⟨fun ⟨D, h1, R, h2, h3⟩ => ⟨R, h2, h1.trans h3⟩, fun ⟨R, h2, h3⟩ => ⟨C, le_rfl, R, h2, h3⟩⟩
  asleep s v hv := ite_eq_right hv
  onParent := by
    rintro s v _ ⟨rfl, rfl⟩
    exact ⟨(cov v).1, Or.inr le_rfl⟩
  votes s v hv := by
    refine ⟨_, by rw [show (P l).ballot = twoProposals from rfl, view_eq]; exact head_ok l hv s, ?_, fun h => h.elim⟩
    change (∃ R ∈ (run l).open (P l) v s, R.parent = _ ∧ _) ∨ _
    by_cases h : s = 0
    · subst h
      refine Or.inl ⟨prop v, ⟨⟨rfl, rfl⟩, ?_⟩, rfl, rfl⟩
      change (prop v).block ∈ (forHead Φ (run l).domain v 0 5).cross
      rw [show forHead Φ (run l).domain v 0 5 = _ from forHead_vote]
      exact ⟨bot_le, _, ⟨stop_iff.2 (Or.inr le_rfl), fun _ => ⟨Or.inr le_rfl, Or.inr ⟨prop v, ⟨rfl, rfl⟩, le_rfl⟩⟩⟩, le_rfl⟩
    · refine Or.inr ⟨fun R hR => absurd hR.1.2 (by omega), ?_⟩
      have key : ∀ l, ∀ q ≤ 3, 1 ≤ q → ∀ v, up v = true → voteAt l (q + 1) v = hd l q v := by decide +kernel
      change voteAt l (min (s + 1) 4) v = _
      rw [show min (s + 1) 4 = min s 3 + 1 by omega]
      exact key l _ (by omega) (by omega) v hv
  proposes _ _ _ h := h.elim

/-- Three quarters are only at node 0 in slot 1, for `b`. -/
theorem three {v s d t C} (hd : d = 1 ∨ d = 2) (h : ThreeQuarters count com (s + 1) ((run l).look v (s + 1) d t) C) : v = 0 ∧ s = 0 ∧ d = 2 ∧ C ≤ b := by
  rw [look_eq] at h
  have e : (backers (full (V l v (s + 1) d) t) C ∩ com (s + 1)).ncard = card fun x => ∃ X, S l (min (s + 1) 3) v (min d 3) x X = true ∧ C ≤ X := by
    rw [← ncard_eq, Set.inter_univ]; exact rfl
  have h : 3 * (Set.univ : Set N8).ncard ≤ 4 * (backers (full (V l v (s + 1) d) t) C ∩ com (s + 1)).ncard := h
  rw [e, Set.ncard_univ] at h
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at h
  have key : ∀ l, ∀ q ≤ 3, 1 ≤ q → ∀ d ≤ 2, 1 ≤ d → ∀ v C, 24 ≤ 4 * card (fun x => ∃ X, S l q v d x X = true ∧ C ≤ X) → v = 0 ∧ q = 1 ∧ d = 2 ∧ C ≤ b := by decide +kernel
  obtain ⟨h1, h2, h3, h4⟩ := key l (min (s + 1) 3) (by omega) (by omega) (min d 3) (by omega) (by omega) v C h
  exact ⟨h1, by omega, by omega, h4⟩

theorem rule : quick.Rule ((Today.locks count com 2 2).within Φ) (none.within Φ) count com (addsUp 2 2) (fun v t => (Φ v t).Fits) twoProposals (run l) where
  members _ := Set.subset_univ _
  direct := by rintro s v _ ⟨rfl, rfl⟩; exact cov v
  start v d := Set.eq_empty_iff_forall_notMem.2 fun L h => by have := h.2.2.1; omega
  grows v s L h := by have := h.2.2.2; omega
  may := by
    rintro v s d - L ⟨rfl, rfl, h1, rfl⟩
    obtain rfl : s = 0 := by omega
    have e : quick.held ((Today.locks count com 2 2).within Φ) (none.within Φ) twoProposals (run l) 0 0 = ∅ := rfl
    have e' : quick 0 0 2 = ∅ := Set.eq_empty_iff_forall_notMem.2 fun L h => by have := h.2.2.1; omega
    refine ⟨rfl, ?_, ⟨6, by omega, by omega, ?_⟩, fun M hM => ?_, fun M hM => ?_⟩
    · dsimp only
      rw [e, e', Set.union_empty]
      unfold addsUp
      dsimp only
      rw [ite_eq_right]
      · rfl
      · rintro ⟨_, L, h, -⟩
        exact h
    · rw [look_eq]
      change 3 * (Set.univ : Set N8).ncard ≤ 4 * (backers (full (V l 0 1 2) 6) b ∩ Set.univ).ncard
      rw [Set.inter_univ, Set.ncard_univ, show (backers (full (V l 0 1 2) 6) b).ncard = card fun x => ∃ X, S l 1 0 2 x X = true ∧ b ≤ X by rw [← ncard_eq]; exact rfl]
      simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
      have key : ∀ l, 3 * 8 ≤ 4 * card fun x => ∃ X, S l 1 0 2 x X = true ∧ b ≤ X := by decide +kernel
      exact key l
    · rw [hM.1]; exact Or.inl le_rfl
    · rw [ite_eq_right (by omega), e, e'] at hM
      rcases hM with ⟨_, ⟨_, h, _⟩, _⟩ | ⟨_, ⟨_, h, _⟩, _⟩ <;> exact h.elim
  must := by
    intro v s d hd _ _ C _ h _ _ _
    obtain ⟨rfl, rfl, rfl, h4⟩ := three l hd h
    exact ⟨_, ⟨rfl, rfl, rfl, rfl⟩, h4⟩
  order s := ⟨fun _ => 0, fun v _ x _ h => by
    have h : S l (min s 3) v 1 x ((run l).vote s x) = true := h
    have key : ∀ l, ∀ q ≤ 3, ∀ v x X, S l q v 1 x X = false := by decide +kernel
    rw [key l _ (by omega)] at h
    cases h⟩

theorem runs : Optimistic.Runs 2 2 com rank (run l) record (fun _ => Option.none) K Set.univ quick where
  ranks := by intro X Y; revert X Y; decide
  chain := follows l
  quick := rule l
  finality := ⟨tree, fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => by cases h⟩
  tied := {
    grows := fun _ _ _ => le_rfl
    justifies := fun _ _ _ h => by cases h
    same := fun _ _ => rfl
    knows := ⟨fun _ _ => Set.toFinite _, fun _ _ _ hb _ ha => hb.elim (fun h => Or.inl (le_bot_iff.1 (ha.trans h.le))) Or.inr⟩
    genesis := fun _ _ => Or.inl rfl
    root := fun _ _ => Or.inl rfl
    pair := fun _ _ _ h => by cases h
    signed := fun _ _ _ _ _ _ _ _ h => h.elim }
  finalizes := fun _ _ _ _ _ _ _ _ h => h.elim
  reaches := by
    rintro s - v ⟨L, -, rfl, rfl, -⟩ w -
    refine ⟨fun x X hX => Or.inl ?_, fun _ hb _ => hb.imp id fun h => by omega⟩
    have key : ∀ l, ∀ w x X, S l 1 0 2 x X = true → S l 1 w 3 x X = true := by decide +kernel
    exact key l w x X hX
  enough := by simp

theorem few : Today.FewOthers com (run l) := fun s => by
  change 2 * ({x | up x = false} : Set N8).ncard < (Set.univ : Set N8).ncard
  rw [ncard_eq, Set.ncard_univ]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

theorem good {s : Nat} (hs : l = false ∨ s < 2) : (run l).Good (P l).toCount s where
  arrive x hx v hv := by
    change up x = true at hx
    change up v = true at hv
    change S l (min s 3) v 2 x (voteAt l (min s 4) x) = true
    have key : ∀ l, ∀ q ≤ 3, l = false ∨ q < 2 → ∀ v x, up x = true → S l q v 2 x (voteAt l q x) = true ∧ (q = 3 → S l q v 2 x (voteAt l 4 x) = true) := by decide +kernel
    obtain ⟨h1, h2⟩ := key l (min s 3) (by omega) (hs.imp id fun h => by omega) v x hx
    rcases Nat.lt_or_ge s 4 with h | h
    · rwa [show min s 4 = min s 3 by omega]
    · rw [show min s 4 = 4 by omega]; exact h2 (by omega)
  blocks x _ v _ _ := by
    rcases Nat.eq_zero_or_pos s with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (by omega)
  majority := by
    change ({x | up x = false} : Set N8).ncard < ({x | up x = true} : Set N8).ncard
    rw [ncard_eq, ncard_eq]; decide
  relay d h1 h2 v _ w _ _ := by
    refine ⟨fun x X hX => Or.inl ?_, fun _ hb _ => hb.imp id fun h => by omega⟩
    change S l (min s 3) v (min d 3) x X = true at hX
    change S l (min s 3) w (min (d + 1) 3) x X = true
    have key : ∀ l, ∀ q ≤ 3, l = false ∨ q < 2 → ∀ d ≤ 3, ∀ v w x X, S l q v d x X = true → S l q w 3 x X = true := by decide +kernel
    rw [show min (d + 1) 3 = 3 by omega]
    exact key l _ (by omega) (hs.imp id fun h => by omega) _ (by omega) v w x X hX
  earlier i hi _ _ _ _ _ := Or.inr (by omega)
  proposal _ h := h.elim

end Runs8

open Runs8 in
theorem countStopsBelow : CountStopsBelow := by
  refine ⟨N8, Blk, inferInstance, inferInstance, inferInstance, 2, 2, com, rank, run false, record, _, K, Set.univ, quick, le_rfl, runs false, few false, fun i => good false (Or.inl rfl),
    1, 0, .b, (rfl : up 0 = true), ⟨_, ⟨rfl, rfl, rfl, rfl⟩, le_rfl⟩, ?_, ⟨3, (rfl : up 3 = true), by unfold OneChain; decide +kernel⟩, fun x _ => (le_rfl : Blk.b ≤ .b), fun w hw => ⟨⟨.b, Or.inl (ite_eq_left hw), le_rfl⟩, fun X hX => Or.inr (vetoes_cap false X hX)⟩⟩
  rintro w hw ⟨⟨R, hR, h⟩, -⟩
  have e : (run false).result w 1 = some .g := ite_eq_left hw
  rcases hR with hR | ⟨hR, -⟩
  · obtain rfl := Option.some.inj (e.symm.trans hR)
    exact absurd h (by decide)
  · rw [e] at hR; cases hR

open Runs8 in
theorem lockMatters : LockMatters := by
  refine ⟨N8, Blk, inferInstance, inferInstance, inferInstance, 2, 2, com, rank, run true, record, _, K, Set.univ, quick, le_rfl, runs true, few true,
    1, fun i hi => good true (Or.inr (by omega)), 0, (rfl : up 0 = true), _, ⟨rfl, rfl, rfl, rfl⟩, (by decide +kernel : Blk.b ≤ voteAt true 3 0), fun H hH => ?_⟩
  rw [show (P true).ballot = twoProposals from rfl, view_eq] at hH
  -- from genesis the walk goes to the other block
  have g0 : IsGreatest (insert ⊥ {X ∈ (P true).binds (run true) 0 2 (full (V true 0 2 3) 13) | ¬ Blk.b ≤ X}) Blk.g := by
    refine ⟨Or.inl rfl, ?_⟩
    rintro X (rfl | ⟨hX, hn⟩)
    · exact le_rfl
    · have key : ∀ X : Blk, X ≤ .b → ¬ Blk.b ≤ X → X ≤ .g := by decide +kernel
      exact key X (binds_cap true X hX) hn
  have h1 := walk_end true (v := 0) (s := 2) (H := .e) g0 (Or.inr ⟨rfl, by omega, by decide, by decide +kernel, by decide +kernel⟩) (by decide)
  have hH : (let L := forHead Φ (run true).domain 0 2 13; (byScore count rank L.cross L.stop 2 (full (V true 0 2 3) 13)).IsEnd (insert L.root {X ∈ (P true).binds (run true) 0 2 (full (V true 0 2 3) 13) | ¬ Blk.b ≤ X}) H) := hH
  rw [show forHead Φ (run true).domain 0 2 13 = _ from forHead_vote (s := 2)] at hH
  obtain ⟨X, hX, h2, h3⟩ := hH
  obtain ⟨X', hX', h4, h5⟩ := h1
  obtain rfl := hX.unique hX'
  obtain rfl := ends_unique h2 h4 h3 h5 (fun _ _ => rfl) fun _ _ _ => Iff.rfl
  unfold OneChain
  decide

end Consensus.Layers.Optimistic
end

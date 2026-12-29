module
public import ConsensusLeanLayers.Check.QuickClaims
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

def record : Record N8 Blk := ⟨fun _ => 0, fun _ => Option.none, fun _ => ∅, fun _ => ∅⟩
def K (_ : N8) (t : Nat) : Known Blk := ⟨{X | X = g ∨ 5 ≤ t}, ⊥, Option.none⟩
abbrev Φ : N8 → Nat → Limits Blk := fun v t => (K v t).limits record
/-- Node 0 confirms `b` early, with all votes that it has 2 delays into slot 1. -/
def early : Write N8 Blk := ⟨b, full {x | S l 1 0 2 x.1 x.2 = true} 6, Φ 0 6⟩
def quick : Quick N8 Blk := fun v s d => if v = 0 ∧ s = 1 ∧ d = 2 then [early l] else []
theorem quick_mem {v s d w} (h : w ∈ quick l v s d) : w = early l ∧ v = 0 ∧ s = 1 ∧ d = 2 := by
  unfold quick at h
  split at h
  · rename_i h'; exact ⟨List.mem_singleton.1 h, h'⟩
  · cases h
theorem quick_all {v s w} (h : w ∈ (quick l).all v s) : w = early l ∧ v = 0 ∧ s = 1 :=
  (List.mem_append.1 h).elim (fun h => by have := (quick_mem l h).2.2.2; omega) fun h => let ⟨h1, h2, h3, _⟩ := quick_mem l h; ⟨h1, h2, h3⟩
theorem quick_there : early l ∈ (quick l).all 0 1 := List.mem_append_right _ (List.mem_singleton.2 rfl)
abbrev com (_ : Nat) : Set N8 := Set.univ
def rank (X : Blk) : Nat := match X with | g => 0 | b => 1 | e => 2
noncomputable abbrev P : Parts N8 Blk := goldilocks 2 2 com rank Φ (run l).domain (quick l)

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

/-- A lock from a count is on a block that `cap` allows, whatever the node confirmed early. -/
theorem written_cap {v s j : _} {H} {N : Lock Blk} (hj : j < s) (hN : N ∈ (Today.locks count com 2 2).writes j (fun i _ => (run l).notes v i) H) (h3 : j + 2 ≤ N.last) : N.block ≤ if l then g else b := by
  have hr : ∀ i R, ((run l).notes v i).result = some R → res l (min i 3) v = some R := fun i R hR => by
    change (if up v = true then res l (min i 3) v else Option.none) = some R at hR
    split at hR
    · exact hR
    · cases hR
  obtain ⟨R, hR, h4⟩ := (Today.today_sound (Φ := Φ)).rests _ _ _ N hN h3
  have hR := hr j R hR
  cases l
  · have key : ∀ q ≤ 3, ∀ v R, res false q v = some R → R ≤ b := by decide +kernel
    exact h4.trans (key _ (by omega) v R hR)
  · change N.block ≤ g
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

variable {l} in
theorem cap_ge {s v} (hs : s ≠ 0) : (if l then g else b) ≤ cap l s v := by
  unfold cap
  rw [ite_eq_right hs]
  cases l
  · exact le_rfl
  · exact Or.inl rfl
theorem lock_cap {v s} : ∀ L ∈ (Quick.stock (Today.locks count com 2 2) Φ (Fresh.fast 2 2) (quick l) twoProposals (run l) v s).older, L.block ≤ cap l s v := by
  intro L hL
  obtain ⟨h0, j, hj, ⟨w, hw, h1, H, h2⟩ | ⟨H, N, hN, h1, h2, h3⟩⟩ := (stock_own s).1 L hL
  · obtain ⟨rfl, rfl, rfl⟩ := quick_all l hw
    have := FastLocks.addsUpWithin Blk 2 2 1 H
    refine h1.trans (le_of_eq ?_)
    change b = _
    unfold cap
    rw [ite_eq_right (by omega)]
    split
    · rw [ite_eq_left ⟨rfl, by omega⟩]
    · rfl
  · exact (h1.trans (written_cap l hj hN h3)).trans (cap_ge (by omega))
theorem few : Today.FewOthers com (run l) := fun s _ => by
  change 2 * ({x | up x = false} : Set N8).ncard < (Set.univ : Set N8).ncard
  rw [ncard_eq, Set.ncard_univ]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  decide
theorem holds_cap {v s} : ∀ X ∈ (wide 2 2 com rank Φ (run l).domain (quick l)).holds (run l) v s, X ≤ cap l s v := by
  have one : ∀ {w}, w ∈ (quick l).all v s → w.block ≤ cap l s v := fun hw => by
    obtain ⟨rfl, rfl, rfl⟩ := quick_all l hw
    change b ≤ _
    cases l <;> decide
  rintro _ (⟨L, (hL | hL) | hL, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨h, -⟩)
  · exact lock_cap l L hL
  · obtain ⟨w, hw, h, -⟩ := (stock_own s).2 L hL
    exact h.trans (one hw)
  · rw [stock_new] at hL; exact hL.elim
  · exact one hw
  · exact absurd (few l (s + 1) (Nat.zero_le _)) (not_lt.2 h)
theorem binds_cap {v s St} : ∀ X ∈ (P l).binds (run l) v s St, X ≤ cap l s v := by
  intro X hX
  rcases binds_from hX with ⟨Y, hY, h⟩ | ⟨-, w, hw, -⟩
  · exact h.trans (holds_cap l Y hY)
  · have := (quick_mem l hw).2.2.2; omega
theorem vetoes_cap {v s} : ∀ X ∈ (P l).vetoes (run l) v s, X ≤ b := by
  intro X hX
  rcases vetoes_from hX with ⟨Y, hY, h⟩ | ⟨w, hw, h⟩
  · refine (h.trans (holds_cap l Y hY)).trans ?_
    unfold cap
    split
    · exact Or.inl rfl
    · split
      · split
        · exact le_rfl
        · exact Or.inl rfl
      · exact le_rfl
  · obtain ⟨rfl, -⟩ := quick_all l hw
    exact h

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
  have last : ∀ H : Set (Lock Blk), H = ∅ → addsUp 2 2 1 H = 3 := by
    rintro _ rfl
    unfold addsUp
    dsimp only
    rw [ite_eq_right]
    · rfl
    · rintro ⟨_, L, h, -⟩
      exact h
  have some' : ∀ s ≤ 1, (run true).result 0 s ≠ Option.none := fun s hs h => by
    have key : ∀ q ≤ 1, res true q 0 ≠ Option.none := by decide +kernel
    exact key (min s 3) (by omega) h
  have none' : ∀ s d, quick true 0 (s + 2) d = [] := fun s d => ite_eq_right (by omega)
  -- in slot 1 it is an optimistic one
  obtain ⟨L, hL, hb, hl⟩ : ∃ L ∈ (Quick.stock (Today.locks count com 2 2) Φ (Fresh.fast 2 2) (quick true) twoProposals (run true) 0 1).recent, L.block = b ∧ L.last = 3 := by
    classical
    set A := Quick.after (Today.locks count com 2 2) Φ (Fresh.fast 2 2) (quick true) twoProposals (run true) 0 0 ⟨∅, ∅, ∅⟩ with hA
    have e1 : A.older = ∅ := Set.eq_empty_iff_forall_notMem.2 fun L hL => let ⟨_, h, _⟩ := after_older L hL; h
    have e2 : A.recent = ∅ := Set.eq_empty_iff_forall_notMem.2 fun L hL => let ⟨_, h, _⟩ := after_recent L hL; h
    set T := A.stored (Φ 0 6)
    have e3 : addsUp 2 2 1 (T.older ∪ T.recent) = 3 := last _ (by
      change _ '' A.older ∪ _ '' A.recent = ∅
      rw [e1, e2, Set.image_empty, Set.union_empty])
    set M := (Φ 0 6).pull ⟨"fast", b, addsUp 2 2 1 (T.older ∪ T.recent)⟩ ⟨"fast", b, addsUp 2 2 1 (T.older ∪ T.recent)⟩
    have hM : M ∈ (atCount 2 2 com Φ (quick true) (run true) 0 0).new := Or.inr ⟨_, rfl, rfl⟩
    have hb : M.block = b := pull (t := 6) (by omega) rfl rfl
    have hl : M.last = 3 := e3
    refine ⟨(Φ 0 6).pull M M, ⟨?_, le_of_lt (lt_of_lt_of_eq (by decide : 2 < 3) hl.symm)⟩, pull (t := 6) (by omega) hb hb, hl⟩
    change _ ∈ (kept 2 2 com Φ (quick true) (run true) 0 0).new
    unfold kept
    rw [ite_eq_right (some' 0 (by omega))]
    exact ⟨M, hM, rfl⟩
  -- it joins the others at the count of slot 1
  obtain ⟨L, hL, hb⟩ : ∃ L ∈ (Quick.stock (Today.locks count com 2 2) Φ (Fresh.fast 2 2) (quick true) twoProposals (run true) 0 2).older, L.block = b := by
    classical
    have hM : (Φ 0 9).pull L L ∈ (atCount 2 2 com Φ (quick true) (run true) 0 1).recent := by
      unfold atCount
      rw [show quick true 0 (1 + 1) 2 = [] from none' 0 2]
      change _ ∈ (if (0 : N8) ∈ (run true).up 1 5 then _ else _ : Stock Blk).recent
      rw [ite_eq_left (show (0 : N8) ∈ (run true).up 1 5 from (rfl : up 0 = true))]
      refine ⟨L, ?_, rfl⟩
      unfold Quick.ready
      rw [show quick true 0 (1 + 1) 1 = [] from none' 0 1]
      exact hL
    have hb' := pull (t := 9) (by omega) hb hb
    refine ⟨(Φ 0 10).pull ((Φ 0 9).pull L L) ((Φ 0 9).pull L L), ⟨Or.inl (Or.inr ?_), hl.ge⟩, pull (t := 10) (by omega) hb' hb'⟩
    change _ ∈ (kept 2 2 com Φ (quick true) (run true) 0 1).recent
    unfold kept
    rw [ite_eq_right (some' 1 le_rfl)]
    exact ⟨_, hM, rfl⟩
  have hL : L ∈ (if (13 : Nat) = 4 * 2 + 5 then Quick.ready (Fresh.fast 2 2) (quick true) 0 2 (Quick.stock (Today.locks count com 2 2) Φ (Fresh.fast 2 2) (quick true) twoProposals (run true) 0 2)
      else Quick.stock (Today.locks count com 2 2) Φ (Fresh.fast 2 2) (quick true) twoProposals (run true) 0 2).older := by
    rw [ite_eq_left rfl]
    unfold Quick.ready
    rw [show quick true 0 (2 + 1) 1 = [] from none' 1 1]
    exact hL
  refine ⟨_, Or.inl (Or.inl ⟨L, hL, rfl⟩), pull (t := 13) (by omega) hb ?_⟩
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

theorem early_three : ThreeQuarters count com 1 (early l).votes b := by
  change 3 * (Set.univ : Set N8).ncard ≤ 4 * (backers (full (V l 0 1 2) 6) b ∩ Set.univ).ncard
  rw [Set.inter_univ, Set.ncard_univ, show (backers (full (V l 0 1 2) 6) b).ncard = card fun x => ∃ X, S l 1 0 2 x X = true ∧ b ≤ X by rw [← ncard_eq]; exact rfl]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  have key : ∀ l, 3 * 8 ≤ 4 * card fun x => ∃ X, S l 1 0 2 x X = true ∧ b ≤ X := by decide +kernel
  exact key l

theorem rule : (quick l).Rule (Today.locks count com 2 2) Φ (Fresh.fast 2 2) count com twoProposals (run l) where
  members _ := Set.subset_univ _
  direct := by rintro s v _ ⟨rfl, rfl⟩; exact cov v
  start v d := ite_eq_right (by omega)
  genuine v s w hw := by
    obtain ⟨rfl, rfl, rfl⟩ := quick_all l hw
    exact ⟨subset_rfl, fun x X h => (follows l).genuine 0 1 2 x X h⟩
  own v s d _ w hw := by
    obtain ⟨rfl, rfl, rfl, rfl⟩ := quick_mem l hw
    exact fun _ h => h
  may v s := by
    have h1 : quick l v (s + 1) 1 = [] := ite_eq_right (by omega)
    refine ⟨by rw [h1]; trivial, ?_⟩
    by_cases h : v = 0 ∧ s = 0
    · obtain ⟨rfl, rfl⟩ := h
      refine (⟨⟨bot_le, early_three l, fun M hM => ?_⟩, trivial⟩ : Stock.AllowsAll count com (Fresh.fast 2 2) 1 _ [early l])
      obtain (hM | hM) | hM := hM <;> obtain ⟨L, hL, -⟩ := store_from hM
      · obtain ⟨_, h, _⟩ := after_older L hL; exact h.elim
      · obtain ⟨_, h, _⟩ := after_recent L hL; exact h.elim
      · obtain ⟨w, hw, -⟩ := after_new rfl L hL; rw [h1] at hw; cases hw
    · rw [show quick l v (s + 1) 2 = [] from ite_eq_right fun h' => h ⟨h'.1, by omega⟩]
      trivial
  must := by
    intro v s _ _ C _ h _ _
    obtain ⟨rfl, rfl, -, h4⟩ := three l (Or.inr rfl) h
    exact ⟨early l, quick_there l, h4⟩
  order s := ⟨fun _ => 0, fun v _ w hw => by have := (quick_mem l hw).2.2.2; omega⟩

theorem runs : Optimistic.Runs 2 2 com rank (run l) record (fun _ => Option.none) K Set.univ (quick l) where
  ranks := by intro X Y; revert X Y; decide
  chain := follows l
  quick := rule l
  moments := by
    rintro v s d - w hw
    obtain ⟨rfl, rfl, rfl, rfl⟩ := quick_mem l hw
    refine ⟨K 0 6, ⟨⟨fun X h => h.imp id fun _ => by omega, subset_rfl⟩, fun _ _ _ _ => Or.inr (by omega), ⟨le_rfl, le_rfl⟩, Or.inl rfl, fun _ h => by cases h⟩, rfl, ?_⟩
    exact Set.ext fun x => ⟨fun h => ⟨h, Or.inr (by omega), bot_le⟩, fun h => h.1⟩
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
  first := fun _ _ _ _ _ _ _ _ _ h => h.elim
  finalizes := fun _ _ _ _ _ _ _ _ h => h.elim
  enough := by simp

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

theorem good' {s : Nat} (hs : l = false ∨ s < 2) : ((quick l).outcome (P l) (run l)).good s := by
  refine ⟨good l hs, fun v w hw u _ => ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ := quick_all l hw
  have key : ∀ l, ∀ w x X, S l 1 0 2 x X = true → S l 1 w 3 x X = true := by decide +kernel
  exact ⟨fun x X hX => Or.inl (key l u x X hX), fun x _ _ => Or.inr (by omega)⟩

end Runs8

open Runs8 in
theorem countStopsBelow : CountStopsBelow := by
  refine ⟨N8, Blk, inferInstance, inferInstance, inferInstance, 2, 2, com, rank, run false, record, _, K, Set.univ, quick false, le_rfl, runs false, few false, fun i => good' false (Or.inl rfl),
    1, 0, .b, (rfl : up 0 = true), ⟨early false, quick_there false, le_rfl⟩, ?_, ⟨3, (rfl : up 3 = true), by unfold OneChain; decide +kernel⟩, fun x _ => (le_rfl : Blk.b ≤ .b), fun w hw => ⟨⟨.b, Or.inl (ite_eq_left hw), le_rfl⟩, fun X hX => Or.inr (vetoes_cap false X hX)⟩⟩
  rintro w hw ⟨⟨R, hR, h⟩, -⟩
  have e : (run false).result w 1 = some .g := ite_eq_left hw
  rcases hR with hR | ⟨hR, -⟩
  · obtain rfl := Option.some.inj (e.symm.trans hR)
    exact absurd h (by decide)
  · rw [e] at hR; cases hR

open Runs8 in
theorem lockMatters : LockMatters := by
  refine ⟨N8, Blk, inferInstance, inferInstance, inferInstance, 2, 2, com, rank, run true, record, _, K, Set.univ, quick true, le_rfl, runs true, few true,
    1, fun i hi => good' true (Or.inr (by omega)), 0, (rfl : up 0 = true), early true, quick_there true, (by decide +kernel : Blk.b ≤ voteAt true 3 0), fun q' h0 h1 => ?_⟩
  rw [show (P true).ballot = twoProposals from rfl, view_eq]
  intro P'
  have none' : ∀ i d, q' 0 i d = [] := fun i d => by
    by_cases hi : i = 1
    · subst hi; exact h0 d
    · rw [h1 i hi]; exact ite_eq_right (by omega)
  -- without the early confirmation it holds no lock, and from genesis the walk goes to the other block
  have g0 : IsGreatest (insert ⊥ (P'.binds (run true) 0 2 (full (V true 0 2 3) 13))) Blk.g := by
    refine ⟨Or.inl rfl, ?_⟩
    rintro X (rfl | hX)
    · exact le_rfl
    have low : ∀ {w s}, w ∉ q'.all 0 s := fun hw => (List.mem_append.1 hw).elim (fun h => by rw [none'] at h; cases h) fun h => by rw [none'] at h; cases h
    rcases binds_from (committee := com) (rank := rank) (Φ := Φ) (dom := (run true).domain) (q := q') hX with ⟨Y, hY, h⟩ | ⟨-, w, hw, -⟩
    · refine h.trans ?_
      obtain ⟨L, (hL | hL) | hL, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨-, w, hw, rfl⟩ := hY
      · obtain ⟨-, j, hj, ⟨w, hw, -⟩ | ⟨H, N, hN, h2, -, h3⟩⟩ := (stock_own 2).1 L hL
        · exact (low hw).elim
        · exact h2.trans (written_cap true hj hN h3)
      · obtain ⟨w, hw, -⟩ := (stock_own 2).2 L hL
        exact (low hw).elim
      · rw [stock_new] at hL; exact hL.elim
      · exact (low hw).elim
      · exact (low hw).elim
    · rw [none'] at hw; cases hw
  have h1 := walk_end true (v := 0) (s := 2) (H := .e) g0 (Or.inr ⟨rfl, by omega, by decide, by decide +kernel, by decide +kernel⟩) (by decide)
  have e : ∀ H, (run true).Head P' 0 2 (full (V true 0 2 3) 13) H ↔ (let l' := (Φ 0 13).inside ((run true).domain 0 2);
      (byScore count rank l'.cross l'.stop 2 (full (V true 0 2 3) 13)).IsEnd (insert l'.root (P'.binds (run true) 0 2 (full (V true 0 2 3) 13))) H) := fun H => by
    change (let L := forHead Φ (run true).domain 0 2 13; (byScore count rank L.cross L.stop 2 (full (V true 0 2 3) 13)).IsEnd (insert L.root (P'.binds (run true) 0 2 (full (V true 0 2 3) 13))) H) ↔ _
    rw [show forHead Φ (run true).domain 0 2 13 = _ from forHead_vote (s := 2)]
  refine ⟨⟨.e, (e _).2 h1⟩, fun H hH => ?_⟩
  have hH := (e H).1 hH
  obtain ⟨X, hX, h2, h3⟩ := hH
  obtain ⟨X', hX', h4, h5⟩ := h1
  obtain rfl := hX.unique hX'
  obtain rfl := ends_unique h2 h4 h3 h5 (fun _ _ => rfl) fun _ _ _ => Iff.rfl
  change ¬ OneChain Blk.e Blk.b
  unfold OneChain
  decide

end Consensus.Layers.Optimistic
end

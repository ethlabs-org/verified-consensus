module
public import ConsensusLeanLayers.Check.QuickRecovery
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card

@[expose] public section

/-! # A run that an optimistic lock renews

Not part of the design and not measured. Four honest validators, and two blocks: genesis is `false`,
and `true` is on it, one height further. The votes of slot 0 are lost, and all later slots are good.
In slot 1 all vote for genesis, and in slot 2 for `true`, which was proposed there. At the end of
the first 2 delays of slot 2 all lock it. No count has found it then. -/

set_option linter.style.longLine false
set_option linter.unusedDecidableInType false

namespace Consensus.Layers.Optimistic
open Chain Finality Framed Relation

namespace Renew

abbrev N4 := Fin 4
abbrev blk (s : Nat) : Bool := decide (2 ≤ s)
/-- The votes of a slot, once they are there. -/
def W (s : Nat) : Votes N4 Bool := {x | s ≠ 0 ∧ x.2 = blk s}
abbrev Q : Proposal N4 Bool := ⟨true, false, full ∅ 0⟩

def run : Run N4 Bool where
  voters _ := Set.univ
  others _ := ∅
  up _ _ := Set.univ
  vote s _ := blk s
  seen _ s d := {x | 2 ≤ d ∧ x ∈ W s}
  has _ t := {X | X = true → 9 ≤ t}
  root _ _ := ⊥
  early _ := ∅
  result _ s := if s = 0 then Option.none else some (blk s)
  received s _ := {R | R = Q ∧ s = 2}
  leaders _ := ∅

def record : Record N4 Bool := ⟨Bool.toNat, fun _ => Option.none, fun _ => ∅, fun _ => ∅⟩
def K (_ : N4) (t : Nat) : Known Bool := ⟨{X | X = true → 9 ≤ t}, ⊥, Option.none⟩
abbrev Φ : N4 → Nat → Limits Bool := lim record K
abbrev com (_ : Nat) : Set N4 := Set.univ
/-- All nodes write at the end of the time for it. -/
def quick : Quick N4 Bool := fun v s d => if s ≠ 0 ∧ d = 2 then [⟨blk s, full (W s) (4 * s + 2), Φ v (4 * s + 2)⟩] else []
noncomputable abbrev P : Parts N4 Bool := goldilocks 2 3 com Bool.toNat Φ run.domain quick

theorem up_true : ∀ {a b : Bool}, a = true → a ≤ b → b = true := by decide
theorem one (X Y : Bool) : OneChain X Y := le_total X Y
theorem tree : Tree Bool := fun a b _ _ _ => one a b
theorem low_of {s : Nat} (h : s < 2) {X : Bool} (hX : X ≤ blk s) : X = ⊥ := by
  rw [show blk s = false from decide_eq_false (by omega)] at hX
  exact le_bot_iff.1 hX

theorem quick_mem {v s d w} (h : w ∈ quick v s d) : s ≠ 0 ∧ d = 2 ∧ w = ⟨blk s, full (W s) (4 * s + 2), Φ v (4 * s + 2)⟩ := by
  unfold quick at h
  split at h
  · rename_i h'; exact ⟨h'.1, h'.2, List.mem_singleton.1 h⟩
  · cases h
theorem quick_all {v s w} (h : w ∈ quick.all v s) : s ≠ 0 ∧ w = ⟨blk s, full (W s) (4 * s + 2), Φ v (4 * s + 2)⟩ :=
  (List.mem_append.1 h).elim (fun h => by have := (quick_mem h).2.1; omega) fun h => ⟨(quick_mem h).1, (quick_mem h).2.2⟩
theorem quick_there (v : N4) {s : Nat} (hs : s ≠ 0) : (⟨blk s, full (W s) (4 * s + 2), Φ v (4 * s + 2)⟩ : Write N4 Bool) ∈ quick.all v s :=
  List.mem_append_right _ (by unfold quick; rw [ite_eq_left ⟨hs, rfl⟩]; exact List.mem_singleton.2 rfl)

/-! ## Counting -/

theorem four : (Set.univ : Set N4).ncard = 4 := by rw [Set.ncard_univ]; simp
theorem heard_W {s : Nat} (hs : s ≠ 0) : heard (W s) = Set.univ := Set.eq_univ_of_forall fun _ => ⟨blk s, hs, rfl⟩
theorem heard_0 : heard (W 0) = ∅ := Set.eq_empty_iff_forall_notMem.2 fun _ ⟨_, h, _⟩ => h rfl
theorem twice_W (s : Nat) : votedTwice (W s) = ∅ := Set.eq_empty_iff_forall_notMem.2 fun _ ⟨_, _, h1, h2, hn⟩ => hn (h1.2.trans h2.2.symm)
theorem support_W {s : Nat} (hs : s ≠ 0) {C : Bool} (hC : C ≤ blk s) : support (W s) (W s) C = Set.univ :=
  Set.eq_univ_of_forall fun _ => ⟨⟨blk s, ⟨hs, rfl⟩, hC⟩, fun _ _ h1 h2 => h1.2.trans h2.2.symm⟩
theorem maj_iff (n s C) : Majority count n (W s) (W s) C ↔ s ≠ 0 ∧ C ≤ blk s := by
  change (heard (W s)).ncard < 2 * (support (W s) (W s) C).ncard ↔ _
  by_cases hs : s = 0
  · subst hs
    rw [show support (W 0) (W 0) C = ∅ from Set.eq_empty_iff_forall_notMem.2 fun _ ⟨⟨_, h, _⟩, _⟩ => h.1 rfl, heard_0, Set.ncard_empty]
    simp
  · by_cases hC : C ≤ blk s
    · rw [heard_W hs, support_W hs hC, four]
      exact ⟨fun _ => ⟨hs, hC⟩, fun _ => by omega⟩
    · rw [heard_W hs, show support (W s) (W s) C = ∅ from Set.eq_empty_iff_forall_notMem.2 fun _ ⟨⟨_, h, h'⟩, _⟩ => hC (h.2 ▸ h'), Set.ncard_empty]
      exact ⟨fun h => by omega, fun h => absurd h.2 hC⟩

theorem look_eq (v s d t) (hd : 2 ≤ d) : run.look v s d t = full (W s) t := by
  have e : run.seen v s d = W s := Set.ext fun _ => ⟨fun h => h.2, fun h => ⟨hd, h⟩⟩
  change (⟨run.seen v s d, {x ∈ run.seen v s d | _}, t⟩ : Look N4 Bool) = ⟨W s, W s, t⟩
  rw [e]
  refine congrArg (fun E => (⟨W s, E, t⟩ : Look N4 Bool)) (Set.ext fun ⟨x, X⟩ => ⟨fun h => h.1, fun h => ⟨h, fun hX => ?_, bot_le⟩⟩)
  have h1 : 2 ≤ s := of_decide_eq_true (h.2.symm.trans hX)
  omega
theorem view_eq (v s) : run.view twoProposals v s = full (W s) (4 * s + 5) := by
  have e : run.taken twoProposals v s = ∅ := Set.eq_empty_iff_forall_notMem.2 fun ⟨R, x⟩ ⟨h1, h2, _⟩ => by
    have h1 : run.received (s + 1) v = {R} := h1
    obtain ⟨h3, -⟩ : R ∈ run.received (s + 1) v := h1 ▸ rfl
    subst h3
    exact h2.elim
  unfold Run.view
  rw [e, look_eq v s 3 _ (by omega)]
  simp [full]

/-! ## Limits, locks and heads -/

theorem stop_iff {v t C} : C ∈ (Φ v t).stop ↔ (C = true → 9 ≤ t) :=
  ⟨fun h => h.1, fun h => ⟨h, bot_le, Or.inr ⟨fun c _ => by cases c <;> cases C <;> decide, fun _ h => by cases h⟩⟩⟩
theorem fits {v t C} (h : C = true → 9 ≤ t) : (Φ v t).Fits C := Or.inl ⟨bot_le, C, stop_iff.2 h, le_rfl⟩

theorem found_low {j X} (hj : j < 2) (h : run.Found j X) : X = ⊥ := by
  obtain ⟨u, R, hR, h⟩ := h
  change (if j = 0 then Option.none else some (blk j)) = some R at hR
  split at hR
  · cases hR
  · cases hR; exact low_of hj h
theorem holds_low {v s X} (hs : s < 2) (hX : X ∈ (wide 2 3 com Bool.toNat Φ run.domain quick).holds run v s) : X = ⊥ := by
  have q0 : ∀ j < 2, Quickly quick j X → X = ⊥ := fun j hj ⟨_, w, hw, h⟩ => by
    obtain ⟨-, rfl⟩ := quick_all hw
    exact low_of hj h
  rcases holds_fixed hX with ⟨j, hj, h | h⟩ | h | ⟨h, -⟩
  · exact found_low (by omega) h
  · exact q0 j (by omega) h
  · exact q0 s hs h
  · exact absurd (Set.ncard_pos (Set.toFinite _)|>.2 (Set.univ_nonempty (α := N4))) (not_lt.2 (h.trans (le_of_eq (by rw [show run.others (s + 1) = ∅ from rfl, Set.ncard_empty]))))
theorem binds_low {v s St X} (hs : s < 2) (hX : X ∈ P.binds run v s St) : X = ⊥ := by
  rcases binds_from hX with ⟨Y, hY, h⟩ | ⟨-, w, hw, -⟩
  · exact le_bot_iff.1 (h.trans (holds_low hs hY).le)
  · have := (quick_mem hw).2.1; omega

/-- The walk over the votes of slot `s` ends at the block that they are for. -/
theorem walk_end {v s t} {dom : Set Bool} {L : Set Bool} (hL : s < 2 → ∀ X ∈ L, X = ⊥) (hb : ⊥ ∈ dom) (hd : 2 ≤ s → true ∈ dom) (ht : 2 ≤ s → 9 ≤ t) :
    let l := (Φ v t).inside dom
    (byScore count Bool.toNat l.cross l.stop s (full (W s) t)).IsEnd (insert l.root L) (blk s) := by
  intro l
  have b : ⊥ ∈ l.stop := ⟨stop_iff.2 fun h => (by cases h), fun _ => hb⟩
  have sc : ∀ C : Bool, (heard (W s)).ncard < 2 * score count s (full (W s) t) C ↔ s ≠ 0 ∧ C ≤ blk s := fun C => by
    rw [← maj_iff s s C]
    unfold Majority score full
    rw [twice_W, Set.empty_union]
  have kids : ∀ D, D ∈ (byScore count Bool.toNat l.cross l.stop s (full (W s) t)).children ⊥ → D = true ∧ 2 ≤ s := fun D hD => by
    have h := (sc D).1 (hD.2.2 b)
    cases D
    · exact absurd hD.1.1 (lt_irrefl _)
    · exact ⟨rfl, of_decide_eq_true (up_true rfl h.2)⟩
  by_cases h1 : 2 ≤ s
  · rw [show blk s = true from decide_eq_true h1]
    have top : (byScore count Bool.toNat l.cross l.stop s (full (W s) t)).children true = ∅ := Set.eq_empty_iff_forall_notMem.2 fun D hD => not_top_lt hD.1.1
    by_cases hX : true ∈ L
    · exact ⟨true, ⟨Or.inr hX, fun X _ => le_top⟩, .refl, top⟩
    have g : IsGreatest (insert l.root L) (⊥ : Bool) := ⟨Or.inl rfl, fun X hX' => hX'.elim (fun h => h.le) fun h => by
      cases X
      · exact le_rfl
      · exact absurd h hX⟩
    have mem : true ∈ (byScore count Bool.toNat l.cross l.stop s (full (W s) t)).children ⊥ :=
      ⟨⟨by decide, fun c h1 h2 => by cases c; exacts [absurd h1 (lt_irrefl _), absurd h2 (lt_irrefl _)]⟩, ⟨bot_le, true, ⟨stop_iff.2 fun _ => ht h1, fun _ => hd h1⟩, le_rfl⟩, fun _ => (sc true).2 ⟨by omega, by rw [show blk s = true from decide_eq_true h1]⟩⟩
    exact ⟨⊥, g, .single ⟨mem, fun D' hD' hn => absurd (kids D' hD').1 hn⟩, top⟩
  · rw [show blk s = false from decide_eq_false h1]
    exact ⟨⊥, ⟨Or.inl rfl, fun X hX => hX.elim (fun h => h.le) fun h => (hL (by omega) X h).le⟩, .refl, Set.eq_empty_iff_forall_notMem.2 fun D hD => h1 (kids D hD).2⟩

theorem cov : (false : Bool) ⋖ true := ⟨by decide, fun c h1 h2 => by cases c; exacts [absurd h1 (lt_irrefl _), absurd h2 (lt_irrefl _)]⟩

/-! ## The rules -/

theorem follows : run.Follows P where
  tree := tree
  start _ _ := rfl
  genuine _ _ _ _ _ h := ⟨Or.inl trivial, fun _ => h.2.2⟩
  before _ _ _ _ := subset_rfl
  keeps _ _ _ _ _ _ hd _ h := ⟨h.1.trans hd, h.2⟩
  stores _ _ _ ht _ h hX := (h hX).trans ht
  roots _ _ := rfl
  climbs _ _ _ _ := le_rfl
  joined _ := subset_rfl
  results s v _ C := by
    have e : (run.look v s 2 (4 * s + 6)).resolved = W s := by rw [look_eq v s 2 _ le_rfl]; rfl
    have e' : run.seen v s 6 = W s := Set.ext fun _ => ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
    rw [e, e']
    refine ((exists_congr fun D => and_congr Iff.rfl (and_iff_right bot_le)).trans (exists_congr fun D => and_congr Iff.rfl (maj_iff s s D))).trans ?_
    change _ ↔ ∃ R, (if s = 0 then Option.none else some (blk s)) = some R ∧ _
    by_cases h : s = 0
    · rw [ite_eq_left h]
      exact ⟨fun ⟨_, _, h1, _⟩ => absurd h h1, fun ⟨_, h1, _⟩ => by cases h1⟩
    · rw [ite_eq_right h]
      exact ⟨fun ⟨D, h1, _, h2⟩ => ⟨_, rfl, h1.trans h2⟩, fun ⟨R, h1, h2⟩ => by cases h1; exact ⟨_, h2, h, le_rfl⟩⟩
  asleep _ _ hv := absurd trivial hv
  onParent := by
    rintro s v _ ⟨rfl, rfl⟩
    exact ⟨cov.1, fun _ => by omega⟩
  votes s v _ := by
    have dm : ∀ C : Bool, C = ⊥ ∨ 2 ≤ s → C ∈ run.domain v s := fun C h =>
      ⟨fun hC => h.elim (fun h => by rw [h] at hC; cases hC) fun _ => by omega, Or.inl fun hC => h.elim (fun h => by rw [h] at hC; cases hC) fun _ => by omega⟩
    refine ⟨blk s, ?_, ?_, fun h => h.elim⟩
    · rw [show P.ballot = twoProposals from rfl, view_eq]
      change (let L := forHead Φ run.domain v s (4 * s + 5); (byScore count _ L.cross L.stop _ _).IsEnd (insert L.root _) _)
      rw [forHead_vote]
      exact walk_end (fun hs X hX => binds_low hs hX) (dm _ (Or.inl rfl)) (fun h => dm _ (Or.inr h)) fun _ => by omega
    · change (∃ R ∈ run.open P v s, R.parent = _ ∧ _) ∨ _
      by_cases h : s = 1
      · subst h
        refine Or.inl ⟨Q, ⟨⟨rfl, rfl⟩, ?_⟩, rfl, rfl⟩
        change true ∈ (forHead Φ run.domain v 1 9).cross
        rw [show forHead Φ run.domain v 1 9 = _ from forHead_vote]
        exact ⟨bot_le, true, ⟨stop_iff.2 fun _ => le_rfl, fun _ => ⟨fun _ => le_rfl, Or.inr ⟨Q, ⟨rfl, rfl⟩, le_rfl⟩⟩⟩, le_rfl⟩
      · refine Or.inr ⟨fun R hR => absurd hR.1.2 (by omega), ?_⟩
        change decide (2 ≤ s + 1) = decide (2 ≤ s)
        congr 1
        exact propext (by omega)
  proposes _ _ _ h := h.elim

theorem three {s : Nat} (hs : s ≠ 0) (t) : ThreeQuarters count com s (full (W s) t) (blk s) := by
  change 3 * (Set.univ : Set N4).ncard ≤ 4 * (backers (full (W s) t) (blk s) ∩ Set.univ).ncard
  rw [show backers (full (W s) t) (blk s) = Set.univ from Set.eq_univ_of_forall fun _ => ⟨blk s, ⟨hs, rfl⟩, le_rfl⟩, Set.inter_univ, four]
  omega

theorem rule : quick.Rule (Today.locks count com 2 3) Φ (Fresh.fast 2 3) count com twoProposals run where
  members _ := Set.subset_univ _
  direct := by rintro s v _ ⟨rfl, rfl⟩; exact cov
  start _ _ := ite_eq_right fun h => h.1 rfl
  genuine v s w hw := by
    obtain ⟨-, rfl⟩ := quick_all hw
    exact ⟨subset_rfl, fun _ _ h => ⟨Or.inl trivial, fun _ => h.2⟩⟩
  own v s d _ w hw := by
    obtain ⟨-, rfl, rfl⟩ := quick_mem hw
    exact fun _ h => ⟨le_rfl, h⟩
  may v s := by
    refine ⟨by rw [show quick v (s + 1) 1 = [] from ite_eq_right fun h => absurd h.2 (by omega)]; trivial, ?_⟩
    rw [show quick v (s + 1) 2 = [_] from ite_eq_left ⟨by omega, rfl⟩]
    exact ⟨⟨bot_le, three (by omega) _, fun _ _ => one _ _⟩, trivial⟩
  must v s _ _ C _ h _ _ := by
    refine ⟨_, quick_there v (by omega), ?_⟩
    change C ≤ blk (s + 1)
    rw [look_eq v _ 2 _ le_rfl] at h
    by_contra hn
    have e : backers (full (W (s + 1)) (4 * (s + 1) + 2)) C = ∅ := Set.eq_empty_iff_forall_notMem.2 fun _ ⟨X, hX, hCX⟩ => hn (hX.2 ▸ hCX)
    have h : 3 * (Set.univ : Set N4).ncard ≤ 4 * (backers (full (W (s + 1)) (4 * (s + 1) + 2)) C ∩ Set.univ).ncard := h
    rw [e, Set.empty_inter, Set.ncard_empty, four] at h
    omega
  order _ := ⟨fun _ => 0, fun _ _ w hw => by have := (quick_mem hw).2.1; omega⟩

theorem runs : Optimistic.Runs 2 3 com Bool.toNat run record (fun _ => Option.none) K Set.univ quick where
  ranks := by intro X Y; revert X Y; decide
  chain := follows
  quick := rule
  moments v s d hd w hw := by
    obtain ⟨hs, rfl, rfl⟩ := quick_mem hw
    refine ⟨K v (4 * s + 2), ⟨⟨fun X h hX => (h hX).trans (by omega), subset_rfl⟩, fun X h Y hY hY' => h (up_true hY' hY), ⟨le_rfl, le_rfl⟩, Or.inl rfl, fun _ h => by cases h⟩, rfl, ?_⟩
    refine Set.ext fun x => ⟨fun h => ⟨h, fun hX => ?_, bot_le⟩, fun h => h.1⟩
    have h1 : 2 ≤ s := of_decide_eq_true (h.2.symm.trans hX)
    omega
  finality := ⟨tree, fun b h h1 h2 => by
    have : b.toNat ≤ 1 := Bool.toNat_le b
    have h2 : h < b.toNat := h2
    omega, fun _ _ _ h => by cases h⟩
  tied := {
    grows := by intro a b; revert a b; decide
    justifies := fun _ _ _ h => by cases h
    same := fun _ _ => rfl
    knows := ⟨fun _ _ => Set.toFinite _, fun _ _ _ hb _ ha hX => hb (up_true hX ha)⟩
    genesis := fun _ _ h => by cases h
    root := fun _ _ => Or.inl rfl
    pair := fun _ _ _ h => by cases h
    signed := fun _ _ _ _ _ _ _ _ h => h.elim }
  first := fun _ _ _ _ _ _ _ _ _ h => h.elim
  finalizes := fun _ _ _ _ _ _ _ _ h => h.elim
  enough := by simp

theorem good {s : Nat} (hs : 1 ≤ s) : (quick.outcome P run).good s := by
  refine ⟨⟨⟨fun _ _ _ _ => ⟨le_rfl, by omega, rfl⟩, fun _ _ _ _ _ hX => ?_, ?_⟩, fun d h1 h2 _ _ _ _ _ => ⟨fun _ _ h => Or.inl ⟨by omega, h.2⟩, fun _ h _ hX => (h hX).trans (by omega)⟩, fun i hi _ _ _ _ _ hX => ?_,
    fun _ h => h.elim⟩, fun v w hw u _ => ?_⟩
  · have : 2 ≤ s := of_decide_eq_true hX
    omega
  · change (∅ : Set N4).ncard < (Set.univ : Set N4).ncard
    rw [Set.ncard_empty, four]; omega
  · have : 2 ≤ i := of_decide_eq_true hX
    omega
  · obtain ⟨-, rfl⟩ := quick_all hw
    refine ⟨fun _ _ h => Or.inl ⟨by omega, h⟩, fun x hx _ hX => ?_⟩
    have : 2 ≤ s := of_decide_eq_true (hx.2.symm.trans hX)
    omega

/-- At the count of slot 1, 2 delays into slot 2, each node holds an optimistic lock on `true`. -/
theorem locked (v : N4) : true ∈ P.holds run v 2 := by
  classical
  have hq : quick v (1 + 1) 2 = [⟨true, full (W 2) 10, Φ v 10⟩] := rfl
  have hf : (Φ v 10).Fits true := fits fun _ => by omega
  obtain ⟨M, hM, hb, hl⟩ : ∃ M ∈ (atCount 2 3 com Φ quick run v 1).new, M.block = true ∧ 3 ≤ M.last := by
    unfold atCount
    rw [hq]
    refine ⟨_, Or.inr ⟨_, rfl, rfl⟩, pull_eq hf le_rfl, ?_⟩
    change 3 ≤ addsUp 2 3 2 _
    unfold addsUp
    dsimp only
    omega
  refine ⟨(Φ v 10).pull M M, Or.inl (Or.inr ⟨?_, hl⟩), (pull_eq (hb ▸ hf) le_rfl).trans hb⟩
  change _ ∈ (kept 2 3 com Φ quick run v 1).new
  unfold kept
  rw [ite_eq_right (show run.result v 1 ≠ Option.none from fun h => by cases h)]
  exact ⟨M, hM, rfl⟩
end Renew

open Renew in
theorem renewedEarly : RenewedEarly := by
  have off : {v | Renew.record.Offends v} = ∅ := Set.eq_empty_iff_forall_notMem.2 fun v ⟨_, _, _, _, _, _, h1, _⟩ => h1
  refine ⟨N4, Bool, inferInstance, inferInstance, inferInstance, 2, 3, com, Bool.toNat, run, Renew.record, _, K, Set.univ, quick, 1, 0, 2, le_rfl, runs, fun s _ => ?_, by rw [off, Set.ncard_empty]; simp,
    ⟨⟨fun _ _ _ _ _ _ _ => .inl trivial, fun _ b hb => ?_⟩, fun i h _ => good h, ⟨0, true, locked 0, by decide⟩⟩, fun i h => good h, ⟨0, by omega, fun h => ?_⟩, fun i hi v R hR => ?_⟩
  · change 2 * (∅ : Set N4).ncard < (Set.univ : Set N4).ncard
    rw [Set.ncard_empty, four]; omega
  · cases b
    · exact le_rfl
    · have : 9 ≤ 4 * 1 + 2 := hb rfl
      omega
  · exact (h.1.arrive 0 trivial 0 trivial).2.1 rfl
  · rw [found_low hi ⟨v, R, hR, le_rfl⟩]
    exact le_rfl

end Consensus.Layers.Optimistic
end

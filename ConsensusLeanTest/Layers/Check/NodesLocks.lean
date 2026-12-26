module
public import ConsensusLeanTest.Layers.Check.TodayCallsStep
public import ConsensusLeanTest.Layers.Optimistic.NodesStep

@[expose] public section

/-! # The locks of a node that confirms early are those of the paper level

Not part of the design and not measured. A node has one set of locks, and the paper level keeps
them in three groups (`Stock`). `Rel` says that they are the same, and here each move of a node
keeps it. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Optimistic.Link

open Chain Finality Framed Node TodayCalls

section
variable {V B : Type} [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V}

noncomputable abbrev cnt : Nat → Set V → Nat := fun _ A => A.ncard
noncomputable abbrev La (k c : Nat) (committee : Nat → Set V) : Locks V B := Today.locks cnt committee k c

/-- **The locks of a node in slot `s + 1`** are these. -/
structure Rel (k s : Nat) (H : Set (Nat × Lock B)) (S : Stock B) : Prop where
  older : ∀ L, L ∈ S.older ↔ (∃ i < s, (i, L) ∈ H) ∧ s < L.last
  recent : ∀ L, L ∈ S.recent ↔ (s, L) ∈ H ∧ s < L.last
  new : ∀ L, L ∈ S.new ↔ (s + 1, L) ∈ H ∧ s < L.last
  tags : ∀ y ∈ H, y.1 ≤ s + 1 ∧ y.2.last ≤ y.1 + k

variable {s : Nat} {st : LockState B} {S : Stock B} {l : Limits B}

theorem Rel.all (R : Rel k s st.locks S) (L : Lock B) : L ∈ S.all ↔ (∃ i, (i, L) ∈ st.locks) ∧ s < L.last := by
  constructor
  · rintro ((h | h) | h)
    · obtain ⟨⟨i, -, h⟩, hl⟩ := (R.older L).1 h; exact ⟨⟨i, h⟩, hl⟩
    · obtain ⟨h, hl⟩ := (R.recent L).1 h; exact ⟨⟨s, h⟩, hl⟩
    · obtain ⟨h, hl⟩ := (R.new L).1 h; exact ⟨⟨s + 1, h⟩, hl⟩
  · rintro ⟨⟨i, h⟩, hl⟩
    have := (R.tags _ h).1
    rcases (by omega : i < s ∨ i = s ∨ i = s + 1) with hi | rfl | rfl
    · exact Or.inl (Or.inl ((R.older L).2 ⟨⟨i, hi, h⟩, hl⟩))
    · exact Or.inl (Or.inr ((R.recent L).2 ⟨h, hl⟩))
    · exact Or.inr ((R.new L).2 ⟨h, hl⟩)

/-- Moving all live locks by the limits. -/
theorem Rel.trimmed (R : Rel k s st.locks S) (l : Limits B) : Rel k s (live st l (s + 1)) (S.stored l) where
  older L := by
    constructor
    · rintro ⟨M, hM, rfl⟩
      obtain ⟨⟨i, hi, h⟩, hl⟩ := (R.older M).1 hM
      exact ⟨⟨i, hi, M, h, hl, rfl⟩, hl⟩
    · rintro ⟨⟨i, hi, M, h, hl, rfl⟩, -⟩
      exact ⟨M, (R.older M).2 ⟨⟨i, hi, h⟩, hl⟩, rfl⟩
  recent L := by
    constructor
    · rintro ⟨M, hM, rfl⟩
      obtain ⟨h, hl⟩ := (R.recent M).1 hM
      exact ⟨⟨M, h, hl, rfl⟩, hl⟩
    · rintro ⟨⟨M, h, hl, rfl⟩, -⟩
      exact ⟨M, (R.recent M).2 ⟨h, hl⟩, rfl⟩
  new L := by
    constructor
    · rintro ⟨M, hM, rfl⟩
      obtain ⟨h, hl⟩ := (R.new M).1 hM
      exact ⟨⟨M, h, hl, rfl⟩, hl⟩
    · rintro ⟨⟨M, h, hl, rfl⟩, -⟩
      exact ⟨M, (R.new M).2 ⟨h, hl⟩, rfl⟩
  tags := by
    rintro ⟨i, L⟩ ⟨M, h, -, e⟩
    obtain rfl : L = _ := e
    exact R.tags (i, M) h

theorem addsUp_binds {j : Nat} {H : Set (Lock B)} (hH : ∀ L ∈ H, j ≤ L.last ∧ L.last ≤ j + k) : j ≤ addsUp k c j H ∧ addsUp k c j H ≤ j + k := by
  classical
  unfold addsUp
  dsimp only
  have key : j ≤ if ({e | ∃ L ∈ H, L.kind = "fast" ∧ e = L.last} : Set Nat).Nonempty then sSup {e | ∃ L ∈ H, L.kind = "fast" ∧ e = L.last} else j := by
    split
    · rename_i hE
      obtain ⟨e, he⟩ := id hE
      have h1 := le_csSup (s := {e | ∃ L ∈ H, L.kind = "fast" ∧ e = L.last}) ⟨j + k, by rintro _ ⟨L, hL, -, rfl⟩; exact (hH L hL).2⟩ he
      obtain ⟨L', hL', -, rfl⟩ := he
      exact (hH L' hL').1.trans h1
    · exact le_rfl
  exact ⟨by omega, Nat.min_le_left ..⟩

variable {rank : B → Nat} {W : Look V B} {C : B}

theorem pick_deepest (h : pick cnt committee rank st l (s + 1) W = some C) : Deepest rank (may cnt committee st l (s + 1) W) C := by
  unfold pick at h
  split at h
  · next hex => obtain rfl := Option.some.inj h; exact hex.choose_spec
  · cases h

/-- **The check** writes what the paper level writes, when it may. -/
theorem Rel.checked (R : Rel k s st.locks S) (h : pick cnt committee rank st l (s + 1) W = some C) :
    Rel k s (check (addsUp k c) cnt committee rank st l (s + 1) W).locks (S.write (addsUp k c) (s + 1) ⟨C, W, l⟩) ∧ S.Allows cnt committee (s + 1) ⟨C, W, l⟩ := by
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := pick_deepest h
  have T := R.trimmed l
  refine ⟨?_, h1, h2, fun M hM => ?_⟩
  swap
  · obtain ⟨⟨i, hi⟩, -⟩ := (T.all (st := ⟨fun _ => none, live st l (s + 1)⟩) M).1 hM
    exact h3 _ hi
  have eH : {L | ∃ i < s + 1, (i, L) ∈ live st l (s + 1)} = (S.stored l).older ∪ (S.stored l).recent := by
    ext L
    have hlast : ∀ {i}, (i, L) ∈ live st l (s + 1) → s < L.last := by
      rintro i ⟨M, -, hl, e⟩
      obtain rfl : L = _ := e
      exact hl
    constructor
    · rintro ⟨i, hi, h⟩
      rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hi | rfl
      · exact Or.inl ((T.older L).2 ⟨⟨i, hi, h⟩, hlast h⟩)
      · exact Or.inr ((T.recent L).2 ⟨h, hlast h⟩)
    · rintro (h | h)
      · obtain ⟨⟨i, hi, h⟩, -⟩ := (T.older L).1 h; exact ⟨i, by omega, h⟩
      · exact ⟨s, by omega, ((T.recent L).1 h).1⟩
  have hb : s + 1 ≤ addsUp k c (s + 1) ((S.stored l).older ∪ (S.stored l).recent) ∧ addsUp k c (s + 1) ((S.stored l).older ∪ (S.stored l).recent) ≤ s + 1 + k := by
    have := addsUp_binds (k := k) (c := c) (j := s + 1) (H := (S.stored l).older ∪ (S.stored l).recent) fun L hL => by
      rw [← eH] at hL
      obtain ⟨i, hi, h⟩ := hL
      have h4 := (T.tags _ h).2
      obtain ⟨M, -, hl, e⟩ := h
      obtain rfl : L = _ := e
      exact ⟨hl, h4.trans (by dsimp only; omega)⟩
    exact this
  have e : (Optimistic.check (addsUp k c) cnt committee rank st l (s + 1) W).locks = live st l (s + 1) ∪ {(s + 1, l.pull ⟨"fast", C, addsUp k c (s + 1) ((S.stored l).older ∪ (S.stored l).recent)⟩ ⟨"fast", C, addsUp k c (s + 1) ((S.stored l).older ∪ (S.stored l).recent)⟩)} := by
    unfold Optimistic.check
    rw [h, ← eH]
  rw [e]
  refine ⟨fun L => ?_, fun L => ?_, fun L => ?_, ?_⟩
  · refine (T.older L).trans (and_congr_left fun _ => exists_congr fun i => and_congr_right fun hi => ⟨Or.inl, fun h => h.resolve_right fun h => ?_⟩)
    have := congrArg Prod.fst h; dsimp only at this; omega
  · refine (T.recent L).trans (and_congr_left fun _ => ⟨Or.inl, fun h => h.resolve_right fun h => ?_⟩)
    have := congrArg Prod.fst h; dsimp only at this; omega
  · constructor
    · rintro (h | ⟨M, rfl, rfl⟩)
      · obtain ⟨h, hl⟩ := (T.new L).1 h; exact ⟨Or.inl h, hl⟩
      · exact ⟨Or.inr rfl, hb.1⟩
    · rintro ⟨h | h, hl⟩
      · exact Or.inl ((T.new L).2 ⟨h, hl⟩)
      · obtain rfl : L = _ := congrArg Prod.snd h
        exact Or.inr ⟨_, rfl, rfl⟩
  · rintro y (h | h)
    · exact T.tags y h
    · rw [Set.mem_singleton_iff.1 h]
      exact ⟨le_rfl, hb.2⟩

/-- **The vote.** -/
theorem Rel.vote {Φ : V → Nat → Limits B} {v : V} (R : Rel k s st.locks S) (hl : Φ v W.time = l) :
    Rel k s {y : Nat × Lock B | ∃ L, (y.1, L) ∈ st.locks ∧ s < L.last ∧ y.2 = l.pull L (if y.1 < s then givingUp cnt committee s W L else L)} (S.voted (La k c committee) Φ v s W) := by
  subst hl
  refine ⟨fun L => ?_, fun L => ?_, fun L => ?_, ?_⟩
  · constructor
    · rintro ⟨M, hM, rfl⟩
      obtain ⟨⟨i, hi, h⟩, hl⟩ := (R.older M).1 hM
      exact ⟨⟨i, hi, M, h, hl, by dsimp only; rw [ite_eq_left hi]; rfl⟩, hl⟩
    · rintro ⟨⟨i, hi, M, h, hl, e⟩, -⟩
      dsimp only at e
      rw [ite_eq_left hi] at e
      exact ⟨M, (R.older M).2 ⟨⟨i, hi, h⟩, hl⟩, e.symm⟩
  · constructor
    · rintro ⟨M, hM, rfl⟩
      obtain ⟨h, hl⟩ := (R.recent M).1 hM
      exact ⟨⟨M, h, hl, by dsimp only; rw [ite_eq_right (lt_irrefl s)]⟩, hl⟩
    · rintro ⟨⟨M, h, hl, e⟩, -⟩
      dsimp only at e
      rw [ite_eq_right (lt_irrefl s)] at e
      exact ⟨M, (R.recent M).2 ⟨h, hl⟩, e.symm⟩
  · constructor
    · rintro ⟨M, hM, rfl⟩
      obtain ⟨h, hl⟩ := (R.new M).1 hM
      exact ⟨⟨M, h, hl, by dsimp only; rw [ite_eq_right (by omega)]⟩, hl⟩
    · rintro ⟨⟨M, h, hl, e⟩, -⟩
      dsimp only at e
      rw [ite_eq_right (by omega)] at e
      exact ⟨M, (R.new M).2 ⟨h, hl⟩, e.symm⟩
  · rintro ⟨i, L⟩ ⟨M, h, -, e⟩
    have h1 := R.tags (i, M) h
    refine ⟨h1.1, ?_⟩
    rw [e]
    dsimp only
    split <;> exact h1.2

/-! ### The count -/

open Classical in
/-- What the count of slot `s` makes of the locks, on paper. -/
noncomputable def tally (k c : Nat) (committee : Nat → Set V) (l : Limits B) (s : Nat) (n : Past V B s) (res : Option B) (S : Stock B) : Stock B :=
  let T := if res = none then S else S.stored l
  let fits := fun X => ∀ M ∈ T.all, OneChain X M.block
  let new := {L ∈ Lock.backTo fits '' (La k c committee).writes s n T.older | L.block ≠ ⊥}
  let T : Stock B := ⟨T.older ∪ T.recent ∪ l.store new, T.new, ∅⟩
  ⟨{L ∈ T.older | s + 2 ≤ L.last}, {L ∈ T.recent | s + 2 ≤ L.last}, ∅⟩

theorem no_writes (hk : 1 ≤ k) {n : Past V B s} {H : Set (Lock B)} (h : (n s le_rfl).result = none) : (La k c committee).writes s n H = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun L hL => ?_
  rcases hL with ⟨-, ⟨-, h1⟩, -⟩ | ⟨-, -, -, ⟨⟨⟨R, h1, -⟩, -⟩, -⟩, -⟩
  · obtain ⟨R, h1, -⟩ := h1 s le_rfl (by omega)
    rw [h] at h1; cases h1
  · rw [h] at h1; cases h1

/-- A node without a result leaves its locks. -/
theorem Rel.idle (hk : 1 ≤ k) (R : Rel k s st.locks S) {n : Past V B s} (hn : (n s le_rfl).result = none) : Rel k (s + 1) st.locks (tally k c committee l s n none S) := by
  classical
  have e : tally k c committee l s n none S = ⟨{L ∈ S.older ∪ S.recent | s + 2 ≤ L.last}, {L ∈ S.new | s + 2 ≤ L.last}, ∅⟩ := by
    unfold tally
    simp only [ite_true, no_writes hk hn, Set.image_empty]
    simp [Limits.store]
  rw [e]
  refine ⟨fun L => ?_, fun L => ?_, fun L => ?_, fun y hy => ⟨by have := (R.tags y hy).1; omega, (R.tags y hy).2⟩⟩
  · constructor
    · rintro ⟨h | h, hl⟩
      · obtain ⟨⟨i, hi, h⟩, -⟩ := (R.older L).1 h; exact ⟨⟨i, by omega, h⟩, by omega⟩
      · exact ⟨⟨s, by omega, ((R.recent L).1 h).1⟩, by omega⟩
    · rintro ⟨⟨i, hi, h⟩, hl⟩
      refine ⟨?_, by omega⟩
      rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hi | rfl
      · exact Or.inl ((R.older L).2 ⟨⟨i, hi, h⟩, by omega⟩)
      · exact Or.inr ((R.recent L).2 ⟨h, by omega⟩)
  · constructor
    · rintro ⟨h, hl⟩; exact ⟨((R.new L).1 h).1, by omega⟩
    · rintro ⟨h, hl⟩; exact ⟨(R.new L).2 ⟨h, by omega⟩, by omega⟩
  · exact ⟨fun h => h.elim, fun ⟨h, _⟩ => absurd (R.tags _ h).1 (by dsimp only; omega)⟩

/-- The live locks of a node, in the words of the paper level. -/
theorem Rel.live_eq (R : Rel k s st.locks S) (l : Limits B) : {L | ∃ i < s, (i, L) ∈ live st l (s + 1)} = (S.stored l).older ∧
    (fun X => ∀ y ∈ live st l (s + 1), OneChain X y.2.block) = fun X => ∀ M ∈ (S.stored l).all, OneChain X M.block := by
  have T := R.trimmed l
  have hlast : ∀ {i L}, (i, L) ∈ live st l (s + 1) → s < L.last := by
    rintro i L ⟨M, -, hl, e⟩
    obtain rfl : L = _ := e
    exact hl
  have all := T.all (st := ⟨fun _ => none, live st l (s + 1)⟩)
  exact ⟨Set.ext fun L => ⟨fun ⟨i, hi, h⟩ => (T.older L).2 ⟨⟨i, hi, h⟩, hlast h⟩, fun h => ((T.older L).1 h).1⟩, funext fun X => propext
    ⟨fun h M hM => by obtain ⟨⟨i, hi⟩, -⟩ := (all M).1 hM; exact h _ hi, fun h y hy => h _ ((all y.2).2 ⟨⟨y.1, hy⟩, hlast hy⟩)⟩⟩

/-- **What a count with a result writes**: the live locks, trimmed, and its new ones. -/
theorem Rel.write_eq (R : Rel k s st.locks S) {n : Past V B s} {o : Note V B} {b : B} (h : o.result = some b)
    (hW : ∀ H, (La k c committee).writes s (st.past s o) H = (La k c committee).writes s n H) :
    ((keeper cnt committee k (La k c committee).writes).write st l s o : LockState B).locks = live st l (s + 1) ∪
      {y | y.1 = s ∧ y.2 ∈ l.store {L ∈ Lock.backTo (fun X => ∀ M ∈ (S.stored l).all, OneChain X M.block) '' (La k c committee).writes s n (S.stored l).older | L.block ≠ ⊥}} := by
  obtain ⟨e1, e2⟩ := R.live_eq l
  change (if o.result = none then _ else live st l (s + 1) ∪ {y : Nat × Lock B | y.1 = s ∧ ∃ L ∈ {L ∈ Lock.backTo (fun X => ∀ y ∈ live st l (s + 1), OneChain X y.2.block) '' (La k c committee).writes s (st.past s o) {L | ∃ i < s, (i, L) ∈ live st l (s + 1)} | L.block ≠ ⊥}, y.2 = l.pull L L}) = _
  rw [ite_eq_right (by rw [h]; exact Option.some_ne_none b), hW, e1, e2]
  exact congrArg (_ ∪ ·) (Set.ext fun y => and_congr_right fun _ => ⟨fun ⟨L, h1, h2⟩ => ⟨L, h1, h2.symm⟩, fun ⟨L, h1, h2⟩ => ⟨L, h1, h2.symm⟩⟩)

/-- **The count** with a result. -/
theorem Rel.counted (hs : (La (B := B) k c committee).writes.Sound k) (R : Rel k s st.locks S) {n : Past V B s} {o : Note V B} {b : B} (h : o.result = some b)
    (hW : ∀ H, (La k c committee).writes s (st.past s o) H = (La k c committee).writes s n H) :
    Rel k (s + 1) ((keeper cnt committee k (La k c committee).writes).write st l s o : LockState B).locks (tally k c committee l s n (some b) S) := by
  classical
  have T := R.trimmed l
  have e := R.write_eq (l := l) h hW
  set N := {L ∈ Lock.backTo (fun X => ∀ M ∈ (S.stored l).all, OneChain X M.block) '' (La k c committee).writes s n (S.stored l).older | L.block ≠ ⊥} with hN
  have e' : tally k c committee l s n (some b) S = ⟨{L ∈ (S.stored l).older ∪ (S.stored l).recent ∪ l.store N | s + 2 ≤ L.last}, {L ∈ (S.stored l).new | s + 2 ≤ L.last}, ∅⟩ := by
    unfold tally
    dsimp only
    rw [ite_eq_right (Option.some_ne_none b)]
  rw [e, e']
  refine ⟨fun L => ?_, fun L => ?_, fun L => ?_, ?_⟩
  · constructor
    · rintro ⟨(h | h) | h, hl⟩
      · obtain ⟨⟨i, hi, h⟩, -⟩ := (T.older L).1 h; exact ⟨⟨i, by omega, Or.inl h⟩, by omega⟩
      · exact ⟨⟨s, by omega, Or.inl ((T.recent L).1 h).1⟩, by omega⟩
      · exact ⟨⟨s, by omega, Or.inr ⟨rfl, h⟩⟩, by omega⟩
    · rintro ⟨⟨i, hi, h | ⟨-, h⟩⟩, hl⟩
      · refine ⟨Or.inl ?_, by omega⟩
        rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hi | rfl
        · exact Or.inl ((T.older L).2 ⟨⟨i, hi, h⟩, by omega⟩)
        · exact Or.inr ((T.recent L).2 ⟨h, by omega⟩)
      · exact ⟨Or.inr h, by omega⟩
  · constructor
    · rintro ⟨h, hl⟩; exact ⟨Or.inl ((T.new L).1 h).1, by omega⟩
    · rintro ⟨h | ⟨h, -⟩, hl⟩
      · exact ⟨(T.new L).2 ⟨h, by omega⟩, by omega⟩
      · dsimp only at h; omega
  · refine ⟨fun h => h.elim, ?_⟩
    rintro ⟨h | ⟨h, -⟩, -⟩
    · exact absurd (T.tags _ h).1 (by dsimp only; omega)
    · dsimp only at h; omega
  · rintro ⟨i, L⟩ (h | ⟨h, M, ⟨⟨M', hM, rfl⟩, -⟩, e3⟩)
    · exact ⟨by have := (T.tags _ h).1; omega, (T.tags _ h).2⟩
    · dsimp only at h
      subst h
      obtain rfl : _ = L := e3
      exact ⟨by dsimp only; omega, hs.last _ _ _ M' hM⟩

/-! ### Writes in a row -/

theorem allowsAll_append {size : Nat → Set V → Nat} {last : Nat → Set (Lock B) → Nat} : ∀ {ws ws' : List (Write V B)} {S : Stock B},
    S.AllowsAll size committee last s (ws ++ ws') ↔ S.AllowsAll size committee last s ws ∧ (ws.foldl (Stock.write last s) S).AllowsAll size committee last s ws'
  | [], _, _ => ⟨fun h => ⟨trivial, h⟩, And.right⟩
  | _ :: _, _, _ => (and_congr_right fun _ => allowsAll_append).trans and_assoc.symm
end

end Consensus.Layers.Optimistic.Link
end

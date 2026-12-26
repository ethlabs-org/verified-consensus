module
public import ConsensusLeanTest.Layers.Check.QuickVotes
public import ConsensusLeanTest.Layers.Check.TodayOutput

public section

/-! # The claims of optimistic confirmation, from a good start

Not part of the design and not measured.

A block is *fixed* in slot `s` if a result of the slot extends it, or an optimistic lock of it does.
The core is `follow`: in a good run all later votes extend it. Unlike the proof for `Today`, not all
votes of slot `s` need extend an optimistic lock of slot `s`, and a root can rest on such a lock. So
what replaces "all votes extend every root" is `Carried`: for every root either all votes of the
slot extend it, or three quarters of the committee backed it in this slot. Two such blocks are on
one chain. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Optimistic

open Chain Finality Framed Relation

noncomputable abbrev count {V : Type} : Nat → Set V → Nat := fun _ A => A.ncard

section
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V} {rank : B → Nat} {Φ : V → Nat → Limits B} {dom : V → Nat → Set B} {q : Quick V B} {r : Run V B}
set_option quotPrecheck false
local notation "P" => goldilocks k c committee rank Φ dom q
local notation "Λ" => (Locks.within Φ (Today.locks count committee k c))
local notation "Λ₀" => (Locks.within Φ (none (V := V) (B := B)))
local notation "All" => (Outcome.AllVoteFor (Run.outcome r P))
local notation "D" => (fun v => Quick.diary q v (Run.diary r twoProposals v))

/-- What is given. -/
structure Given (k c : Nat) (committee : Nat → Set V) (rank : B → Nat) (Φ : V → Nat → Limits B) (dom : V → Nat → Set B) (q : Quick V B) (r : Run V B) : Prop where
  chain : r.Follows (goldilocks k c committee rank Φ dom q)
  rule : q.Rule (Locks.within Φ (Today.locks count committee k c)) (Locks.within Φ none) count committee (addsUp k c) (fun v t => (Φ v t).Fits) twoProposals r
  few : ∀ s, 2 * (r.others s).ncard < (committee s).ncard
  domain : Domain r dom
  knows : Knows r.has
  finite : ∀ v t, (Φ v t).cross.Finite
  law : UntilVote Φ (goldilocks k c committee rank Φ dom q) r
  /-- At a count an optimistic lock of the slot that has begun can matter too. -/
  late : ∀ v s, ∀ t ≤ 4 * s + 2, ∀ i ≤ t, ∀ C, C ∈ r.has v i → r.Uncontested (goldilocks k c committee rank Φ dom q) s C → (∀ w, ∀ L ∈ q w s 2, OneChain C L.block) → (Φ v t).Fits C
  reaches : ∀ s, r.Good (byWalkIn count rank Φ dom) s → ∀ v, (q v s 2).Nonempty → ∀ w ∈ r.up s 3, Backed (r.seen v s 2) (r.seen w s 3) ∧
    ∀ b ∈ r.has v (4 * s + 2), (Φ w (4 * s + 3)).root ≤ b → b ∈ r.has w (4 * s + 3)

/-- An optimistic lock of the slot extends `X`. -/
@[expose] def Quickly (q : Quick V B) (s : Nat) (X : B) : Prop := ∃ v, ∃ L ∈ q v s 2, X ≤ L.block
@[expose] def Fixed (q : Quick V B) (r : Run V B) (s : Nat) (X : B) : Prop := r.Found s X ∨ Quickly q s X

/-! ## Locks -/

theorem none_lowers : (Λ₀).Lowers := ⟨fun _ _ _ _ => ⟨pull_le.1, rfl⟩, fun _ _ _ => ⟨pull_le.1, rfl⟩⟩

omit [Finite V] in
theorem storing_lowers {M : Locks V B} (h : M.Lowers) : (q.storing M).Lowers := by
  classical
  refine ⟨fun v s S L => ?_, h.2⟩
  change (if (q v (s + 1) 2).Nonempty then M.trims v s (M.moves v s S L) else M.moves v s S L).block ≤ _ ∧ (if (q v (s + 1) 2).Nonempty then M.trims v s (M.moves v s S L) else M.moves v s S L).last = _
  split
  · exact ⟨(h.2 _ _ _).1.trans (h.1 _ _ _ _).1, (h.2 _ _ _).2.trans (h.1 _ _ _ _).2⟩
  · exact h.1 _ _ _ _
theorem beside_lowers (v : V) : (q.beside Λ Λ₀ v (D v)).Lowers := storing_lowers (q := q) (Today.today_lowers (k := k) (c := c) (committee := committee) (Φ := Φ))

/-- Where a lock of a node comes from: it was an optimistic one of this node, or a rule wrote it at a count. -/
theorem held_own {v s} : ∀ L ∈ q.held Λ Λ₀ twoProposals r v s, s < L.last ∧ ∃ j < s, (∃ E ∈ q v j 2, L.block ≤ E.block ∧ L.last = E.last) ∨
    ∃ H, ∃ N ∈ (Today.locks count committee k c).writes j (fun i _ => r.notes v i) H, L.block ≤ N.block ∧ L.last = N.last ∧ j + 2 ≤ N.last := by
  intro L hL
  obtain ⟨h0, j, hj, H, M, hM, h1, h2⟩ := held_from (beside_lowers (k := k) (c := c) (committee := committee) (r := r) v) s L hL
  refine ⟨h0, j, hj, ?_⟩
  rcases hM with hM | ⟨⟨N, hN, rfl⟩, -⟩
  · obtain ⟨E, hE, h3, h4⟩ := next_from (storing_lowers none_lowers) M hM
    exact Or.inl ⟨E, hE, h1.trans h3, h2.trans h4⟩
  · have h3 := backTo_le (B := B) (fun X => ∀ E ∈ H ∪ (Λ₀).trims v j '' (q.storing Λ₀).next v (D v) j (q v j 2) ∪ q v (j + 1) 2, OneChain X E.block) N
    exact Or.inr ⟨H, N, hN, h1.trans h3.1, h2.trans h3.2, by have := h3.2; omega⟩
theorem held_origin {v s} : ∀ L ∈ q.held Λ Λ₀ twoProposals r v s, s < L.last ∧ ∃ j < s, Quickly q j L.block ∨
    ∃ H, ∃ N ∈ (Today.locks count committee k c).writes j (fun i _ => r.notes v i) H, L.block ≤ N.block ∧ j + 2 ≤ N.last := fun L hL =>
  let ⟨h0, j, hj, h⟩ := held_own L hL
  ⟨h0, j, hj, h.imp (fun ⟨E, hE, h, _⟩ => ⟨v, E, hE, h⟩) fun ⟨H, N, hN, h1, _, h2⟩ => ⟨H, N, hN, h1, h2⟩⟩

/-- Each lock rests on a result, or on three quarters of an earlier slot. -/
theorem held_fixed {v s} : ∀ L ∈ q.held Λ Λ₀ twoProposals r v s, s < L.last ∧ ∃ j < s, Fixed q r j L.block := by
  intro L hL
  obtain ⟨h0, j, hj, h | ⟨H, N, hN, h1, h2⟩⟩ := held_origin (committee := committee) (k := k) (c := c) (Φ := Φ) L hL
  · exact ⟨h0, j, hj, Or.inr h⟩
  · obtain ⟨R, hR, h3⟩ := (Today.today_sound (Φ := Φ)).rests _ _ _ N hN h2
    exact ⟨h0, j, hj, Or.inl ⟨v, R, hR, h1.trans h3⟩⟩

theorem holds_fixed {v s X} (hX : X ∈ (P).holds r v s) : (∃ j < s, Fixed q r j X) ∨ Quickly q s X := by
  obtain ⟨L, hL | hL, rfl⟩ := hX
  · exact Or.inl (held_fixed L hL).2
  · exact Or.inr ⟨v, L, hL, le_rfl⟩
theorem binds_from {v s S X} (hX : X ∈ (P).binds r v s S) : (∃ Y ∈ (P).holds r v s, X ≤ Y) ∨ S.time = 4 * s + 5 ∧ ∃ E ∈ q v (s + 1) 1, X ≤ E.block := by
  obtain ⟨_, ⟨L, hL, rfl⟩ | ⟨L, hL | ⟨hL, ht⟩, rfl⟩, rfl⟩ := hX
  · exact Or.inl ⟨_, ⟨L, Or.inl hL, rfl⟩, (Today.today_lowers.1 _ _ _ _).1⟩
  · exact Or.inl ⟨_, ⟨L, Or.inr hL, rfl⟩, (none_lowers.1 _ _ _ _).1⟩
  · exact Or.inr ⟨ht, L, hL, (none_lowers.1 _ _ _ _).1⟩
theorem vetoes_from {v s X} (hX : X ∈ (P).vetoes r v s) : (∃ Y ∈ (P).holds r v s, X ≤ Y) ∨ ∃ E ∈ q v (s + 1) 2, X ≤ E.block := by
  obtain ⟨_, (⟨_, ⟨L, hL, rfl⟩, rfl⟩ | ⟨_, ⟨L, hL, rfl⟩, rfl⟩) | ⟨L, hL, rfl⟩, rfl⟩ := hX
  · exact Or.inl ⟨_, ⟨L, Or.inl hL, rfl⟩, (Today.today_lowers.2 _ _ _).1.trans (Today.today_lowers.1 _ _ _ _).1⟩
  · exact Or.inl ⟨_, ⟨L, Or.inr hL, rfl⟩, (none_lowers.2 _ _ _).1.trans (none_lowers.1 _ _ _ _).1⟩
  · exact Or.inr ⟨L, hL, (none_lowers.2 _ _ _).1⟩

namespace Given
variable (G : Given k c committee rank Φ dom q r)
include G

theorem counts : Counts (count (V := V)) := Paper.numbersCount V
theorem counted : r.Counted P := countingWorks V B P r (Paper.numbersCount V) G.chain
theorem few' (s) : 2 * count s (r.others s \ r.voters s) < count s (committee s) := by
  have := Set.ncard_le_ncard (s := r.others s \ r.voters s) (t := r.others s) (fun _ h => h.1) (Set.toFinite _)
  have := G.few s
  change 2 * (r.others s \ r.voters s).ncard < (committee s).ncard
  omega
theorem sound (s) : Quick.Sound q r s := quickSound V B _ committee _ _ _ _ _ q twoProposals r G.counts G.chain G.rule s (G.few' s)
theorem start {s X} (h : Quickly q s X) : ∃ n, s = n + 1 := by
  obtain ⟨v, L, hL, -⟩ := h
  cases s with
  | zero => exact (G.rule.start v 2 ▸ hL : L ∈ (∅ : Set _)).elim
  | succ n => exact ⟨n, rfl⟩

/-- An optimistic lock from before the vote rests on the vote of a voter that came before. -/
theorem early_voter {v s E} (hE : E ∈ q v (s + 1) 1) : ∃ x ∈ r.voters (s + 1), E.block ≤ r.vote (s + 1) x ∧ (x, r.vote (s + 1) x) ∈ r.seen v (s + 1) 1 := by
  obtain ⟨-, -, ⟨t, -, -, hC⟩, -⟩ := G.rule.may v s 1 (Or.inl rfl) E hE
  exact quarters_voter G.counts G.chain (G.few' _) hC

theorem looked {v s d} {S : Look V B} (h1 : Backed S.all (r.seen v s d)) : heard S.all ⊆ committee s ∧ FewTwice count committee s S.all := by
  refine ⟨fun x ⟨X, hX⟩ => G.rule.members s (genuine_of G.chain h1 hX).1, ?_⟩
  have h2 := Set.ncard_le_ncard (s := votedTwice S.all ∩ committee s) (t := r.others s \ r.voters s) (Set.inter_subset_left.trans (h1.twice.trans (twice_others G.chain fun x X hX => ⟨v, d, hX⟩))) (Set.toFinite _)
  have := G.few' s
  unfold FewTwice
  change 2 * (votedTwice S.all ∩ committee s).ncard < (committee s).ncard
  change 2 * (r.others s \ r.voters s).ncard < (committee s).ncard at this
  omega

end Given

/-! ## One slot -/

/-- For `X` either all votes of the slot are, or three quarters of its committee backed it. -/
@[expose] def Carried (P' : Parts V B) (q : Quick V B) (r : Run V B) (s : Nat) (X : B) : Prop := (r.outcome P').AllVoteFor s X ∨ Quickly q s X

/-- A good slot whose votes extend all that was fixed before. -/
structure Slot (k c : Nat) (committee : Nat → Set V) (rank : B → Nat) (Φ : V → Nat → Limits B) (dom : V → Nat → Set B) (q : Quick V B) (r : Run V B) (s : Nat) : Prop extends
    Given k c committee rank Φ dom q r where
  good : r.Good (goldilocks k c committee rank Φ dom q).toCount s
  before : ∀ j < s, ∀ X, Fixed q r j X → (r.outcome (goldilocks k c committee rank Φ dom q)).AllVoteFor s X

namespace Slot
variable {s : Nat} (T : Slot k c committee rank Φ dom q r s)
include T
local notation "Car" => Carried (goldilocks k c committee rank Φ dom q) q r s

theorem down {X Y : B} (h : X ≤ Y) (hY : Car Y) : Car X := hY.imp (fun hY x hx => h.trans (hY x hx)) fun ⟨v, L, hL, h1⟩ => ⟨v, L, hL, h.trans h1⟩
theorem behind {X} (hX : Car X) : ∃ x ∈ r.voters s, X ≤ r.vote s x := by
  rcases hX with hX | ⟨v, L, hL, h1⟩
  · obtain ⟨x, hx⟩ := T.counted.someone s T.good.toOnTime
    exact ⟨x, hx, hX x hx⟩
  · obtain ⟨x, hx, h2⟩ := (T.sound s).voted v L hL
    exact ⟨x, hx, h1.trans h2⟩
/-- Two such blocks are on one chain. -/
theorem carried_one {X Y} (hX : Car X) (hY : Car Y) : OneChain X Y := by
  rcases hX with hX | hX
  · obtain ⟨x, hx, h⟩ := T.behind hY
    exact T.chain.tree _ _ _ (hX x hx) h
  rcases hY with hY | hY
  · obtain ⟨x, hx, h⟩ := T.behind (Or.inr hX)
    exact T.chain.tree _ _ _ h (hY x hx)
  · obtain ⟨v, L, hL, h1⟩ := hX
    obtain ⟨w, M, hM, h2⟩ := hY
    exact one_down T.chain.tree ((T.sound s).one v w L hL M hM) h1 h2
theorem holds_carried {u i X} (hi : i ≤ s) (hX : X ∈ (P).holds r u i) : Car X := by
  rcases holds_fixed hX with ⟨j, hj, h⟩ | h
  · exact Or.inl (T.before j (by omega) X h)
  · rcases hi.lt_or_eq with hi | rfl
    · exact Or.inl (T.before i hi X (Or.inr h))
    · exact Or.inr h
theorem root_carried {v t} (ht : t ≤ 4 * (s + 1) + 2) : Car (Φ v t).root := by
  refine T.down (T.chain.climbs v t _ ht) ?_
  rcases T.law.root v (s + 1) with h | ⟨u, i, hi, X, hX, h⟩
  · exact Or.inl fun x _ => h.le.trans bot_le
  · exact T.down h (T.holds_carried (by omega) hX)
theorem uncontested {C} (hC : ∀ X, Car X → OneChain C X) : r.Uncontested P (s + 1) C := fun _ _ hi X hX => hC X (T.holds_carried (by omega) hX)

/-- A node has such a block in time, unless its root is against it. -/
theorem there {X w} (hX : Car X) (hw : w ∈ r.up s 2) (hr : (Φ w (4 * s + 2)).root ≤ X) : X ∈ r.has w (4 * s + 2) := by
  obtain ⟨x, hx, h⟩ := T.behind hX
  exact T.knows.below w _ _ (T.good.blocks x hx w hw (hr.trans h)) X h

/-- A node that has the votes from 3 delays on finds an optimistic lock of the slot backed. -/
theorem quick_heavy {C w} (hC : Quickly q s C) (hw : w ∈ r.up s 3) {S : Look V B} {t : Nat} (ht : 4 * s + 3 ≤ t) (hr : (Φ w t).root ≤ C)
    (h1 : (r.look w s 3 t).resolved ⊆ S.resolved) (h2 : r.seen w s 3 ⊆ S.all) : Heavy count committee s S C := by
  obtain ⟨n, rfl⟩ := T.start hC
  obtain ⟨v, L, hL, hCL⟩ := hC
  obtain ⟨-, -, ⟨t', -, -, h3⟩, -⟩ := T.rule.may v n 2 (Or.inr rfl) L hL
  obtain ⟨b1, b2⟩ := T.reaches _ T.good v ⟨L, hL⟩ w hw
  have h4 : backers (r.look v (n + 1) 2 t') L.block ∩ committee (n + 1) ⊆ (votedTwice S.all ∪ support S.resolved S.all C) ∩ committee (n + 1) := by
    rintro x ⟨⟨X, hX, hLX⟩, hx⟩
    refine ⟨?_, hx⟩
    by_cases h5 : x ∈ votedTwice S.all
    · exact Or.inl h5
    refine Or.inr ⟨⟨X, h1 ⟨(b1 x X hX.1).resolve_right fun h => h5 (twice_mono h2 h), ?_, ?_⟩, hCL.trans hLX⟩, once_iff.1 h5⟩
    · exact b2 X hX.2.1 ((T.chain.climbs w _ _ (by omega)).trans (hr.trans (hCL.trans hLX)))
    · exact (T.chain.roots w _).le.trans (hr.trans (hCL.trans hLX))
  have h5 := Set.ncard_le_ncard h4 (Set.toFinite _)
  unfold ThreeQuarters at h3
  exact h3.trans (Nat.mul_le_mul_left 4 h5)

/-! ### Results -/

theorem reading : ∃ qr : r.Reading P, qr.clear = r.Uncontested P := uncontestedReads T.counts T.domain T.knows T.finite T.chain T.law

theorem all_view {C w} (hC : All s C) (hw : w ∈ r.up s 5) (hr : (Φ w (4 * s + 5)).root ≤ C) : Majority count s (r.view twoProposals w s).resolved (r.view twoProposals w s).all C :=
  T.counted.all s C T.good.toOnTime hC w (T.chain.before s 2 5 (by omega) hw) (4 * s + 5) (by omega) (fun x hx => hr.trans (hC x hx)) w 5 _ _
    ((resolved_mono T.chain (T.chain.before s 3 5 (by omega) hw) (by omega) (by omega) le_rfl).trans Set.subset_union_left) (view_le T.chain hw)
theorem quick_view {C w} (hC : Quickly q s C) (hw : w ∈ r.up s 5) (hr : (Φ w (4 * s + 5)).root ≤ C) : Heavy count committee s (r.view twoProposals w s) C :=
  T.quick_heavy hC (T.chain.before s 3 5 (by omega) hw) (by omega) hr Set.subset_union_left Set.subset_union_left
theorem view_looked {w} (hw : w ∈ r.up s 5) : heard (r.view twoProposals w s).all ⊆ committee s ∧ FewTwice count committee s (r.view twoProposals w s).all :=
  T.looked (show Backed _ (r.seen w s 5) from view_le T.chain hw)

/-- What a result extends is on one chain with such a block. -/
theorem found_carried {C X} (hC : r.Found s C) (hX : Car X) : OneChain C X := by
  obtain ⟨qr, -⟩ := T.reading
  obtain ⟨y, R, hR, hCR⟩ := hC
  have hy := awake_of T.chain hR
  have hy5 := T.chain.before s 5 6 (by omega) hy
  have hm := T.counted.own s C y hy (qr.sound y s R C hR hCR)
  rcases T.carried_one hX (T.root_carried (v := y) (t := 4 * s + 5) (by omega)) with h | h
  · exact T.chain.tree _ _ R hCR ((h.trans (T.chain.climbs y _ _ (by omega))).trans (qr.aboveRoot y s R hR))
  · rcases hX with hX | hX
    · exact T.counted.one s _ _ _ view_sub hm (T.all_view hX hy5 h)
    · exact (Heavy.majority T.counts T.chain.tree view_sub (T.view_looked hy5).1 (T.quick_view hX hy5 h) hm).symm
theorem found_view {C w} (hC : r.Found s C) (hw : w ∈ r.up s 5) (hr : (Φ w (4 * s + 5)).root ≤ C) :
    Majority count s (r.view twoProposals w s).resolved (r.view twoProposals w s).all C ∧ InTime r w s C := by
  obtain ⟨qr, -⟩ := T.reading
  obtain ⟨y, R, hR, hCR⟩ := hC
  exact T.counted.passed s C T.good y (awake_of T.chain hR) (qr.sound y s R C hR hCR) w hw hr
theorem found_found {C C'} (hC : r.Found s C) (hC' : r.Found s C') : OneChain C C' := by
  obtain ⟨qr, -⟩ := T.reading
  obtain ⟨y, R, hR, hCR⟩ := id hC'
  have hy := awake_of T.chain hR
  have hy5 := T.chain.before s 5 6 (by omega) hy
  rcases T.found_carried hC (T.root_carried (v := y) (t := 4 * s + 5) (by omega)) with h | h
  · exact T.chain.tree _ _ R ((h.trans (T.chain.climbs y _ _ (by omega))).trans (qr.aboveRoot y s R hR)) hCR
  · exact T.counted.one s _ _ _ view_sub (T.found_view hC hy5 h).1 (T.counted.own s C' y hy (qr.sound y s R C' hR hCR))

/-- What the next votes extend. -/
@[expose] def Solid (_ : Slot k c committee rank Φ dom q r s) (X : B) : Prop := Car X ∨ r.Found s X
theorem solid_one {X Y} (hX : T.Solid X) (hY : T.Solid Y) : OneChain X Y :=
  hX.elim (fun hX => hY.elim (T.carried_one hX) fun hY => (T.found_carried hY hX).symm) fun hX => hY.elim (T.found_carried hX) (T.found_found hX)
theorem fixed_solid {X} (hX : Fixed q r s X) : T.Solid X := hX.elim Or.inr fun h => Or.inl (Or.inr h)

/-! ### The next vote -/

theorem ready {w} (hw : w ∈ r.up s 5) : r.Ready P w s := fun _ _ hi X hX hr =>
  ⟨X, T.chain.stores w _ _ (by omega) (T.there (T.holds_carried hi hX) (T.chain.before s 2 5 (by omega) hw) ((T.chain.climbs w (4 * s + 2) (4 * s + 5) (by omega)).trans hr)), le_rfl⟩

/-- A walk of a voter passes an optimistic lock, if no lock of the node is against it. -/
theorem quick_reach {C w L H} (hC : Quickly q s C) (hw : w ∈ r.up s 5) (hr : (Φ w (4 * s + 5)).root ≤ C) (hL : ∀ X ∈ L, OneChain C X)
    (hH : H ∈ (P).heads w s L (r.view twoProposals w s)) : C ≤ H := by
  obtain ⟨X, hX, hwk, he⟩ := hH
  have hu := T.uncontested fun X hX => T.carried_one (Or.inr hC) hX
  have hCw := T.there (Or.inr hC) (T.chain.before s 2 5 (by omega) hw) ((T.chain.climbs w (4 * s + 2) (4 * s + 5) (by omega)).trans hr)
  have hd := T.domain
  have one : OneChain C X := hX.1.elim (fun e => by rw [e, forHead_root]; exact Or.inr hr) (hL X)
  refine one.elim (·.trans (walk_le hwk)) fun hle => ?_
  have hRX : (Φ w (4 * s + 5)).root ≤ X := forHead_root.symm.le.trans (hX.2 (Or.inl rfl))
  have hin : ((Φ w (4 * s + 5)).inside (dom w s)).Fits C := T.law.stays w (s + 1) (4 * s + 5) (by omega) _ le_rfl C (Or.inl (T.chain.stores w _ _ (by omega) hCw)) hu _ (hd.below w s)
    (hd.frozen w s (T.chain.stores w _ _ (by omega) hCw)) fun u i hi Y hY hrY => let ⟨W, hW, hYW⟩ := T.ready hw u i (by omega) Y hY hrY; hd.below w s W (hd.frozen w s hW) Y hYW
  have hin : (forHead Φ dom w s (r.view twoProposals w s).time).Fits C := by
    change (forHead Φ dom w s (4 * s + 5)).Fits C
    rwa [forHead_vote]
  rcases hin with hin | hin
  · have hl := T.view_looked hw
    exact walk_le (heavy_passes view_sub T.counts T.chain.tree ((T.finite w _).subset forHead_sub) hle hl.1 hl.2 (T.quick_view hC hw hr)
      (fun E h1 h2 => cross_between hin ((hX.2 (Or.inl rfl)).trans h1.le) h2) hwk he).2
  · exact (hin.trans (hX.2 (Or.inl rfl))).trans (walk_le hwk)

/-- **All votes of the next slot extend it.** -/
theorem next {C} (hC : T.Solid C) : All (s + 1) C := by
  obtain ⟨qr, hq⟩ := T.reading
  have hb := (TwoProposers.twoProposalsOk V B).1
  obtain ⟨place, hp⟩ := T.rule.order (s + 1)
  have key : ∀ n, ∀ w ∈ r.voters (s + 1), place w = n → C ≤ r.vote (s + 1) w := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    rintro w hw rfl
    have hw5 := T.chain.joined s hw
    have hroot := T.root_carried (v := w) (t := 4 * s + 5) (by omega)
    have one : ∀ {X}, Car X → OneChain C X := fun hX => T.solid_one hC (Or.inl hX)
    -- no lock is against it, also not one that rests on votes of this slot
    have hl : ∀ X ∈ r.locks P w (s + 1), OneChain C X := fun X hX => by
      rcases binds_from hX with ⟨Y, hY, h⟩ | ⟨-, E, hE, h⟩
      · exact one (T.down h (T.holds_carried le_rfl hY))
      · obtain ⟨x, hx, h1, h2⟩ := T.early_voter hE
        exact T.chain.tree _ _ _ (ih _ (hp w hw x hx h2) x hx rfl) (h.trans h1)
    rcases one hroot with h | h
    · exact h.trans (vote_root T.chain qr hb hw)
    have hu := T.uncontested fun X hX => one hX
    have maj : Majority count s (r.view twoProposals w s).resolved (r.view twoProposals w s).all C → InTime r w s C → C ≤ r.vote (s + 1) w := fun h1 h2 =>
      vote_majority T.chain qr hb hw h1 hl (hq ▸ hu) (qr.isAble s w hw5 (T.ready hw5) C h2)
    rcases hC with (hA | hQ) | hF
    · exact maj (T.all_view hA hw5 h) ⟨C, T.chain.stores w _ _ (by omega) (T.there (Or.inl hA) (T.chain.before s 2 5 (by omega) hw5) ((T.chain.climbs w (4 * s + 2) (4 * s + 5) (by omega)).trans h)), le_rfl⟩
    · obtain ⟨H, hH, hpk⟩ := voter_head T.chain hw
      exact (T.quick_reach hQ hw5 h hl hH).trans (hb.up _ _ _ _ _ (fun Q hQ => (T.chain.onParent _ _ Q hQ.1).1) hpk)
    · obtain ⟨h1, h2⟩ := T.found_view hF hw5 h
      exact maj h1 h2
  exact fun w hw => key _ w hw rfl

/-- What a node confirms is such a block. -/
theorem confirmed {v C} (hC : r.Confirms P v s C) : T.Solid C := by
  obtain ⟨qr, -⟩ := T.reading
  obtain ⟨⟨R, hR, hCR⟩, -⟩ := hC
  exact (output_from qr hR hCR).elim Or.inr fun h => Or.inl (T.down h (T.root_carried (by omega)))

/-- Every awake node confirms what all voted for. -/
theorem confirms {v C} (hC : All s C) (hv : v ∈ r.awake s) : r.Confirms P v s C := by
  obtain ⟨qr, hq⟩ := T.reading
  have one : ∀ {X}, Car X → OneChain C X := fun hX => T.carried_one (Or.inl hC) hX
  refine ⟨in_output T.chain T.counted qr T.good.toOnTime hC (hq ▸ T.uncontested fun X hX => one hX) (one (T.root_carried (by omega))) hv, fun X hX => ?_⟩
  rcases vetoes_from hX with ⟨Y, hY, h⟩ | ⟨E, hE, h⟩
  · exact one (T.down h (T.holds_carried le_rfl hY))
  · obtain ⟨x, hx, h1⟩ := (T.sound (s + 1)).voted v E hE
    exact T.chain.tree _ _ _ (T.next (Or.inl (Or.inl hC)) x hx) (h.trans h1)
end Slot

/-! ## From a good start -/

namespace Given
variable (G : Given k c committee rank Φ dom q r)
include G

/-- **In a good run all votes extend what was fixed before.** -/
theorem follow : ∀ s, (∀ i < s, r.Good (P).toCount i) → ∀ j < s, ∀ X, Fixed q r j X → All s X := by
  intro s
  induction s with
  | zero => omega
  | succ s ih =>
    intro hs j hj X hX
    have T : Slot k c committee rank Φ dom q r s := { G with good := hs s (Nat.lt_succ_self s), before := ih fun i hi => hs i (by omega) }
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
    · exact T.next (Or.inl (Or.inl (T.before j h X hX)))
    · exact T.next (T.fixed_solid hX)
theorem slot {s} (hs : ∀ i ≤ s, r.Good (P).toCount i) : Slot k c committee rank Φ dom q r s :=
  { G with good := hs s le_rfl, before := G.follow s fun i hi => hs i hi.le }
theorem later {s} (hs : ∀ i ≤ s, r.Good (P).toCount i) {C} (hC : (G.slot hs).Solid C) : ∀ s' ≥ s, (∀ i ≤ s', r.Good (P).toCount i) → All (s' + 1) C := by
  intro s' h
  induction s', h using Nat.le_induction with
  | base => exact fun _ => (G.slot hs).next hC
  | succ n hn ih => exact fun h => (G.slot h).next (Or.inl (Or.inl (ih fun i hi => h i (by omega))))

theorem solid_safe {s} (hs : ∀ i ≤ s, r.Good (P).toCount i) {C} (hC : (G.slot hs).Solid C) :
    (∀ s' ≥ s, (r.outcome P).Settled k 0 s' → All (s' + 1) C) ∧ (∀ s' > s, (r.outcome P).Settled k 0 s' → ∀ w ∈ r.awake s', r.Confirms P w s' C) ∧
      ∀ s' ≥ s, ∀ hs' : ∀ i ≤ s', r.Good (P).toCount i, (G.slot hs').Solid C := by
  have all : ∀ s' > s, (∀ i ≤ s', r.Good (P).toCount i) → All s' C := fun s' h hs' => by
    obtain ⟨n, rfl⟩ : ∃ n, s' = n + 1 := ⟨s' - 1, by omega⟩
    exact G.later hs hC n (by omega) fun i hi => hs' i (by omega)
  refine ⟨fun s' h hs' => G.later hs hC s' h fun i => hs'.1 i (Nat.zero_le i), fun s' h hs' w hw => ?_, fun s' h hs' => ?_⟩
  · exact (G.slot fun i => hs'.1 i (Nat.zero_le i)).confirms (all s' h fun i => hs'.1 i (Nat.zero_le i)) hw
  · rcases h.lt_or_eq with h | rfl
    · exact Or.inl (Or.inl (all s' h hs'))
    · exact hC

/-- **Safe**, also what is shown early. -/
theorem safe : (r.outcome P).Safe k 0 ∧ q.Safe (r.outcome P) k 0 := by
  have good : ∀ {s}, (r.outcome P).Settled k 0 s → ∀ i ≤ s, r.Good (P).toCount i := fun hs i => hs.1 i (Nat.zero_le i)
  have pair : ∀ {s s' C C'} (hs : (r.outcome P).Settled k 0 s) (hs' : (r.outcome P).Settled k 0 s'), (G.slot (good hs)).Solid C → (G.slot (good hs')).Solid C' → OneChain C C' := by
    intro s s' C C' hs hs' h h'
    rcases le_total s s' with hle | hle
    · exact (G.slot (good hs')).solid_one ((G.solid_safe (good hs) h).2.2 s' hle (good hs')) h'
    · exact (G.slot (good hs)).solid_one h ((G.solid_safe (good hs') h').2.2 s hle (good hs))
  have shown : ∀ {s v C} (hs : (r.outcome P).Settled k 0 s), q.Shows v s C → (G.slot (good hs)).Solid C := fun hs ⟨L, hL, h⟩ => Or.inl (Or.inr ⟨_, L, hL, h⟩)
  constructor
  · intro s v C hs hC
    have hC := (G.slot (good hs)).confirmed hC
    obtain ⟨h1, h2, -⟩ := G.solid_safe (good hs) hC
    exact ⟨h1, h2, fun s' v' C' hs' hC' => pair hs hs' hC ((G.slot (good hs')).confirmed hC')⟩
  · intro s v C hs hC
    have hC := shown hs hC
    obtain ⟨h1, h2, -⟩ := G.solid_safe (good hs) hC
    exact ⟨h1, h2, fun s' v' C' hs' hC' => pair hs hs' hC (hC'.elim (G.slot (good hs')).confirmed (shown hs'))⟩
end Given
end

end Consensus.Layers.Optimistic
end

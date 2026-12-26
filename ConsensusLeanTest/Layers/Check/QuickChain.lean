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

/-! ## The locks of a node, write by write -/

section
variable {V B : Type} [PartialOrder B] [OrderBot B] {last : Nat → Set (Lock B) → Nat} {s : Nat}

theorem store_from {l : Limits B} {H : Set (Lock B)} {L : Lock B} (hL : L ∈ l.store H) : ∃ M ∈ H, L.block ≤ M.block ∧ L.last = M.last := by
  obtain ⟨M, hM, rfl⟩ := hL
  exact ⟨M, hM, pull_le⟩
theorem store_fits {l : Limits B} {H : Set (Lock B)} {L : Lock B} (hL : L ∈ l.store H) : l.Fits L.block := by
  obtain ⟨M, -, rfl⟩ := hL
  exact pull_fits
theorem store_keeps {l : Limits B} {H : Set (Lock B)} {L : Lock B} (hL : L ∈ H) (h : l.Fits L.block) : ∃ M ∈ l.store H, M.block = L.block ∧ M.last = L.last :=
  ⟨_, ⟨L, hL, rfl⟩, pull_eq h le_rfl, rfl⟩

/-- Older locks only move back at writes. -/
theorem writes_older : ∀ {ws : List (Write V B)} {S : Stock B}, ∀ L ∈ (ws.foldl (Stock.write last s) S).older, ∃ M ∈ S.older, L.block ≤ M.block ∧ L.last = M.last
  | [], _, L, hL => ⟨L, hL, le_rfl, rfl⟩
  | w :: _, S, L, hL =>
    let ⟨_, hM, h1, h2⟩ := writes_older (S := S.write last s w) L hL
    let ⟨N, hN, h3, h4⟩ := store_from (l := w.limits) (H := S.older) hM
    ⟨N, hN, h1.trans h3, h2.trans h4⟩
theorem writes_recent : ∀ {ws : List (Write V B)} {S : Stock B}, ∀ L ∈ (ws.foldl (Stock.write last s) S).recent, ∃ M ∈ S.recent, L.block ≤ M.block ∧ L.last = M.last
  | [], _, L, hL => ⟨L, hL, le_rfl, rfl⟩
  | w :: _, S, L, hL =>
    let ⟨_, hM, h1, h2⟩ := writes_recent (S := S.write last s w) L hL
    let ⟨N, hN, h3, h4⟩ := store_from (l := w.limits) (H := S.recent) hM
    ⟨N, hN, h1.trans h3, h2.trans h4⟩
theorem writes_new : ∀ {ws : List (Write V B)} {S : Stock B}, ∀ L ∈ (ws.foldl (Stock.write last s) S).new, (∃ M ∈ S.new, L.block ≤ M.block ∧ L.last = M.last) ∨ ∃ w ∈ ws, L.block ≤ w.block ∧ ∃ H : Set (Lock B), L.last = last s H
  | [], _, L, hL => Or.inl ⟨L, hL, le_rfl, rfl⟩
  | w :: _, S, L, hL => by
    rcases writes_new (S := S.write last s w) L hL with ⟨M, hM | hM, h1, h2⟩ | ⟨w', hw', h⟩
    · obtain ⟨N, hN, h3, h4⟩ := store_from hM
      exact Or.inl ⟨N, hN, h1.trans h3, h2.trans h4⟩
    · obtain ⟨_, rfl, h3, h4⟩ := store_from hM
      exact Or.inr ⟨w, List.mem_cons_self, h1.trans h3, _, h2.trans h4⟩
    · exact Or.inr ⟨w', List.mem_cons_of_mem _ hw', h⟩
/-- An older lock stays where it is, if no write rules its block out. -/
theorem writes_keep : ∀ {ws : List (Write V B)} {S : Stock B} {L : Lock B}, L ∈ S.older → (∀ w ∈ ws, w.limits.Fits L.block) → ∃ M ∈ (ws.foldl (Stock.write last s) S).older, M.block = L.block ∧ M.last = L.last
  | [], _, L, hL, _ => ⟨L, hL, rfl, rfl⟩
  | w :: _, S, L, hL, h => by
    obtain ⟨M, hM, h1, h2⟩ := store_keeps hL (h w List.mem_cons_self)
    obtain ⟨N, hN, h3, h4⟩ := writes_keep (S := S.write last s w) hM fun w' hw' => h1 ▸ h w' (List.mem_cons_of_mem _ hw')
    exact ⟨N, hN, h3.trans h1, h4.trans h2⟩
end

section
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V} {rank : B → Nat} {Φ : V → Nat → Limits B} {dom : V → Nat → Set B} {q : Quick V B} {r : Run V B}

/-- The level, but with the blocks that a node confirmed early in a slot among those on which it holds locks. Finality may use them. -/
noncomputable abbrev wide (k c : Nat) (committee : Nat → Set V) (rank : B → Nat) (Φ : V → Nat → Limits B) (dom : V → Nat → Set B) (q : Quick V B) : Parts V B :=
  let P := goldilocks k c committee rank Φ dom q
  ⟨P.toCount, P.ballot, P.binds, P.vetoes, fun r v s => P.holds r v s ∪ {X | ∃ w ∈ q.all v s, X = w.block}⟩

omit [Finite V] in
theorem wide_follows (h : r.Follows (goldilocks k c committee rank Φ dom q)) : r.Follows (wide k c committee rank Φ dom q) :=
  ⟨h.tree, h.start, h.genuine, h.before, h.keeps, h.stores, h.roots, h.climbs, h.joined, h.results, h.asleep, h.onParent, h.votes, h.proposes⟩

/-- What is given. -/
structure Given (k c : Nat) (committee : Nat → Set V) (rank : B → Nat) (Φ : V → Nat → Limits B) (dom : V → Nat → Set B) (q : Quick V B) (r : Run V B) : Prop where
  chain : r.Follows (wide k c committee rank Φ dom q)
  rule : q.Rule (Today.locks count committee k c) Φ (addsUp k c) count committee twoProposals r
  few : ∀ s, 2 * (r.others s).ncard < (committee s).ncard
  domain : Domain r dom
  knows : Knows r.has
  finite : ∀ v t, (Φ v t).cross.Finite
  law : UntilVote Φ (wide k c committee rank Φ dom q) r
  /-- At a count what was confirmed early in the slot that has begun can matter too. -/
  late : ∀ v s, ∀ t ≤ 4 * s + 2, ∀ i ≤ t, ∀ C, C ∈ r.has v i → r.Uncontested (wide k c committee rank Φ dom q) s C → (∀ u, ∀ w ∈ q.all u s, OneChain C w.block) → (Φ v t).Fits C
  /-- And so it is at a write after the vote. -/
  lateFits : ∀ v s, ∀ w ∈ q v (s + 1) 2, ∀ C, C ∈ r.has v (4 * (s + 1)) → r.Uncontested (wide k c committee rank Φ dom q) (s + 1) C → (∀ u, ∀ w' ∈ q.all u (s + 1), OneChain C w'.block) → w.limits.Fits C
  earlyFits : ∀ v s, ∀ w ∈ q v (s + 1) 1, ∀ C, C ∈ r.has v (4 * (s + 1)) → r.Uncontested (wide k c committee rank Φ dom q) (s + 1) C → w.limits.Fits C
  /-- The node has the blocks of the votes. -/
  blocks : ∀ v s, ∀ w ∈ q.all v (s + 1), ∀ x ∈ w.votes.resolved, x.2 ∈ r.has v (4 * (s + 1) + 2)

/-- A block above `X` was confirmed early in the slot. -/
@[expose] def Quickly (q : Quick V B) (s : Nat) (X : B) : Prop := ∃ v, ∃ w ∈ q.all v s, X ≤ w.block
@[expose] def Fixed (q : Quick V B) (r : Run V B) (s : Nat) (X : B) : Prop := r.Found s X ∨ Quickly q s X

theorem quickly_of {v s d X} {w : Write V B} (hd : d = 1 ∨ d = 2) (hw : w ∈ q v s d) (h : X ≤ w.block) : Quickly q s X :=
  ⟨v, w, List.mem_append.2 (hd.imp (by rintro rfl; exact hw) (by rintro rfl; exact hw)), h⟩

/-! ## Where locks come from -/

theorem after_older {v s} {S : Stock B} : ∀ L ∈ ((Quick.after (Today.locks count committee k c) Φ (addsUp k c) q twoProposals r) v s S).older, ∃ M ∈ S.older, L.block ≤ M.block ∧ L.last = M.last := by
  classical
  intro L hL
  change L ∈ (if v ∈ r.up s 5 then _ else _ : Stock B).older at hL
  split at hL
  · obtain ⟨M, hM, rfl⟩ := hL
    obtain ⟨N, hN, h1, h2⟩ := writes_older M hM
    have h3 := (Today.today_lowers (k := k) (c := c) (committee := committee) (Φ := Φ)).1 v s (r.used twoProposals v s) M
    exact ⟨N, hN, h3.1.trans h1, h3.2.trans h2⟩
  · exact writes_older L hL
theorem after_recent {v s} {S : Stock B} : ∀ L ∈ ((Quick.after (Today.locks count committee k c) Φ (addsUp k c) q twoProposals r) v s S).recent, ∃ M ∈ S.recent, L.block ≤ M.block ∧ L.last = M.last := by
  classical
  intro L hL
  change L ∈ (if v ∈ r.up s 5 then _ else _ : Stock B).recent at hL
  split at hL
  · obtain ⟨M, hM, h1, h2⟩ := store_from hL
    obtain ⟨N, hN, h3, h4⟩ := writes_recent M hM
    exact ⟨N, hN, h1.trans h3, h2.trans h4⟩
  · exact writes_recent L hL
theorem after_new {v s} {S : Stock B} (hS : S.new = ∅) : ∀ L ∈ ((Quick.after (Today.locks count committee k c) Φ (addsUp k c) q twoProposals r) v s S).new, ∃ w ∈ q v (s + 1) 1, L.block ≤ w.block ∧ ∃ H : Set (Lock B), L.last = addsUp k c (s + 1) H := by
  classical
  have key : ∀ L ∈ (q.ready (addsUp k c) v s S).new, ∃ w ∈ q v (s + 1) 1, L.block ≤ w.block ∧ ∃ H : Set (Lock B), L.last = addsUp k c (s + 1) H := fun L hL =>
    (writes_new L hL).resolve_left fun ⟨M, hM, _⟩ => by rw [hS] at hM; exact hM
  intro L hL
  change L ∈ (if v ∈ r.up s 5 then _ else _ : Stock B).new at hL
  split at hL
  · obtain ⟨M, hM, h1, h2⟩ := store_from hL
    obtain ⟨w, hw, h3, H, h4⟩ := key M hM
    exact ⟨w, hw, h1.trans h3, H, h2.trans h4⟩
  · exact key L hL

/-- The locks of a node just before it counts slot `s`. -/
noncomputable abbrev atCount (k c : Nat) (committee : Nat → Set V) (Φ : V → Nat → Limits B) (q : Quick V B) (r : Run V B) (v : V) (s : Nat) : Stock B :=
  (q v (s + 1) 2).foldl (Stock.write (addsUp k c) (s + 1)) (Quick.after (Today.locks count committee k c) Φ (addsUp k c) q twoProposals r v s
    (Quick.stock (Today.locks count committee k c) Φ (addsUp k c) q twoProposals r v s))

omit [Finite V] in
theorem stock_new (v : V) : ∀ s, ((Quick.stock (Today.locks count committee k c) Φ (addsUp k c) q twoProposals r) v s).new = ∅
  | 0 => rfl
  | _ + 1 => rfl
theorem count_older {v s} : ∀ L ∈ ((atCount k c committee Φ q r) v s).older, ∃ M ∈ ((Quick.stock (Today.locks count committee k c) Φ (addsUp k c) q twoProposals r) v s).older, L.block ≤ M.block ∧ L.last = M.last := fun L hL =>
  let ⟨M, hM, h1, h2⟩ := writes_older L hL
  let ⟨N, hN, h3, h4⟩ := after_older M hM
  ⟨N, hN, h1.trans h3, h2.trans h4⟩
theorem count_recent {v s} : ∀ L ∈ ((atCount k c committee Φ q r) v s).recent, ∃ M ∈ ((Quick.stock (Today.locks count committee k c) Φ (addsUp k c) q twoProposals r) v s).recent, L.block ≤ M.block ∧ L.last = M.last := fun L hL =>
  let ⟨M, hM, h1, h2⟩ := writes_recent L hL
  let ⟨N, hN, h3, h4⟩ := after_recent M hM
  ⟨N, hN, h1.trans h3, h2.trans h4⟩
theorem count_new {v s} : ∀ L ∈ ((atCount k c committee Φ q r) v s).new, ∃ w ∈ q.all v (s + 1), L.block ≤ w.block ∧ ∃ H : Set (Lock B), L.last = addsUp k c (s + 1) H := by
  intro L hL
  rcases writes_new L hL with ⟨M, hM, h1, h2⟩ | ⟨w, hw, h⟩
  · obtain ⟨w, hw, h3, H, h4⟩ := after_new (stock_new v s) M hM
    exact ⟨w, List.mem_append_left _ hw, h1.trans h3, H, h2.trans h4⟩
  · exact ⟨w, List.mem_append_right _ hw, h⟩

/-- What the count of slot `s` makes of these locks: it may store them where its limits move them. -/
theorem counted_from {v s} {H : Set (Lock B)} {L : Lock B} (hL : L ∈ if r.result v s = Option.none then H else (Φ v (4 * s + 6)).store H) : ∃ M ∈ H, L.block ≤ M.block ∧ L.last = M.last := by
  split at hL
  · exact ⟨L, hL, le_rfl, rfl⟩
  · exact store_from hL

/-- The stock before the count, stored if there is a result. -/
noncomputable abbrev kept (k c : Nat) (committee : Nat → Set V) (Φ : V → Nat → Limits B) (q : Quick V B) (r : Run V B) (v : V) (s : Nat) : Stock B :=
  open Classical in if r.result v s = Option.none then atCount k c committee Φ q r v s else (atCount k c committee Φ q r v s).stored (Φ v (4 * s + 6))

omit [Finite V] in
theorem kept_from {v s} : (∀ L ∈ ((kept k c committee Φ q r) v s).older, ∃ M ∈ ((atCount k c committee Φ q r) v s).older, L.block ≤ M.block ∧ L.last = M.last) ∧ (∀ L ∈ ((kept k c committee Φ q r) v s).recent, ∃ M ∈ ((atCount k c committee Φ q r) v s).recent, L.block ≤ M.block ∧ L.last = M.last) ∧
    ∀ L ∈ ((kept k c committee Φ q r) v s).new, ∃ M ∈ ((atCount k c committee Φ q r) v s).new, L.block ≤ M.block ∧ L.last = M.last := by
  unfold kept
  split
  · exact ⟨fun L hL => ⟨L, hL, le_rfl, rfl⟩, fun L hL => ⟨L, hL, le_rfl, rfl⟩, fun L hL => ⟨L, hL, le_rfl, rfl⟩⟩
  · exact ⟨fun L hL => store_from hL, fun L hL => store_from hL, fun L hL => store_from hL⟩

/-- The locks after the count: those kept, and new ones, which no lock is against. -/
theorem stock_succ {v s} : (∀ L ∈ ((Quick.stock (Today.locks count committee k c) Φ (addsUp k c) q twoProposals r) v (s + 1)).older, s + 2 ≤ L.last ∧ (L ∈ ((kept k c committee Φ q r) v s).older ∪ ((kept k c committee Φ q r) v s).recent ∨
      ∃ N ∈ (Today.locks count committee k c).writes s (fun i _ => r.notes v i) ((kept k c committee Φ q r) v s).older, L.block ≤ highestUpTo (fun X => ∀ M ∈ ((kept k c committee Φ q r) v s).all, OneChain X M.block) N.block ∧ L.last = N.last)) ∧
    ∀ L ∈ ((Quick.stock (Today.locks count committee k c) Φ (addsUp k c) q twoProposals r) v (s + 1)).recent, s + 2 ≤ L.last ∧ L ∈ ((kept k c committee Φ q r) v s).new := by
  constructor
  · rintro L ⟨hL, hl⟩
    refine ⟨hl, hL.imp id fun hL => ?_⟩
    obtain ⟨_, ⟨⟨N, hN, rfl⟩, -⟩, h1, h2⟩ := store_from hL
    exact ⟨N, hN, h1, h2⟩
  · exact fun L ⟨hL, hl⟩ => ⟨hl, hL⟩

/-- Where a lock of a node comes from: this node confirmed its block early in some slot, or a rule wrote it at a count. -/
theorem stock_own {v : V} : ∀ s, (∀ L ∈ ((Quick.stock (Today.locks count committee k c) Φ (addsUp k c) q twoProposals r) v s).older, s < L.last ∧ ∃ j < s, (∃ w ∈ q.all v j, L.block ≤ w.block ∧ ∃ H : Set (Lock B), L.last = addsUp k c j H) ∨
      ∃ H, ∃ N ∈ (Today.locks count committee k c).writes j (fun i _ => r.notes v i) H, L.block ≤ N.block ∧ L.last = N.last ∧ j + 2 ≤ N.last) ∧
    ∀ L ∈ ((Quick.stock (Today.locks count committee k c) Φ (addsUp k c) q twoProposals r) v s).recent, ∃ w ∈ q.all v s, L.block ≤ w.block ∧ ∃ H : Set (Lock B), L.last = addsUp k c s H := by
  intro s
  induction s with
  | zero => exact ⟨fun L hL => hL.elim, fun L hL => hL.elim⟩
  | succ s ih =>
    obtain ⟨k1, k2, k3⟩ := kept_from (k := k) (c := c) (committee := committee) (Φ := Φ) (q := q) (r := r) (v := v) (s := s)
    obtain ⟨s1, s2⟩ := stock_succ (k := k) (c := c) (committee := committee) (Φ := Φ) (q := q) (r := r) (v := v) (s := s)
    constructor
    · intro L hL
      obtain ⟨hl, (hL | hL) | ⟨N, hN, h1, h2⟩⟩ := s1 L hL
      · obtain ⟨M, hM, h1, h2⟩ := k1 L hL
        obtain ⟨N, hN, h3, h4⟩ := count_older M hM
        obtain ⟨-, j, hj, h⟩ := ih.1 N hN
        refine ⟨by omega, j, by omega, h.imp (fun ⟨w, hw, h5, H, h6⟩ => ⟨w, hw, (h1.trans h3).trans h5, H, (h2.trans h4).trans h6⟩) fun ⟨H, N', hN', h5, h6, h7⟩ => ⟨H, N', hN', (h1.trans h3).trans h5, (h2.trans h4).trans h6, h7⟩⟩
      · obtain ⟨M, hM, h1, h2⟩ := k2 L hL
        obtain ⟨N, hN, h3, h4⟩ := count_recent M hM
        obtain ⟨w, hw, h5, H, h6⟩ := ih.2 N hN
        exact ⟨by omega, s, Nat.lt_succ_self s, Or.inl ⟨w, hw, (h1.trans h3).trans h5, H, (h2.trans h4).trans h6⟩⟩
      · exact ⟨by omega, s, Nat.lt_succ_self s, Or.inr ⟨_, N, hN, h1.trans (highestUpTo_le _ _), h2, by omega⟩⟩
    · intro L hL
      obtain ⟨-, hL⟩ := s2 L hL
      obtain ⟨M, hM, h1, h2⟩ := k3 L hL
      obtain ⟨w, hw, h3, H, h4⟩ := count_new M hM
      exact ⟨w, hw, h1.trans h3, H, h2.trans h4⟩

theorem held_origin {v s} : ∀ L ∈ ((Quick.stock (Today.locks count committee k c) Φ (addsUp k c) q twoProposals r) v s).older, s < L.last ∧ ∃ j < s, Quickly q j L.block ∨
    ∃ H, ∃ N ∈ (Today.locks count committee k c).writes j (fun i _ => r.notes v i) H, L.block ≤ N.block ∧ j + 2 ≤ N.last := fun L hL =>
  let ⟨h0, j, hj, h⟩ := (stock_own s).1 L hL
  ⟨h0, j, hj, h.imp (fun ⟨w, hw, h, _⟩ => ⟨v, w, hw, h⟩) fun ⟨H, N, hN, h1, _, h2⟩ => ⟨H, N, hN, h1, h2⟩⟩

/-- Each lock rests on a result, or on three quarters of an earlier slot. -/
theorem held_fixed {v s} : ∀ L ∈ ((Quick.stock (Today.locks count committee k c) Φ (addsUp k c) q twoProposals r) v s).older, s < L.last ∧ ∃ j < s, Fixed q r j L.block := by
  intro L hL
  obtain ⟨h0, j, hj, h | ⟨H, N, hN, h1, h2⟩⟩ := held_origin (committee := committee) (k := k) (c := c) (Φ := Φ) L hL
  · exact ⟨h0, j, hj, Or.inr h⟩
  · obtain ⟨R, hR, h3⟩ := (Today.today_sound (Φ := Φ)).rests _ _ _ N hN h2
    exact ⟨h0, j, hj, Or.inl ⟨v, R, hR, h1.trans h3⟩⟩

theorem holds_fixed {v s X} (hX : X ∈ (wide k c committee rank Φ dom q).holds r v s) : (∃ j < s, Fixed q r j X) ∨ Quickly q s X := by
  obtain ⟨L, (hL | hL) | hL, rfl⟩ | ⟨w, hw, rfl⟩ := hX
  · exact Or.inl (held_fixed L hL).2
  · obtain ⟨w, hw, h, -⟩ := (stock_own s).2 L hL
    exact Or.inr ⟨v, w, hw, h⟩
  · rw [stock_new] at hL; exact hL.elim
  · exact Or.inr ⟨v, w, hw, le_rfl⟩
theorem stock_holds {v s} {L : Lock B} (hL : L ∈ ((Quick.stock (Today.locks count committee k c) Φ (addsUp k c) q twoProposals r) v s).older ∨ L ∈ ((Quick.stock (Today.locks count committee k c) Φ (addsUp k c) q twoProposals r) v s).recent) : L.block ∈ (wide k c committee rank Φ dom q).holds r v s := Or.inl ⟨L, Or.inl hL, rfl⟩
theorem binds_from {v s S X} (hX : X ∈ (wide k c committee rank Φ dom q).binds r v s S) : (∃ Y ∈ (wide k c committee rank Φ dom q).holds r v s, X ≤ Y) ∨ S.time = 4 * s + 5 ∧ ∃ w ∈ q v (s + 1) 1, X ≤ w.block := by
  classical
  obtain ⟨_, (⟨L, hL, rfl⟩ | hL) | hL, rfl⟩ := hX
  · have h1 := ((Today.today_lowers (k := k) (c := c) (committee := committee) (Φ := Φ)).1 v s S L).1
    split at hL
    · obtain ⟨M, hM, h2, -⟩ := writes_older L hL
      exact Or.inl ⟨_, stock_holds (Or.inl hM), h1.trans h2⟩
    · exact Or.inl ⟨_, stock_holds (Or.inl hL), h1⟩
  · obtain ⟨L, hL, h1, -⟩ := store_from hL
    split at hL
    · obtain ⟨M, hM, h2, -⟩ := writes_recent L hL
      exact Or.inl ⟨_, stock_holds (Or.inr hM), h1.trans h2⟩
    · exact Or.inl ⟨_, stock_holds (Or.inr hL), h1⟩
  · obtain ⟨L, hL, h1, -⟩ := store_from hL
    split at hL
    · rename_i ht
      rcases writes_new L hL with ⟨M, hM, -⟩ | ⟨w, hw, h2, -⟩
      · rw [stock_new] at hM; exact hM.elim
      · exact Or.inr ⟨ht, w, hw, h1.trans h2⟩
    · rw [stock_new] at hL; exact hL.elim
theorem vetoes_from {v s X} (hX : X ∈ (wide k c committee rank Φ dom q).vetoes r v s) : (∃ Y ∈ (wide k c committee rank Φ dom q).holds r v s, X ≤ Y) ∨ ∃ w ∈ q.all v (s + 1), X ≤ w.block := by
  obtain ⟨_, (hL | hL) | hL, rfl⟩ := hX <;> obtain ⟨M, hM, h1, -⟩ := store_from hL
  · obtain ⟨N, hN, h2, -⟩ := count_older M hM
    exact Or.inl ⟨_, stock_holds (Or.inl hN), h1.trans h2⟩
  · obtain ⟨N, hN, h2, -⟩ := count_recent M hM
    exact Or.inl ⟨_, stock_holds (Or.inr hN), h1.trans h2⟩
  · obtain ⟨w, hw, h2, -⟩ := count_new M hM
    exact Or.inr ⟨w, hw, h1.trans h2⟩

namespace Given
variable (G : Given k c committee rank Φ dom q r)
include G

theorem counts : Counts (count (V := V)) := Paper.numbersCount V
theorem counted : r.Counted (wide k c committee rank Φ dom q) := countingWorks V B (wide k c committee rank Φ dom q) r (Paper.numbersCount V) G.chain
theorem few' (s) : 2 * count s (r.others s \ r.voters s) < count s (committee s) := by
  have := Set.ncard_le_ncard (s := r.others s \ r.voters s) (t := r.others s) (fun _ h => h.1) (Set.toFinite _)
  have := G.few s
  change 2 * (r.others s \ r.voters s).ncard < (committee s).ncard
  omega
theorem sound (s) : Quick.Sound q r s := quickSound V B _ committee _ Φ _ _ q twoProposals r G.counts
  (⟨G.chain.tree, G.chain.start, G.chain.genuine, G.chain.before, G.chain.keeps, G.chain.stores, G.chain.roots, G.chain.climbs, G.chain.joined, G.chain.results, G.chain.asleep, G.chain.onParent, G.chain.votes, G.chain.proposes⟩ :
    r.Follows (goldilocks k c committee rank Φ dom q)) G.rule s (G.few' s)
theorem start {s X} (h : Quickly q s X) : ∃ n, s = n + 1 := by
  obtain ⟨v, w, hw, -⟩ := h
  cases s with
  | zero => unfold Quick.all at hw; rw [G.rule.start, G.rule.start] at hw; exact (List.not_mem_nil hw).elim
  | succ n => exact ⟨n, rfl⟩

/-- A write from before the vote rests on the vote of a voter that came before. -/
theorem early_voter {v s} {w : Write V B} (hw : w ∈ q v (s + 1) 1) : ∃ x ∈ r.voters (s + 1), w.block ≤ r.vote (s + 1) x ∧ (x, r.vote (s + 1) x) ∈ w.votes.all :=
  quarters_voter G.counts (G.rule.genuine v _ w (List.mem_append_left _ hw)) (G.few' _) (quick_allowed G.rule w (List.mem_append_left _ hw)).2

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
  good : r.Good (wide k c committee rank Φ dom q).toCount s
  arrive : q.Arrive r s
  before : ∀ j < s, ∀ X, Fixed q r j X → (r.outcome (wide k c committee rank Φ dom q)).AllVoteFor s X

namespace Slot
variable {s : Nat} (T : Slot k c committee rank Φ dom q r s)
include T

theorem down {X Y : B} (h : X ≤ Y) (hY : (Carried (wide k c committee rank Φ dom q) q r s) Y) : (Carried (wide k c committee rank Φ dom q) q r s) X := hY.imp (fun hY x hx => h.trans (hY x hx)) fun ⟨v, L, hL, h1⟩ => ⟨v, L, hL, h.trans h1⟩
theorem behind {X} (hX : (Carried (wide k c committee rank Φ dom q) q r s) X) : ∃ x ∈ r.voters s, X ≤ r.vote s x := by
  rcases hX with hX | ⟨v, L, hL, h1⟩
  · obtain ⟨x, hx⟩ := T.counted.someone s T.good.toOnTime
    exact ⟨x, hx, hX x hx⟩
  · obtain ⟨x, hx, h2⟩ := (T.sound s).voted v L hL
    exact ⟨x, hx, h1.trans h2⟩
/-- Two such blocks are on one chain. -/
theorem carried_one {X Y} (hX : (Carried (wide k c committee rank Φ dom q) q r s) X) (hY : (Carried (wide k c committee rank Φ dom q) q r s) Y) : OneChain X Y := by
  rcases hX with hX | hX
  · obtain ⟨x, hx, h⟩ := T.behind hY
    exact T.chain.tree _ _ _ (hX x hx) h
  rcases hY with hY | hY
  · obtain ⟨x, hx, h⟩ := T.behind (Or.inr hX)
    exact T.chain.tree _ _ _ h (hY x hx)
  · obtain ⟨v, L, hL, h1⟩ := hX
    obtain ⟨w, M, hM, h2⟩ := hY
    exact one_down T.chain.tree ((T.sound s).one v w L hL M hM) h1 h2
theorem holds_carried {u i X} (hi : i ≤ s) (hX : X ∈ (wide k c committee rank Φ dom q).holds r u i) : (Carried (wide k c committee rank Φ dom q) q r s) X := by
  rcases holds_fixed hX with ⟨j, hj, h⟩ | h
  · exact Or.inl (T.before j (by omega) X h)
  · rcases hi.lt_or_eq with hi | rfl
    · exact Or.inl (T.before i hi X (Or.inr h))
    · exact Or.inr h
theorem root_carried {v t} (ht : t ≤ 4 * (s + 1) + 2) : (Carried (wide k c committee rank Φ dom q) q r s) (Φ v t).root := by
  refine T.down (T.chain.climbs v t _ ht) ?_
  rcases T.law.root v (s + 1) with h | ⟨u, i, hi, X, hX, h⟩
  · exact Or.inl fun x _ => h.le.trans bot_le
  · exact T.down h (T.holds_carried (by omega) hX)
theorem uncontested {C} (hC : ∀ X, (Carried (wide k c committee rank Φ dom q) q r s) X → OneChain C X) : r.Uncontested (wide k c committee rank Φ dom q) (s + 1) C := fun _ _ hi X hX => hC X (T.holds_carried (by omega) hX)

/-- A node has such a block in time, unless its root is against it. -/
theorem there {X w} (hX : (Carried (wide k c committee rank Φ dom q) q r s) X) (hw : w ∈ r.up s 2) (hr : (Φ w (4 * s + 2)).root ≤ X) : X ∈ r.has w (4 * s + 2) := by
  obtain ⟨x, hx, h⟩ := T.behind hX
  exact T.knows.below w _ _ (T.good.blocks x hx w hw (hr.trans h)) X h

/-- A node that has the votes from 3 delays on finds an optimistic lock of the slot backed. -/
theorem quick_heavy {C w} (hC : Quickly q s C) (hw : w ∈ r.up s 3) {S : Look V B} {t : Nat} (ht : 4 * s + 3 ≤ t) (hr : (Φ w t).root ≤ C)
    (h1 : (r.look w s 3 t).resolved ⊆ S.resolved) (h2 : r.seen w s 3 ⊆ S.all) : Heavy count committee s S C := by
  obtain ⟨n, rfl⟩ := T.start hC
  obtain ⟨v, x, hx, hCL⟩ := hC
  have h3 := (quick_allowed T.rule x hx).2
  have g := T.rule.genuine v _ x hx
  obtain ⟨b1, b2⟩ := T.arrive v x hx w hw
  have hroot : r.root w (4 * (n + 1) + 3) ≤ C := (T.chain.roots w _).le.trans ((T.chain.climbs w _ _ ht).trans hr)
  have h4 : backers x.votes x.block ∩ committee (n + 1) ⊆ (votedTwice S.all ∪ support S.resolved S.all C) ∩ committee (n + 1) := by
    rintro y ⟨⟨X, hX, hLX⟩, hy⟩
    refine ⟨?_, hy⟩
    by_cases h5 : y ∈ votedTwice S.all
    · exact Or.inl h5
    refine Or.inr ⟨⟨X, h1 ⟨(b1 y X (g.1 hX)).resolve_right fun h => h5 (twice_mono h2 h), ?_, ?_⟩, hCL.trans hLX⟩, once_iff.1 h5⟩
    · exact b2 (y, X) hX (hroot.trans (hCL.trans hLX))
    · exact (T.chain.roots w _).le.trans (hr.trans (hCL.trans hLX))
  have h5 := Set.ncard_le_ncard h4 (Set.toFinite _)
  unfold ThreeQuarters at h3
  exact h3.trans (Nat.mul_le_mul_left 4 h5)

/-! ### Results -/

theorem reading : ∃ qr : r.Reading (wide k c committee rank Φ dom q), qr.clear = r.Uncontested (wide k c committee rank Φ dom q) := uncontestedReads T.counts T.domain T.knows T.finite T.chain T.law

theorem all_view {C w} (hC : (Outcome.AllVoteFor (Run.outcome r (wide k c committee rank Φ dom q))) s C) (hw : w ∈ r.up s 5) (hr : (Φ w (4 * s + 5)).root ≤ C) : Majority count s (r.view twoProposals w s).resolved (r.view twoProposals w s).all C :=
  T.counted.all s C T.good.toOnTime hC w (T.chain.before s 2 5 (by omega) hw) (4 * s + 5) (by omega) (fun x hx => hr.trans (hC x hx)) w 5 _ _
    ((resolved_mono T.chain (T.chain.before s 3 5 (by omega) hw) (by omega) (by omega) le_rfl).trans Set.subset_union_left) (view_le T.chain hw)
theorem quick_view {C w} (hC : Quickly q s C) (hw : w ∈ r.up s 5) (hr : (Φ w (4 * s + 5)).root ≤ C) : Heavy count committee s (r.view twoProposals w s) C :=
  T.quick_heavy hC (T.chain.before s 3 5 (by omega) hw) (by omega) hr Set.subset_union_left Set.subset_union_left
theorem view_looked {w} (hw : w ∈ r.up s 5) : heard (r.view twoProposals w s).all ⊆ committee s ∧ FewTwice count committee s (r.view twoProposals w s).all :=
  T.looked (show Backed _ (r.seen w s 5) from view_le T.chain hw)

/-- What a result extends is on one chain with such a block. -/
theorem found_carried {C X} (hC : r.Found s C) (hX : (Carried (wide k c committee rank Φ dom q) q r s) X) : OneChain C X := by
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
@[expose] def Solid (_ : Slot k c committee rank Φ dom q r s) (X : B) : Prop := (Carried (wide k c committee rank Φ dom q) q r s) X ∨ r.Found s X
theorem solid_one {X Y} (hX : T.Solid X) (hY : T.Solid Y) : OneChain X Y :=
  hX.elim (fun hX => hY.elim (T.carried_one hX) fun hY => (T.found_carried hY hX).symm) fun hX => hY.elim (T.found_carried hX) (T.found_found hX)
theorem fixed_solid {X} (hX : Fixed q r s X) : T.Solid X := hX.elim Or.inr fun h => Or.inl (Or.inr h)

/-! ### The next vote -/

theorem ready {w} (hw : w ∈ r.up s 5) : r.Ready (wide k c committee rank Φ dom q) w s := fun _ _ hi X hX hr =>
  ⟨X, T.chain.stores w _ _ (by omega) (T.there (T.holds_carried hi hX) (T.chain.before s 2 5 (by omega) hw) ((T.chain.climbs w (4 * s + 2) (4 * s + 5) (by omega)).trans hr)), le_rfl⟩

/-- A walk of a voter passes an optimistic lock, if no lock of the node is against it. -/
theorem quick_reach {C w L H} (hC : Quickly q s C) (hw : w ∈ r.up s 5) (hr : (Φ w (4 * s + 5)).root ≤ C) (hL : ∀ X ∈ L, OneChain C X)
    (hH : H ∈ (wide k c committee rank Φ dom q).heads w s L (r.view twoProposals w s)) : C ≤ H := by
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
theorem next {C} (hC : T.Solid C) : (Outcome.AllVoteFor (Run.outcome r (wide k c committee rank Φ dom q))) (s + 1) C := by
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
    have one : ∀ {X}, (Carried (wide k c committee rank Φ dom q) q r s) X → OneChain C X := fun hX => T.solid_one hC (Or.inl hX)
    -- no lock is against it, also not one that rests on votes of this slot
    have hl : ∀ X ∈ r.locks (wide k c committee rank Φ dom q) w (s + 1), OneChain C X := fun X hX => by
      rcases binds_from hX with ⟨Y, hY, h⟩ | ⟨-, E, hE, h⟩
      · exact one (T.down h (T.holds_carried le_rfl hY))
      · obtain ⟨x, hx, h1, h2⟩ := T.early_voter hE
        exact T.chain.tree _ _ _ (ih _ (hp w hw E hE x hx h2) x hx rfl) (h.trans h1)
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
theorem confirmed {v C} (hC : r.Confirms (wide k c committee rank Φ dom q) v s C) : T.Solid C := by
  obtain ⟨qr, -⟩ := T.reading
  obtain ⟨⟨R, hR, hCR⟩, -⟩ := hC
  exact (output_from qr hR hCR).elim Or.inr fun h => Or.inl (T.down h (T.root_carried (by omega)))

/-- Every awake node confirms what all voted for. -/
theorem confirms {v C} (hC : (Outcome.AllVoteFor (Run.outcome r (wide k c committee rank Φ dom q))) s C) (hv : v ∈ r.awake s) : r.Confirms (wide k c committee rank Φ dom q) v s C := by
  obtain ⟨qr, hq⟩ := T.reading
  have one : ∀ {X}, (Carried (wide k c committee rank Φ dom q) q r s) X → OneChain C X := fun hX => T.carried_one (Or.inl hC) hX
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
theorem follow : ∀ s, (∀ i < s, (Quick.outcome q (wide k c committee rank Φ dom q) r).good i) → ∀ j < s, ∀ X, Fixed q r j X → (Outcome.AllVoteFor (Run.outcome r (wide k c committee rank Φ dom q))) s X := by
  intro s
  induction s with
  | zero => omega
  | succ s ih =>
    intro hs j hj X hX
    have T : Slot k c committee rank Φ dom q r s := { G with good := (hs s (Nat.lt_succ_self s)).1, arrive := (hs s (Nat.lt_succ_self s)).2, before := ih fun i hi => hs i (by omega) }
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
    · exact T.next (Or.inl (Or.inl (T.before j h X hX)))
    · exact T.next (T.fixed_solid hX)
theorem slot {s} (hs : ∀ i ≤ s, (Quick.outcome q (wide k c committee rank Φ dom q) r).good i) : Slot k c committee rank Φ dom q r s :=
  { G with good := (hs s le_rfl).1, arrive := (hs s le_rfl).2, before := G.follow s fun i hi => hs i hi.le }
theorem later {s} (hs : ∀ i ≤ s, (Quick.outcome q (wide k c committee rank Φ dom q) r).good i) {C} (hC : (G.slot hs).Solid C) : ∀ s' ≥ s, (∀ i ≤ s', (Quick.outcome q (wide k c committee rank Φ dom q) r).good i) → (Outcome.AllVoteFor (Run.outcome r (wide k c committee rank Φ dom q))) (s' + 1) C := by
  intro s' h
  induction s', h using Nat.le_induction with
  | base => exact fun _ => (G.slot hs).next hC
  | succ n hn ih => exact fun h => (G.slot h).next (Or.inl (Or.inl (ih fun i hi => h i (by omega))))

theorem solid_safe {s} (hs : ∀ i ≤ s, (Quick.outcome q (wide k c committee rank Φ dom q) r).good i) {C} (hC : (G.slot hs).Solid C) :
    (∀ s' ≥ s, (Quick.outcome q (wide k c committee rank Φ dom q) r).Settled k 0 s' → (Outcome.AllVoteFor (Run.outcome r (wide k c committee rank Φ dom q))) (s' + 1) C) ∧ (∀ s' > s, (Quick.outcome q (wide k c committee rank Φ dom q) r).Settled k 0 s' → ∀ w ∈ r.awake s', r.Confirms (wide k c committee rank Φ dom q) w s' C) ∧
      ∀ s' ≥ s, ∀ hs' : ∀ i ≤ s', (Quick.outcome q (wide k c committee rank Φ dom q) r).good i, (G.slot hs').Solid C := by
  have all : ∀ s' > s, (∀ i ≤ s', (Quick.outcome q (wide k c committee rank Φ dom q) r).good i) → (Outcome.AllVoteFor (Run.outcome r (wide k c committee rank Φ dom q))) s' C := fun s' h hs' => by
    obtain ⟨n, rfl⟩ : ∃ n, s' = n + 1 := ⟨s' - 1, by omega⟩
    exact G.later hs hC n (by omega) fun i hi => hs' i (by omega)
  refine ⟨fun s' h hs' => G.later hs hC s' h fun i => hs'.1 i (Nat.zero_le i), fun s' h hs' w hw => ?_, fun s' h hs' => ?_⟩
  · exact (G.slot fun i => hs'.1 i (Nat.zero_le i)).confirms (all s' h fun i => hs'.1 i (Nat.zero_le i)) hw
  · rcases h.lt_or_eq with h | rfl
    · exact Or.inl (Or.inl (all s' h hs'))
    · exact hC

/-- **Safe**, also what is shown early. -/
theorem safe : (Quick.outcome q (wide k c committee rank Φ dom q) r).Safe k 0 ∧ q.Safe (Quick.outcome q (wide k c committee rank Φ dom q) r) k 0 := by
  have good : ∀ {s}, (Quick.outcome q (wide k c committee rank Φ dom q) r).Settled k 0 s → ∀ i ≤ s, (Quick.outcome q (wide k c committee rank Φ dom q) r).good i := fun hs i => hs.1 i (Nat.zero_le i)
  have pair : ∀ {s s' C C'} (hs : (Quick.outcome q (wide k c committee rank Φ dom q) r).Settled k 0 s) (hs' : (Quick.outcome q (wide k c committee rank Φ dom q) r).Settled k 0 s'), (G.slot (good hs)).Solid C → (G.slot (good hs')).Solid C' → OneChain C C' := by
    intro s s' C C' hs hs' h h'
    rcases le_total s s' with hle | hle
    · exact (G.slot (good hs')).solid_one ((G.solid_safe (good hs) h).2.2 s' hle (good hs')) h'
    · exact (G.slot (good hs)).solid_one h ((G.solid_safe (good hs') h').2.2 s hle (good hs))
  have shown : ∀ {s v C} (hs : (Quick.outcome q (wide k c committee rank Φ dom q) r).Settled k 0 s), q.Shows v s C → (G.slot (good hs)).Solid C := fun hs ⟨L, hL, h⟩ => Or.inl (Or.inr ⟨_, L, hL, h⟩)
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

module
public import ConsensusLeanTest.Layers.Check.QuickVotes
public import ConsensusLeanTest.Layers.Check.TodayOutput

public section

/-! # The locks of the level with optimistic confirmation, and what is given

Not part of the design and not measured.

A block is *fixed* in slot `s` if a result of the slot extends it, or an optimistic lock of it does.
Unlike the proof for `Today`, not all votes of slot `s` need extend an optimistic lock of slot `s`,
and a root can rest on such a lock. So what replaces "all votes extend every root" is `Carried`: for
every root either all votes of the slot extend it, or three quarters of the committee backed it in
this slot. Two such blocks are on one chain.

How a node finds its head and what it does with proposals is a parameter, a `Way`. What the proofs
need to know of it is in `Check/QuickRound` (`Way.Works`). `Check/QuickWalk` shows it for the walk
of today. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Optimistic

open Chain Finality Framed Relation

noncomputable abbrev count {V : Type} : Nat → Set V → Nat := fun _ A => A.ncard

/-! ## The locks of a node, write by write -/

section
variable {V B : Type} [PartialOrder B] [OrderBot B] {e : Fresh B} {s : Nat}

theorem store_from {l : Limits B} {H : Set (Lock B)} {L : Lock B} (hL : L ∈ l.store H) : ∃ M ∈ H, L.block ≤ M.block ∧ L.last = M.last := by
  obtain ⟨M, hM, rfl⟩ := hL
  exact ⟨M, hM, pull_le⟩
theorem store_fits {l : Limits B} {H : Set (Lock B)} {L : Lock B} (hL : L ∈ l.store H) : l.Fits L.block := by
  obtain ⟨M, -, rfl⟩ := hL
  exact pull_fits
theorem store_keeps {l : Limits B} {H : Set (Lock B)} {L : Lock B} (hL : L ∈ H) (h : l.Fits L.block) : ∃ M ∈ l.store H, M.block = L.block ∧ M.last = L.last :=
  ⟨_, ⟨L, hL, rfl⟩, pull_eq h le_rfl, rfl⟩

theorem put_from {l : Limits B} {H : Set (Lock B)} {L : Lock B} (hL : L ∈ e.put l H) : ∃ M ∈ H, L.block ≤ M.block ∧ L.last = M.last := by
  unfold Fresh.put at hL
  split at hL
  · exact store_from hL
  · exact ⟨L, hL, le_rfl, rfl⟩
theorem put_keeps {l : Limits B} {H : Set (Lock B)} {L : Lock B} (hL : L ∈ H) (h : l.Fits L.block) : ∃ M ∈ e.put l H, M.block = L.block ∧ M.last = L.last := by
  unfold Fresh.put
  split
  · exact store_keeps hL h
  · exact ⟨L, hL, rfl, rfl⟩

/-- Older locks only move back at writes. -/
theorem writes_older : ∀ {ws : List (Write V B)} {S : Stock B}, ∀ L ∈ (ws.foldl (Stock.write e s) S).older, ∃ M ∈ S.older, L.block ≤ M.block ∧ L.last = M.last
  | [], _, L, hL => ⟨L, hL, le_rfl, rfl⟩
  | w :: _, S, L, hL =>
    let ⟨_, hM, h1, h2⟩ := writes_older (S := S.write e s w) L hL
    let ⟨N, hN, h3, h4⟩ := store_from (l := w.limits) (H := S.older) hM
    ⟨N, hN, h1.trans h3, h2.trans h4⟩
theorem writes_recent : ∀ {ws : List (Write V B)} {S : Stock B}, ∀ L ∈ (ws.foldl (Stock.write e s) S).recent, ∃ M ∈ S.recent, L.block ≤ M.block ∧ L.last = M.last
  | [], _, L, hL => ⟨L, hL, le_rfl, rfl⟩
  | w :: _, S, L, hL =>
    let ⟨_, hM, h1, h2⟩ := writes_recent (S := S.write e s w) L hL
    let ⟨N, hN, h3, h4⟩ := store_from (l := w.limits) (H := S.recent) hM
    ⟨N, hN, h1.trans h3, h2.trans h4⟩
theorem writes_new : ∀ {ws : List (Write V B)} {S : Stock B}, ∀ L ∈ (ws.foldl (Stock.write e s) S).new, (∃ M ∈ S.new, L.block ≤ M.block ∧ L.last = M.last) ∨ ∃ w ∈ ws, L.block ≤ w.block ∧ ∃ H : Set (Lock B), L.last = e.last s H
  | [], _, L, hL => Or.inl ⟨L, hL, le_rfl, rfl⟩
  | w :: _, S, L, hL => by
    rcases writes_new (S := S.write e s w) L hL with ⟨M, hM | hM, h1, h2⟩ | ⟨w', hw', h⟩
    · obtain ⟨N, hN, h3, h4⟩ := store_from hM
      exact Or.inl ⟨N, hN, h1.trans h3, h2.trans h4⟩
    · obtain ⟨_, rfl, h3, h4⟩ := put_from hM
      exact Or.inr ⟨w, List.mem_cons_self, h1.trans h3, _, h2.trans h4⟩
    · exact Or.inr ⟨w', List.mem_cons_of_mem _ hw', h⟩
/-- An older lock stays where it is, if no write rules its block out. -/
theorem writes_keep : ∀ {ws : List (Write V B)} {S : Stock B} {L : Lock B}, L ∈ S.older → (∀ w ∈ ws, w.limits.Fits L.block) → ∃ M ∈ (ws.foldl (Stock.write e s) S).older, M.block = L.block ∧ M.last = L.last
  | [], _, L, hL, _ => ⟨L, hL, rfl, rfl⟩
  | w :: _, S, L, hL, h => by
    obtain ⟨M, hM, h1, h2⟩ := store_keeps hL (h w List.mem_cons_self)
    obtain ⟨N, hN, h3, h4⟩ := writes_keep (S := S.write e s w) hM fun w' hw' => h1 ▸ h w' (List.mem_cons_of_mem _ hw')
    exact ⟨N, hN, h3.trans h1, h4.trans h2⟩
end

/-- **What the proofs leave open**: how a node finds its head, what it does with proposals, and what
is asked of a sole proposer. Results, roots and locks are those of today, with every member counted
once. -/
structure Way (V B : Type) where
  heads : (V → Nat → Limits B) → (V → Nat → Set B) → V → Nat → (locks : Set B) → Look V B → Set B
  ballot : Ballot V B
  leads : Run V B → Nat → V → Proposal V B → Prop
  /-- New locks move when they are written. -/
  moved : Bool := true

/-- The way of this level: its walk, and two proposals. -/
noncomputable abbrev Way.walk {V B : Type} [PartialOrder B] [OrderBot B] (rank : B → Nat) : Way V B :=
  { heads := fun Φ dom => (byWalkIn count rank Φ dom).heads, ballot := twoProposals, leads := Run.OnlyLeader }
/-- So a statement about this level names only the order among equals. -/
noncomputable instance {V B : Type} [PartialOrder B] [OrderBot B] : Coe (B → Nat) (Way V B) := ⟨Way.walk⟩

section
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V} {way : Way V B} {Φ : V → Nat → Limits B} {dom : V → Nat → Set B} {q : Quick V B} {r : Run V B}

/-- Counting this way. The walk that is replaced here does not matter. -/
noncomputable abbrev Way.count (way : Way V B) (Φ : V → Nat → Limits B) (dom : V → Nat → Set B) : Count V B :=
  { byWalkIn Optimistic.count (fun _ => 0) Φ dom with heads := way.heads Φ dom }

/-- The level. -/
noncomputable abbrev level (k c : Nat) (committee : Nat → Set V) (way : Way V B) (Φ : V → Nat → Limits B) (dom : V → Nat → Set B) (q : Quick V B) : Parts V B :=
  (way.count Φ dom).withQuick (Today.locks count committee k c) Φ (Fresh.fast k c way.moved) q way.ballot

/-- The level, but with the blocks that a node confirmed early in a slot among those on which it holds locks. Finality may use them. -/
noncomputable abbrev wider (k c : Nat) (committee : Nat → Set V) (way : Way V B) (Φ : V → Nat → Limits B) (dom : V → Nat → Set B) (q : Quick V B) : Parts V B :=
  let P := level k c committee way Φ dom q
  ⟨P.toCount, P.ballot, P.binds, P.vetoes, fun r v s => P.holds r v s ∪ {X | ∃ w ∈ q.all v s, X = w.block}⟩

omit [Finite V] in
theorem level_follows (h : r.Follows (level k c committee way Φ dom q)) : r.Follows (wider k c committee way Φ dom q) :=
  ⟨h.tree, h.start, h.genuine, h.before, h.keeps, h.stores, h.roots, h.climbs, h.joined, h.results, h.asleep, h.onParent, h.votes, h.proposes⟩

/-- This for the walk of today. -/
noncomputable abbrev wide (k c : Nat) (committee : Nat → Set V) (rank : B → Nat) (Φ : V → Nat → Limits B) (dom : V → Nat → Set B) (q : Quick V B) : Parts V B := wider k c committee rank Φ dom q
omit [Finite V] in
theorem wide_follows {rank : B → Nat} (h : r.Follows (goldilocks k c committee rank Φ dom q)) : r.Follows (wide k c committee rank Φ dom q) := level_follows h

/-- What is given. -/
structure Given (k c : Nat) (committee : Nat → Set V) (way : Way V B) (Φ : V → Nat → Limits B) (dom : V → Nat → Set B) (q : Quick V B) (r : Run V B) (lo : Nat := 0) : Prop where
  chain : r.Follows (wider k c committee way Φ dom q)
  rule : q.Rule (Today.locks count committee k c) Φ (Fresh.fast k c way.moved) count committee way.ballot r
  peopled : ∀ s, 0 < (committee s).ncard
  /-- The others are few from slot `lo` on. Before a chain recovers nothing is known of them. -/
  few : ∀ s ≥ lo, 2 * (r.others s).ncard < (committee s).ncard
  domain : Domain r dom
  knows : Knows r.has
  finite : ∀ v t, (Φ v t).cross.Finite
  law : UntilVote Φ (wider k c committee way Φ dom q) r
  /-- At a count what was confirmed early in the slot that has begun can matter too. -/
  late : ∀ v s, ∀ t ≤ 4 * s + 2, ∀ i ≤ t, ∀ C, C ∈ r.has v i → r.Uncontested (wider k c committee way Φ dom q) s C → (∀ u, ∀ w ∈ q.all u s, OneChain C w.block) → (Φ v t).Fits C
  /-- And so it is at a write after the vote. -/
  lateFits : ∀ v s, ∀ w ∈ q v (s + 1) 2, ∀ C, C ∈ r.has v (4 * (s + 1)) → r.Uncontested (wider k c committee way Φ dom q) (s + 1) C → (∀ u, ∀ w' ∈ q.all u (s + 1), OneChain C w'.block) → w.limits.Fits C
  earlyFits : ∀ v s, ∀ w ∈ q v (s + 1) 1, ∀ C, C ∈ r.has v (4 * (s + 1)) → r.Uncontested (wider k c committee way Φ dom q) (s + 1) C → w.limits.Fits C
  /-- The node has the blocks of the votes. -/
  blocks : ∀ v s, ∀ w ∈ q.all v (s + 1), ∀ x ∈ w.votes.resolved, x.2 ∈ r.has v (4 * (s + 1) + 2)

/-- A block above `X` was confirmed early in the slot. -/
@[expose] def Quickly (q : Quick V B) (s : Nat) (X : B) : Prop := ∃ v, ∃ w ∈ q.all v s, X ≤ w.block
@[expose] def Fixed (q : Quick V B) (r : Run V B) (s : Nat) (X : B) : Prop := r.Found s X ∨ Quickly q s X

theorem quickly_of {v s d X} {w : Write V B} (hd : d = 1 ∨ d = 2) (hw : w ∈ q v s d) (h : X ≤ w.block) : Quickly q s X :=
  ⟨v, w, List.mem_append.2 (hd.imp (by rintro rfl; exact hw) (by rintro rfl; exact hw)), h⟩

/-! ## Where locks come from -/

section
variable {b : Ballot V B} {m : Bool}

theorem after_older {v s} {S : Stock B} : ∀ L ∈ ((Quick.after (Today.locks count committee k c) Φ (Fresh.fast k c m) q b r) v s S).older, ∃ M ∈ S.older, L.block ≤ M.block ∧ L.last = M.last := by
  classical
  intro L hL
  change L ∈ (if v ∈ r.up s 5 then _ else _ : Stock B).older at hL
  split at hL
  · obtain ⟨M, hM, rfl⟩ := hL
    obtain ⟨N, hN, h1, h2⟩ := writes_older M hM
    have h3 := (Today.today_lowers (k := k) (c := c) (committee := committee) (Φ := Φ)).1 v s (r.used b v s) M
    exact ⟨N, hN, h3.1.trans h1, h3.2.trans h2⟩
  · exact writes_older L hL
theorem after_recent {v s} {S : Stock B} : ∀ L ∈ ((Quick.after (Today.locks count committee k c) Φ (Fresh.fast k c m) q b r) v s S).recent, ∃ M ∈ S.recent, L.block ≤ M.block ∧ L.last = M.last := by
  classical
  intro L hL
  change L ∈ (if v ∈ r.up s 5 then _ else _ : Stock B).recent at hL
  split at hL
  · obtain ⟨M, hM, h1, h2⟩ := store_from hL
    obtain ⟨N, hN, h3, h4⟩ := writes_recent M hM
    exact ⟨N, hN, h1.trans h3, h2.trans h4⟩
  · exact writes_recent L hL
theorem after_new {v s} {S : Stock B} (hS : S.new = ∅) : ∀ L ∈ ((Quick.after (Today.locks count committee k c) Φ (Fresh.fast k c m) q b r) v s S).new, ∃ w ∈ q v (s + 1) 1, L.block ≤ w.block ∧ ∃ H : Set (Lock B), L.last = addsUp k c (s + 1) H := by
  classical
  have key : ∀ L ∈ (q.ready (Fresh.fast k c m) v s S).new, ∃ w ∈ q v (s + 1) 1, L.block ≤ w.block ∧ ∃ H : Set (Lock B), L.last = addsUp k c (s + 1) H := fun L hL =>
    (writes_new L hL).resolve_left fun ⟨M, hM, _⟩ => by rw [hS] at hM; exact hM
  intro L hL
  change L ∈ (if v ∈ r.up s 5 then _ else _ : Stock B).new at hL
  split at hL
  · obtain ⟨M, hM, h1, h2⟩ := store_from hL
    obtain ⟨w, hw, h3, H, h4⟩ := key M hM
    exact ⟨w, hw, h1.trans h3, H, h2.trans h4⟩
  · exact key L hL

/-- The locks of a node just before it counts slot `s`. -/
noncomputable abbrev atCountBy (b : Ballot V B) (m : Bool) (k c : Nat) (committee : Nat → Set V) (Φ : V → Nat → Limits B) (q : Quick V B) (r : Run V B) (v : V) (s : Nat) : Stock B :=
  (q v (s + 1) 2).foldl (Stock.write (Fresh.fast k c m) (s + 1)) (Quick.after (Today.locks count committee k c) Φ (Fresh.fast k c m) q b r v s
    (Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c m) q b r v s))
noncomputable abbrev atCount (k c : Nat) (committee : Nat → Set V) (Φ : V → Nat → Limits B) (q : Quick V B) (r : Run V B) (v : V) (s : Nat) : Stock B :=
  (q v (s + 1) 2).foldl (Stock.write (Fresh.fast k c) (s + 1)) (Quick.after (Today.locks count committee k c) Φ (Fresh.fast k c) q twoProposals r v s
    (Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c) q twoProposals r v s))

omit [Finite V] in
theorem stock_new (v : V) : ∀ s, ((Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c m) q b r) v s).new = ∅
  | 0 => rfl
  | _ + 1 => rfl
theorem count_older {v s} : ∀ L ∈ (atCountBy b m k c committee Φ q r v s).older, ∃ M ∈ ((Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c m) q b r) v s).older, L.block ≤ M.block ∧ L.last = M.last := fun L hL =>
  let ⟨M, hM, h1, h2⟩ := writes_older L hL
  let ⟨N, hN, h3, h4⟩ := after_older M hM
  ⟨N, hN, h1.trans h3, h2.trans h4⟩
theorem count_recent {v s} : ∀ L ∈ (atCountBy b m k c committee Φ q r v s).recent, ∃ M ∈ ((Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c m) q b r) v s).recent, L.block ≤ M.block ∧ L.last = M.last := fun L hL =>
  let ⟨M, hM, h1, h2⟩ := writes_recent L hL
  let ⟨N, hN, h3, h4⟩ := after_recent M hM
  ⟨N, hN, h1.trans h3, h2.trans h4⟩
theorem count_new {v s} : ∀ L ∈ (atCountBy b m k c committee Φ q r v s).new, ∃ w ∈ q.all v (s + 1), L.block ≤ w.block ∧ ∃ H : Set (Lock B), L.last = addsUp k c (s + 1) H := by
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
noncomputable abbrev keptBy (b : Ballot V B) (m : Bool) (k c : Nat) (committee : Nat → Set V) (Φ : V → Nat → Limits B) (q : Quick V B) (r : Run V B) (v : V) (s : Nat) : Stock B :=
  open Classical in if r.result v s = Option.none then atCountBy b m k c committee Φ q r v s else (atCountBy b m k c committee Φ q r v s).stored (Φ v (4 * s + 6))
noncomputable abbrev kept (k c : Nat) (committee : Nat → Set V) (Φ : V → Nat → Limits B) (q : Quick V B) (r : Run V B) (v : V) (s : Nat) : Stock B :=
  open Classical in if r.result v s = Option.none then atCount k c committee Φ q r v s else (atCount k c committee Φ q r v s).stored (Φ v (4 * s + 6))

omit [Finite V] in
theorem kept_from {v s} : (∀ L ∈ (keptBy b m k c committee Φ q r v s).older, ∃ M ∈ (atCountBy b m k c committee Φ q r v s).older, L.block ≤ M.block ∧ L.last = M.last) ∧ (∀ L ∈ (keptBy b m k c committee Φ q r v s).recent, ∃ M ∈ (atCountBy b m k c committee Φ q r v s).recent, L.block ≤ M.block ∧ L.last = M.last) ∧
    ∀ L ∈ (keptBy b m k c committee Φ q r v s).new, ∃ M ∈ (atCountBy b m k c committee Φ q r v s).new, L.block ≤ M.block ∧ L.last = M.last := by
  unfold keptBy
  split
  · exact ⟨fun L hL => ⟨L, hL, le_rfl, rfl⟩, fun L hL => ⟨L, hL, le_rfl, rfl⟩, fun L hL => ⟨L, hL, le_rfl, rfl⟩⟩
  · exact ⟨fun L hL => store_from hL, fun L hL => store_from hL, fun L hL => store_from hL⟩

/-- The locks after the count: those kept, and new ones, which no lock is against. -/
theorem stock_succ {v s} : (∀ L ∈ ((Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c m) q b r) v (s + 1)).older, s + 2 ≤ L.last ∧ (L ∈ (keptBy b m k c committee Φ q r v s).older ∪ (keptBy b m k c committee Φ q r v s).recent ∨
      ∃ N ∈ (Today.locks count committee k c).writes s (fun i _ => r.notes v i) (keptBy b m k c committee Φ q r v s).older, L.block ≤ highestUpTo (fun X => ∀ M ∈ (keptBy b m k c committee Φ q r v s).all, OneChain X M.block) N.block ∧ L.last = N.last)) ∧
    ∀ L ∈ ((Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c m) q b r) v (s + 1)).recent, s + 2 ≤ L.last ∧ L ∈ (keptBy b m k c committee Φ q r v s).new := by
  constructor
  · rintro L ⟨hL, hl⟩
    refine ⟨hl, hL.imp id fun hL => ?_⟩
    obtain ⟨_, ⟨⟨N, hN, rfl⟩, -⟩, h1, h2⟩ := put_from hL
    exact ⟨N, hN, h1, h2⟩
  · exact fun L ⟨hL, hl⟩ => ⟨hl, hL⟩

/-- Where a lock of a node comes from: this node confirmed its block early in some slot, or a rule wrote it at a count. -/
theorem stock_own {v : V} : ∀ s, (∀ L ∈ ((Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c m) q b r) v s).older, s < L.last ∧ ∃ j < s, (∃ w ∈ q.all v j, L.block ≤ w.block ∧ ∃ H : Set (Lock B), L.last = addsUp k c j H) ∨
      ∃ H, ∃ N ∈ (Today.locks count committee k c).writes j (fun i _ => r.notes v i) H, L.block ≤ N.block ∧ L.last = N.last ∧ j + 2 ≤ N.last) ∧
    ∀ L ∈ ((Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c m) q b r) v s).recent, ∃ w ∈ q.all v s, L.block ≤ w.block ∧ ∃ H : Set (Lock B), L.last = addsUp k c s H := by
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

theorem held_origin {v s} : ∀ L ∈ ((Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c m) q b r) v s).older, s < L.last ∧ ∃ j < s, Quickly q j L.block ∨
    ∃ H, ∃ N ∈ (Today.locks count committee k c).writes j (fun i _ => r.notes v i) H, L.block ≤ N.block ∧ j + 2 ≤ N.last := fun L hL =>
  let ⟨h0, j, hj, h⟩ := (stock_own s).1 L hL
  ⟨h0, j, hj, h.imp (fun ⟨w, hw, h, _⟩ => ⟨v, w, hw, h⟩) fun ⟨H, N, hN, h1, _, h2⟩ => ⟨H, N, hN, h1, h2⟩⟩

/-- Each lock rests on a result, or on three quarters of an earlier slot. -/
theorem held_fixed {v s} : ∀ L ∈ ((Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c m) q b r) v s).older, s < L.last ∧ ∃ j < s, Fixed q r j L.block := by
  intro L hL
  obtain ⟨h0, j, hj, h | ⟨H, N, hN, h1, h2⟩⟩ := held_origin (committee := committee) (k := k) (c := c) (Φ := Φ) L hL
  · exact ⟨h0, j, hj, Or.inr h⟩
  · obtain ⟨R, hR, h3⟩ := (Today.today_sound (Φ := Φ)).rests _ _ _ N hN h2
    exact ⟨h0, j, hj, Or.inl ⟨v, R, hR, h1.trans h3⟩⟩
end

theorem way_holds_fixed {v s X} (hX : X ∈ (wider k c committee way Φ dom q).holds r v s) : (∃ j < s, Fixed q r j X) ∨ Quickly q s X := by
  obtain ⟨L, (hL | hL) | hL, rfl⟩ | ⟨w, hw, rfl⟩ := hX
  · exact Or.inl (held_fixed L hL).2
  · obtain ⟨w, hw, h, -⟩ := (stock_own s).2 L hL
    exact Or.inr ⟨v, w, hw, h⟩
  · rw [stock_new] at hL; exact hL.elim
  · exact Or.inr ⟨v, w, hw, le_rfl⟩
theorem way_stock_holds {v s} {L : Lock B} (hL : L ∈ ((Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c way.moved) q way.ballot r) v s).older ∨ L ∈ ((Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c way.moved) q way.ballot r) v s).recent) : L.block ∈ (wider k c committee way Φ dom q).holds r v s := Or.inl ⟨L, Or.inl hL, rfl⟩
theorem way_binds_from {v s S X} (hX : X ∈ (wider k c committee way Φ dom q).binds r v s S) : (∃ Y ∈ (wider k c committee way Φ dom q).holds r v s, X ≤ Y) ∨ S.time = 4 * s + 5 ∧ ∃ w ∈ q v (s + 1) 1, X ≤ w.block := by
  classical
  obtain ⟨_, (⟨L, hL, rfl⟩ | hL) | hL, rfl⟩ := hX
  · have h1 := ((Today.today_lowers (k := k) (c := c) (committee := committee) (Φ := Φ)).1 v s S L).1
    split at hL
    · obtain ⟨M, hM, h2, -⟩ := writes_older L hL
      exact Or.inl ⟨_, way_stock_holds (Or.inl hM), h1.trans h2⟩
    · exact Or.inl ⟨_, way_stock_holds (Or.inl hL), h1⟩
  · obtain ⟨L, hL, h1, -⟩ := store_from hL
    split at hL
    · obtain ⟨M, hM, h2, -⟩ := writes_recent L hL
      exact Or.inl ⟨_, way_stock_holds (Or.inr hM), h1.trans h2⟩
    · exact Or.inl ⟨_, way_stock_holds (Or.inr hL), h1⟩
  · obtain ⟨L, hL, h1, -⟩ := store_from hL
    split at hL
    · rename_i ht
      rcases writes_new L hL with ⟨M, hM, -⟩ | ⟨w, hw, h2, -⟩
      · rw [stock_new] at hM; exact hM.elim
      · exact Or.inr ⟨ht, w, hw, h1.trans h2⟩
    · rw [stock_new] at hL; exact hL.elim
theorem way_vetoes_from {v s X} (hX : X ∈ (wider k c committee way Φ dom q).vetoes r v s) : (∃ Y ∈ (wider k c committee way Φ dom q).holds r v s, X ≤ Y) ∨ ∃ w ∈ q.all v (s + 1), X ≤ w.block := by
  obtain ⟨_, (hL | hL) | hL, rfl⟩ := hX <;> obtain ⟨M, hM, h1, -⟩ := store_from hL
  · obtain ⟨N, hN, h2, -⟩ := count_older M hM
    exact Or.inl ⟨_, way_stock_holds (Or.inl hN), h1.trans h2⟩
  · obtain ⟨N, hN, h2, -⟩ := count_recent M hM
    exact Or.inl ⟨_, way_stock_holds (Or.inr hN), h1.trans h2⟩
  · obtain ⟨w, hw, h2, -⟩ := count_new M hM
    exact Or.inr ⟨w, hw, h1.trans h2⟩

namespace Given
variable {lo : Nat} (G : Given k c committee way Φ dom q r lo)
include G

theorem counts : Counts (count (V := V)) := Paper.numbersCount V
theorem counted : r.Counted (wider k c committee way Φ dom q) := countingWorks V B (wider k c committee way Φ dom q) r (Paper.numbersCount V) G.chain
theorem few' (s) (hs : lo ≤ s := by omega) : 2 * count s (r.others s \ r.voters s) < count s (committee s) := by
  have := Set.ncard_le_ncard (s := r.others s \ r.voters s) (t := r.others s) (fun _ h => h.1) (Set.toFinite _)
  have := G.few s hs
  change 2 * (r.others s \ r.voters s).ncard < (committee s).ncard
  omega
theorem sound (s) (hs : lo ≤ s := by omega) : Quick.Sound q r s := quickSound V B _ committee _ Φ _ _ q way.ballot r G.counts
  (⟨G.chain.tree, G.chain.start, G.chain.genuine, G.chain.before, G.chain.keeps, G.chain.stores, G.chain.roots, G.chain.climbs, G.chain.joined, G.chain.results, G.chain.asleep, G.chain.onParent, G.chain.votes, G.chain.proposes⟩ :
    r.Follows (level k c committee way Φ dom q)) G.rule s (G.few' s hs)
theorem start {s X} (h : Quickly q s X) : ∃ n, s = n + 1 := by
  obtain ⟨v, w, hw, -⟩ := h
  cases s with
  | zero => unfold Quick.all at hw; rw [G.rule.start, G.rule.start] at hw; exact (List.not_mem_nil hw).elim
  | succ n => exact ⟨n, rfl⟩

/-- A write from before the vote rests on the vote of a voter that came before. -/
theorem early_voter {v s} {w : Write V B} (hw : w ∈ q v (s + 1) 1) (hs : lo ≤ s + 1 := by omega) : ∃ x ∈ r.voters (s + 1), w.block ≤ r.vote (s + 1) x ∧ (x, r.vote (s + 1) x) ∈ w.votes.all :=
  quarters_voter G.counts (G.rule.genuine v _ w (List.mem_append_left _ hw)) (G.few' _ hs) (quick_allowed G.rule w (List.mem_append_left _ hw)).2

theorem looked {v s d} {S : Look V B} (h1 : Backed S.all (r.seen v s d)) (hs : lo ≤ s := by omega) : heard S.all ⊆ committee s ∧ FewTwice count committee s S.all := by
  refine ⟨fun x ⟨X, hX⟩ => G.rule.members s (genuine_of G.chain h1 hX).1, ?_⟩
  have h2 := Set.ncard_le_ncard (s := votedTwice S.all ∩ committee s) (t := r.others s \ r.voters s) (Set.inter_subset_left.trans (h1.twice.trans (twice_others G.chain fun x X hX => ⟨v, d, hX⟩))) (Set.toFinite _)
  have := G.few' s hs
  unfold FewTwice
  change 2 * (votedTwice S.all ∩ committee s).ncard < (committee s).ncard
  change 2 * (r.others s \ r.voters s).ncard < (committee s).ncard at this
  omega

end Given

/-! ## What the votes of a slot carry -/

/-- For `X` either all votes of the slot are, or three quarters of its committee backed it. -/
@[expose] def Carried (P' : Parts V B) (q : Quick V B) (r : Run V B) (s : Nat) (X : B) : Prop := (r.outcome P').AllVoteFor s X ∨ Quickly q s X
end

end Consensus.Layers.Optimistic
end

module
public import ConsensusLeanLayers.Check.QuickChain

public section

/-! # One good slot with optimistic confirmation

Not part of the design and not measured.

`Turn` is a good slot, about which nothing is known but that it is good. `Round` is one in which
all is followed that nodes go by: the roots of all nodes and the locks of those that are awake. A
slot of a run from a good start is one, and a slot after a renewal too. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Optimistic

open Chain Finality Framed Relation

/-- **What a node may use of the votes of slot `s`**: all that it had after 3 delays, nothing against what it has after `d`, and of the votes for `X` or above also the blocks that it had. -/
structure Sees {V B : Type} [PartialOrder B] [OrderBot B] (r : Run V B) (w : V) (s d : Nat) (X : B) (S : Look V B) : Prop where
  all : r.seen w s 3 ⊆ S.all
  backed : Backed S.all (r.seen w s d)
  resolved : ∀ x Y, (x, Y) ∈ r.seen w s 3 → X ≤ Y → (r.root w (4 * s + 3) ≤ Y → Y ∈ r.has w (4 * s + 3)) → (x, Y) ∈ S.resolved

section
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V} {way : Way V B} {Φ : V → Nat → Limits B} {dom : V → Nat → Set B} {q : Quick V B} {r : Run V B}

/-- A good slot. -/
structure Turn (k c : Nat) (committee : Nat → Set V) (way : Way V B) (Φ : V → Nat → Limits B) (dom : V → Nat → Set B) (q : Quick V B) (r : Run V B) (s : Nat) (lo : Nat := 0) : Prop extends
    Given k c committee way Φ dom q r lo where
  from' : lo ≤ s := by omega
  good : r.Good (wider k c committee way Φ dom q).toCount s
  arrive : q.Arrive r s

theorem sees_of (h : r.Follows (wider k c committee way Φ dom q)) {w s d t X} {S : Look V B} (h1 : (r.look w s 3 t).resolved ⊆ S.resolved) (h2 : r.seen w s 3 ⊆ S.all) (hb : Backed S.all (r.seen w s d)) (ht : 4 * s + 3 ≤ t) (hr : (Φ w t).root ≤ X) : Sees r w s d X S :=
  ⟨h2, hb, fun _ _ hY hXY h0 => h1 ⟨hY, h0 (((root_mono h ht).trans (h.roots w t).le).trans (hr.trans hXY)), (h.roots w t).le.trans (hr.trans hXY)⟩⟩

namespace Turn
variable {s lo : Nat} (T : Turn k c committee way Φ dom q r s lo)
include T

theorem down {X Y : B} (h : X ≤ Y) (hY : Carried (wider k c committee way Φ dom q) q r s Y) : Carried (wider k c committee way Φ dom q) q r s X := hY.imp (fun hY x hx => h.trans (hY x hx)) fun ⟨v, L, hL, h1⟩ => ⟨v, L, hL, h.trans h1⟩
theorem behind {X} (hX : Carried (wider k c committee way Φ dom q) q r s X) : ∃ x ∈ r.voters s, X ≤ r.vote s x := by
  rcases hX with hX | ⟨v, L, hL, h1⟩
  · obtain ⟨x, hx⟩ := T.counted.someone s T.good.toOnTime
    exact ⟨x, hx, hX x hx⟩
  · obtain ⟨x, hx, h2⟩ := (T.sound s T.from').voted v L hL
    exact ⟨x, hx, h1.trans h2⟩
/-- Two such blocks are on one chain. -/
theorem carried_one {X Y} (hX : Carried (wider k c committee way Φ dom q) q r s X) (hY : Carried (wider k c committee way Φ dom q) q r s Y) : OneChain X Y := by
  rcases hX with hX | hX
  · obtain ⟨x, hx, h⟩ := T.behind hY
    exact T.chain.tree _ _ _ (hX x hx) h
  rcases hY with hY | hY
  · obtain ⟨x, hx, h⟩ := T.behind (Or.inr hX)
    exact T.chain.tree _ _ _ h (hY x hx)
  · obtain ⟨v, L, hL, h1⟩ := hX
    obtain ⟨w, M, hM, h2⟩ := hY
    exact one_down T.chain.tree ((T.sound s T.from').one v w L hL M hM) h1 h2
/-- A node has such a block in time, unless its root is against it. -/
theorem there {X w} (hX : Carried (wider k c committee way Φ dom q) q r s X) (hw : w ∈ r.up s 2) (hr : (Φ w (4 * s + 2)).root ≤ X) : X ∈ r.has w (4 * s + 2) := by
  obtain ⟨x, hx, h⟩ := T.behind hX
  exact T.knows.below w _ _ (T.good.blocks x hx w hw (hr.trans h)) X h

/-- Three quarters of the committee back a block that was confirmed early, at every node: each of them supports it there, or voted twice. -/
theorem quick_backs {X w d S} (hX : Quickly q s X) (hw : w ∈ r.up s 3) (h : Sees r w s d X S) : ∃ A, 3 * count s (committee s) ≤ 4 * count s (A ∩ committee s) ∧ ∀ y ∈ A ∩ committee s, y ∉ votedTwice S.all → ∃ Y, (y, Y) ∈ S.resolved ∧ X ≤ Y := by
  obtain ⟨n, rfl⟩ := T.start hX
  obtain ⟨v, x, hx, hXx⟩ := hX
  obtain ⟨b1, b2⟩ := T.arrive v x hx w hw
  exact ⟨_, (quick_allowed T.rule x hx).2, fun y ⟨⟨Y, hY, hxY⟩, _⟩ hn =>
    ⟨Y, h.resolved y Y ((b1 y Y ((T.rule.genuine v _ x hx).1 hY)).resolve_right fun h1 => hn (twice_mono h.all h1)) (hXx.trans hxY) (b2 (y, Y) hY), hXx.trans hxY⟩⟩

/-- **What is carried wins at every node.** -/
theorem carried_wins {X w d S} (hX : Carried (wider k c committee way Φ dom q) q r s X) (hw : w ∈ r.up s 3) (h : Sees r w s d X S) : Wins count s S X := by
  have gen := fun x Y (hY : (x, Y) ∈ S.all) => genuine_of T.chain h.backed hY
  rcases hX with hX | hX
  · exact voters_win T.counts T.good.majority gen fun x hx => ⟨h.resolved x _ (T.chain.keeps s 3 (by omega) w hw 2 (by omega) (T.good.arrive x hx w (T.chain.before s 2 3 (by omega) hw))) (hX x hx) fun h0 =>
      T.chain.stores w _ _ (by omega) (T.good.blocks x hx w (T.chain.before s 2 3 (by omega) hw) ((T.chain.climbs w _ _ (by omega)).trans ((T.chain.roots w _).ge.trans h0))), hX x hx⟩
  · have ⟨_, hA, h1⟩ := T.quick_backs hX hw h
    have hl := T.looked gen T.from'
    exact quarters_win T.counts hl.1 hl.2 hA h1

/-- **A voter is behind each block that wins** in a look that has the votes of all voters. -/
theorem wins_behind {X d v} {S : Look V B} (hX : Wins count s S X) (hsub : S.resolved ⊆ S.all) (hb : Backed S.all (r.seen v s d)) (mine : ∀ x ∈ r.voters s, (x, r.vote s x) ∈ S.all) : ∃ x ∈ r.voters s, X ≤ r.vote s x := by
  by_contra hn
  push Not at hn
  have hc := T.counts
  have gen := fun x Y (hY : (x, Y) ∈ S.all) => genuine_of T.chain hb hY
  have s1 : votedTwice S.all ∪ support S.resolved S.all X ⊆ r.others s \ r.voters s := Set.union_subset (twice_others gen) fun x ⟨⟨Y, hY, hXY⟩, ho⟩ =>
    have hv : x ∉ r.voters s := fun hv => hn x hv (hXY.trans (ho Y _ (hsub hY) (mine x hv)).le)
    ⟨(gen x Y (hsub hY)).1.resolve_left hv, hv⟩
  have a1 := hc.mono s (r.voters s ∪ (votedTwice S.all ∪ support S.resolved S.all X)) (heard S.all) (Set.union_subset (fun x hx => ⟨_, mine x hx⟩) (Set.union_subset (fun x ⟨Y, _, hY, _⟩ => ⟨Y, hY⟩) fun x ⟨⟨Y, hY, _⟩, _⟩ => ⟨Y, hsub hY⟩))
  rw [size_disjoint hc (Set.eq_empty_of_forall_notMem fun x hx => (s1 hx.2).2 hx.1), size_disjoint hc (twice_once X)] at a1
  have a2 := hc.mono s _ _ (s1.trans Set.sdiff_subset)
  rw [size_disjoint hc (twice_once X)] at a2
  have a3 := T.good.majority
  change count s (r.others s) < count s (r.voters s) at a3
  unfold Wins at hX
  omega

/-- For the votes of a node, from 3 delays on. -/
theorem wins_look {X w d t} (hX : Carried (wider k c committee way Φ dom q) q r s X) (hw : w ∈ r.up s d) (hr : (Φ w t).root ≤ X) (h3 : 3 ≤ d := by omega) (h6 : d ≤ 6 := by omega) (ht : 4 * s + 3 ≤ t := by omega) : Wins count s (r.look w s d t) X :=
  T.carried_wins hX (T.chain.before s 3 d (by omega) hw) (sees_of T.chain (resolved_mono T.chain hw h3 h6 le_rfl) (T.chain.keeps s d h6 w hw 3 h3) (backed_of le_rfl) ht hr)
end Turn

/-- **Some voter has confirmed nothing early when it votes**: the first one, in the order of the votes. -/
theorem Turn.first_voter {s lo : Nat} (T : Turn k c committee way Φ dom q r (s + 1) lo) : ∃ w ∈ r.voters (s + 1), q w (s + 1) 1 = [] := by
  obtain ⟨place, hp⟩ := T.rule.order (s + 1)
  obtain ⟨w₀, h₀⟩ := T.counted.someone _ T.good.toOnTime
  classical
  have hex : ∃ n, ∃ w ∈ r.voters (s + 1), place w = n := ⟨_, w₀, h₀, rfl⟩
  obtain ⟨w, hw, hn⟩ := Nat.find_spec hex
  refine ⟨w, hw, List.eq_nil_iff_forall_not_mem.2 fun E hE => ?_⟩
  obtain ⟨x, hx, -, h2⟩ := T.early_voter hE T.from'
  exact Nat.find_min hex (hn ▸ hp w hw E hE x hx h2) ⟨x, hx, rfl⟩

/-- A good slot in which all is followed that nodes go by. -/
structure Round (k c : Nat) (committee : Nat → Set V) (way : Way V B) (Φ : V → Nat → Limits B) (dom : V → Nat → Set B) (q : Quick V B) (r : Run V B) (s : Nat) (lo : Nat := 0) : Prop extends
    Turn k c committee way Φ dom q r s lo where
  root : ∀ v, ∀ t ≤ 4 * (s + 1) + 2, Carried (wider k c committee way Φ dom q) q r s (Φ v t).root
  /-- Finality rules out nothing that is on one chain with all that is carried. -/
  clear : ∀ C, (∀ X, Carried (wider k c committee way Φ dom q) q r s X → OneChain C X) → Clear Φ dom (wider k c committee way Φ dom q) r (s + 1) C
  goes : ∀ C, (∀ X, Carried (wider k c committee way Φ dom q) q r s X → OneChain C X) → ∀ w ∈ r.voters (s + 1), InTime r w s C → Goes Φ dom w s C
  free : ∀ v, ∀ t, ToVote r v (s + 1) t → ∀ C ∈ r.has v t, (∀ X, Carried (wider k c committee way Φ dom q) q r s X → X ≤ C) → C ∈ (Φ v t).stop
  /-- What a node learns until 1 delay into the next slot can rest on an early confirmation there too. -/
  known : ∀ v ∈ r.up s 2, ∀ t, 4 * s + 2 ≤ t → t ≤ 4 * (s + 1) + 1 → ∀ C ∈ r.has v t, (∀ X, Carried (wider k c committee way Φ dom q) q r s X → OneChain C X) → (∀ u, ∀ w ∈ q.all u (s + 1), OneChain C w.block) → (Φ v t).Fits C
  /-- The locks of a proposer, of a voter, and those after the count. -/
  binds : ∀ w ∈ r.up s 4, ∀ X ∈ (wider k c committee way Φ dom q).binds r w s (r.look w s 4 (4 * s + 4)), Carried (wider k c committee way Φ dom q) q r s X
  locks : ∀ w ∈ r.up s 5, ∀ X ∈ r.locks (wider k c committee way Φ dom q) w (s + 1), Carried (wider k c committee way Φ dom q) q r s X ∨ ∃ E ∈ q w (s + 1) 1, X ≤ E.block
  vetoes : ∀ w ∈ r.awake s, ∀ X ∈ (wider k c committee way Φ dom q).vetoes r w s, Carried (wider k c committee way Φ dom q) q r s X ∨ ∃ E ∈ q.all w (s + 1), X ≤ E.block

/-- **A good slot in which a proposer and the voters follow all that they go by**, and see alike where heads may stop. It asks less than `Round`: a block above all that is carried need not be a stop.
So it holds also before nodes are on one chain again. Of the proposer little is asked if all voters vote early: they have its proposal then. -/
structure Common (k c : Nat) (committee : Nat → Set V) (way : Way V B) (Φ : V → Nat → Limits B) (dom : V → Nat → Set B) (q : Quick V B) (r : Run V B) (s : Nat) (lo : Nat := 0) : Prop extends
    Turn k c committee way Φ dom q r s lo where
  root : ∀ p ∈ r.up s 4, (∃ w ∈ r.voters (s + 1), w ∉ r.early (s + 1)) → Carried (wider k c committee way Φ dom q) q r s (Φ p (4 * s + 4)).root
  root' : ∀ w ∈ r.voters (s + 1), Carried (wider k c committee way Φ dom q) q r s (Φ w (4 * s + 5)).root
  binds : ∀ p ∈ r.up s 4, ∀ X ∈ (wider k c committee way Φ dom q).binds r p s (r.look p s 4 (4 * s + 4)), Carried (wider k c committee way Φ dom q) q r s X
  locks : ∀ w ∈ r.voters (s + 1), ∀ X ∈ r.locks (wider k c committee way Φ dom q) w (s + 1), Carried (wider k c committee way Φ dom q) q r s X ∨ ∃ E ∈ q w (s + 1) 1, X ≤ E.block
  ahead : ∀ Z, (∀ X, Carried (wider k c committee way Φ dom q) q r s X → X ≤ Z) → (∃ x ∈ r.voters s, Z ≤ r.vote s x) → ∀ p ∈ r.up s 4, ∀ w ∈ r.voters (s + 1), w ∉ r.early (s + 1) → Ahead Φ dom r s p w Z

/-- **Every round is such a slot.** -/
theorem Round.common {s lo : Nat} (T : Round k c committee way Φ dom q r s lo) : Common k c committee way Φ dom q r s lo where
  toTurn := T.toTurn
  root p _ _ := T.root p _ (by omega)
  root' w _ := T.root w _ (by omega)
  binds := T.binds
  locks w hw := T.locks w (T.chain.joined s hw)
  ahead Z hZ := fun ⟨x, hx, h1⟩ p hp w hw _ => by
    have h2 := T.good.blocks x hx p (T.chain.before s 2 4 (by omega) hp) ((hZ _ (T.root p _ (by omega))).trans h1)
    exact Ahead.of_free (T.chain.stores p _ _ (by omega) (T.knows.below p _ _ h2 Z h1)) fun D hD => ⟨fun h => T.free p _ (Or.inl (by omega)) D h fun X hX => (hZ X hX).trans hD, fun h => T.free w _ (Or.inr ⟨by omega, hw⟩) D h fun X hX => (hZ X hX).trans hD⟩

/-- **The highest block that wins at a proposer.** All that is carried is part of it, and a voter is behind it. -/
theorem Common.top {s lo : Nat} (T : Common k c committee way Φ dom q r s lo) {p : V} (hp : p ∈ r.up s 4) (root : Carried (wider k c committee way Φ dom q) q r s (Φ p (4 * s + 4)).root) : let S := r.look p s 4 (4 * s + 4)
    ∃ Z, Wins Optimistic.count s S Z ∧ (Φ p (4 * s + 4)).root ≤ Z ∧ (∀ C, Carried (wider k c committee way Φ dom q) q r s C → C ≤ Z) ∧ ∃ x ∈ r.voters s, Z ≤ r.vote s x := by
  intro S
  obtain ⟨Z, ⟨hZ, hrZ⟩, top⟩ := greatest (S := {C | Wins Optimistic.count s S C ∧ (Φ p (4 * s + 4)).root ≤ C}) ((T.knows.finite p (4 * s + 4)).subset fun C hC =>
      have ⟨_, _, hY, hCY, _⟩ := hC.1.supporter T.counts
      T.knows.below p _ _ hY.2.1 C hCY) ⟨_, T.wins_look root hp le_rfl, le_rfl⟩ fun C hC E hE => hC.1.one look_sub T.counts T.chain.tree hE.1
  exact ⟨Z, hZ, hrZ, fun C hC => (T.carried_one hC root).elim (·.trans hrZ) fun hr => top ⟨T.wins_look hC hp hr, hr⟩,
    T.wins_behind hZ look_sub (backed_of le_rfl) fun x hx => T.chain.keeps s 4 (by omega) p hp 2 (by omega) (T.good.arrive x hx p (T.chain.before s 2 4 (by omega) hp))⟩

/-- **What the proofs need to know of a way**, in a run in which the others are few. -/
class Way.Works (way : Way V B) (k c : Nat) (committee : Nat → Set V) (Φ : V → Nat → Limits B) (dom : V → Nat → Set B) (q : Quick V B) (r : Run V B) : Prop where
  /-- Nodes read results and heads as the proofs of the chain ask. -/
  reads : ∀ {lo}, Given k c committee way Φ dom q r lo → ∃ qr : r.Reading (wider k c committee way Φ dom q), qr.clear = Clear Φ dom (wider k c committee way Φ dom q) r ∧ ∀ v s C, Goes Φ dom v s C → qr.able v s C
  /-- A vote extends a head of the voter. -/
  votes : ∀ {lo}, Given k c committee way Φ dom q r lo → ∀ s, ∀ w ∈ r.voters (s + 1), ∃ H ∈ way.heads Φ dom w s (r.locks (wider k c committee way Φ dom q) w (s + 1)) (r.view way.ballot w s), H ≤ r.vote (s + 1) w
  /-- The head of a voter extends a block that wins, if limits and locks allow this. -/
  passes : ∀ {lo}, Given k c committee way Φ dom q r lo → ∀ s C, lo ≤ s → ∀ w ∈ r.up s 5, Wins Optimistic.count s (r.view way.ballot w s) C → (Φ w (4 * s + 5)).root ≤ C → Goes Φ dom w s C → ∀ L : Set B, (∀ X ∈ L, OneChain C X) →
    ∀ H ∈ way.heads Φ dom w s L (r.view way.ballot w s), C ≤ H
  /-- **Voters vote for the proposal of a sole leader**, and for nothing beyond it. -/
  leader : ∀ s {lo}, Common k c committee way Φ dom q r s lo → ∀ p Q, way.leads r s p Q → ∀ w ∈ r.voters (s + 1), r.vote (s + 1) w = Q.block

/-- The outcome `o`, where a sole leader is one that meets what this way asks. -/
abbrev Way.led (way : Way V B) (r : Run V B) (o : Outcome V B) : Outcome V B := { o with onlyLeader := way.leads r }

variable [works : way.Works k c committee Φ dom q r]

namespace Given
variable {lo : Nat} (G : Given k c committee way Φ dom q r lo)
include G works

/-- The reading in which a block is clear if no earlier lock is against it. -/
theorem plain_reads : ∃ qr : r.Reading (wider k c committee way Φ dom q), qr.clear = r.Uncontested (wider k c committee way Φ dom q) :=
  have ⟨qr, _⟩ := works.reads G
  ⟨{ qr with
    clear := r.Uncontested _
    isClear := fun _ _ h => h
    complete := fun s v hv C hC h => qr.complete s v hv C hC (qr.isClear _ _ h)
    reaches := fun s v C S hS L H hH hC hX h => qr.reaches s v C S hS L H hH hC hX (qr.isClear _ _ h) }, rfl⟩
/-- A node has a block that its result extends. -/
theorem result_known {v i R C} (hR : r.result v i = some R) (hCR : C ≤ R) : C ∈ r.has v (4 * i + 2) :=
  have ⟨qr, _⟩ := works.reads G
  have ⟨_, Y, hY, hCY⟩ := voter G.counts (qr.sound v i R C hR hCR)
  G.knows.below _ _ Y hY.2.1 C hCY
theorem vote_locks {s w X} (hw : w ∈ r.voters (s + 1)) (hX : X ∈ r.locks (wider k c committee way Φ dom q) w (s + 1)) : X ≤ r.vote (s + 1) w :=
  have ⟨qr, _⟩ := works.reads G
  have ⟨H, hH, h⟩ := works.votes G s w hw
  ((qr.aboveLocks w s _ _ H hH).2 X hX).trans h
theorem vote_root {s w} (hw : w ∈ r.voters (s + 1)) : (Φ w (4 * s + 5)).root ≤ r.vote (s + 1) w :=
  have ⟨qr, _⟩ := works.reads G
  have ⟨H, hH, h⟩ := works.votes G s w hw
  (qr.aboveLocks w s _ _ H hH).1.trans h
/-- **What all voters voted for is in every vote of the next slot**, if no lock is against it. -/
theorem in_vote {s w C} (hs : r.OnTime (wider k c committee way Φ dom q).toCount s) (hC : (r.outcome (wider k c committee way Φ dom q)).AllVoteFor s C) (hu : r.Uncontested (wider k c committee way Φ dom q) (s + 1) C)
    (hw : w ∈ r.voters (s + 1)) (ready : r.Ready (wider k c committee way Φ dom q) w s) (hX : ∀ X ∈ r.locks (wider k c committee way Φ dom q) w (s + 1), OneChain C X) : C ≤ r.vote (s + 1) w := by
  have h := G.chain
  obtain ⟨qr, -⟩ := works.reads G
  rcases one_down h.tree (root_one h qr hu w) le_rfl (h.climbs w (4 * s + 5) _ (by omega)) with h1 | h1
  · exact h1.trans (G.vote_root hw)
  · have hws := h.joined s hw
    obtain ⟨H, hH, hv⟩ := works.votes G s w hw
    exact (qr.reaches s w C _ (Or.inr ⟨hws, rfl, qr.isAble s w hw ready C (vote_there h G.counted hs hC hws fun x hx => (h.climbs w _ _ (by omega)).trans (h1.trans (hC x hx)))⟩) _ H hH
      (G.counted.all s C hs hC w (h.before s 2 5 (by omega) hws) (4 * s + 5) (by omega) (fun x hx => h1.trans (hC x hx)) w 5 _ _
        ((resolved_mono h (h.before s 3 5 (by omega) hws) (by omega) (by omega) le_rfl).trans Set.subset_union_left) (view_le h hws)) hX (qr.isClear _ _ hu)).trans hv
end Given

namespace Turn
variable {s lo : Nat} (T : Turn k c committee way Φ dom q r s lo)
include T works

/-- How nodes read results and heads. It says nothing of locks. -/
theorem reading : ∃ qr : r.Reading (wider k c committee way Φ dom q), qr.clear = Clear Φ dom (wider k c committee way Φ dom q) r ∧ ∀ v s C, Goes Φ dom v s C → qr.able v s C := works.reads T.toGiven

/-- **What a result extends wins at every node** too. -/
theorem found_wins {X w S} (hX : r.Found s X) (hw : w ∈ r.up s 5) (h : Sees r w s 5 X S) : Wins count s S X := by
  have hc := T.counts
  obtain ⟨qr, -, -⟩ := T.reading
  obtain ⟨y, R, hR, hXR⟩ := hX
  have hy := awake_of T.chain hR
  have hm := qr.sound y s R X hR hXR
  have hb := h.backed.trans (T.good.relay 5 (by omega) le_rfl w hw y hy (by omega)).1
  obtain ⟨b1, b2⟩ := T.good.relay 2 le_rfl (by omega) y (T.chain.before s 2 6 (by omega) hy) w (T.chain.before s 3 5 (by omega) hw) (by omega)
  refine wins_of hc (support (r.look y s 2 (4 * s + 6)).resolved (r.seen y s 6) X) (fun x ⟨⟨Y, hY, hXY⟩, _⟩ hn => ⟨Y, h.resolved x Y ((b1 x Y hY.1).resolve_right fun h1 => hn (twice_mono h.all h1)) hXY fun h0 => b2 Y hY.2.1 ((T.chain.roots w _).ge.trans h0), hXY⟩) ?_
  have h0 : support (r.look y s 2 (4 * s + 6)).resolved (r.seen y s 6) X ∩ votedTwice S.all = ∅ := Set.eq_empty_of_forall_notMem fun x ⟨h1, h2⟩ => once_iff.2 h1.2 (hb.twice h2)
  rw [h0, hc.empty]
  exact (hc.mono s _ _ hb.heard).trans_lt hm

theorem wins {X w S} (hX : Carried (wider k c committee way Φ dom q) q r s X ∨ r.Found s X) (hw : w ∈ r.up s 5) (h : Sees r w s 5 X S) : Wins count s S X :=
  hX.elim (fun hX => T.carried_wins hX (T.chain.before s 3 5 (by omega) hw) h) fun hX => T.found_wins hX hw h

/-- **Such blocks are on one chain**, whatever the roots are. -/
theorem solid_one {X Y} (hX : Carried (wider k c committee way Φ dom q) q r s X ∨ r.Found s X) (hY : Carried (wider k c committee way Φ dom q) q r s Y ∨ r.Found s Y) : OneChain X Y := by
  have key : ∀ {Z}, r.Found s Z → OneChain X Y := fun ⟨y, _, hR, _⟩ =>
    have hy := T.chain.before s 5 6 (by omega) (awake_of T.chain hR)
    have sees : ∀ {Z}, Sees r y s 5 Z (full (r.seen y s 5) 0) := ⟨T.chain.keeps s 5 (by omega) y hy 3 (by omega), backed_of le_rfl, fun _ _ h _ _ => T.chain.keeps s 5 (by omega) y hy 3 (by omega) h⟩
    (T.wins hX hy sees).one le_rfl T.counts T.chain.tree (T.wins hY hy sees)
  exact hX.elim (fun h1 => hY.elim (T.carried_one h1) key) key

/-- **All votes of the next slot extend `C`**, if finality does not rule it out and no lock is against it, but for those from the same slot. -/
theorem vote {C} (hC : Carried (wider k c committee way Φ dom q) q r s C ∨ r.Found s C) (roots : ∀ w ∈ r.up s 5, OneChain C (Φ w (4 * s + 5)).root) (goes : ∀ w ∈ r.voters (s + 1), InTime r w s C → Goes Φ dom w s C)
    (locks : ∀ w ∈ r.voters (s + 1), ∀ X ∈ r.locks (wider k c committee way Φ dom q) w (s + 1), OneChain C X ∨ ∃ E ∈ q w (s + 1) 1, X ≤ E.block) : (r.outcome (wider k c committee way Φ dom q)).AllVoteFor (s + 1) C := by
  obtain ⟨place, hp⟩ := T.rule.order (s + 1)
  have key : ∀ n, ∀ w ∈ r.voters (s + 1), place w = n → C ≤ r.vote (s + 1) w := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    rintro w hw rfl
    have hw5 := T.chain.joined s hw
    have hl : ∀ X ∈ r.locks (wider k c committee way Φ dom q) w (s + 1), OneChain C X := fun X hX => by
      rcases locks w hw X hX with h | ⟨E, hE, h⟩
      · exact h
      · obtain ⟨x, hx, h1, h2⟩ := T.early_voter hE (Nat.le_succ_of_le T.from')
        exact T.chain.tree _ _ _ (ih _ (hp w hw E hE x hx h2) x hx rfl) (h.trans h1)
    rcases roots w hw5 with h | h
    · exact h.trans (T.vote_root hw)
    have keep := T.chain.keeps s 5 (by omega) w hw5 3 (by omega)
    obtain ⟨_, Y, hY, hCY, -⟩ := (T.wins (S := r.look w s 3 (4 * s + 5)) hC hw5 (sees_of T.chain le_rfl le_rfl (backed_of keep) (by omega) h)).supporter T.counts
    obtain ⟨H, hH, hv⟩ := works.votes T.toGiven s w hw
    exact (works.passes T.toGiven s C T.from' w hw5 (T.wins hC hw5 (sees_of T.chain Set.subset_union_left Set.subset_union_left (view_le T.chain hw5) (by omega) h)) h
      (goes w hw ⟨Y, hY.2.1, hCY⟩) _ hl H hH).trans hv
  exact fun w hw => key _ w hw rfl

end Turn

namespace Round
variable {s lo : Nat} (T : Round k c committee way Φ dom q r s lo)
include T

include works
theorem solid {C} (hC : Carried (wider k c committee way Φ dom q) q r s C ∨ r.Found s C) : ∀ X, Carried (wider k c committee way Φ dom q) q r s X → OneChain C X := fun _ hX => T.solid_one hC (Or.inl hX)

/-- **All votes of the next slot extend it.** -/
theorem next {C} (hC : Carried (wider k c committee way Φ dom q) q r s C ∨ r.Found s C) : (r.outcome (wider k c committee way Φ dom q)).AllVoteFor (s + 1) C :=
  have one := T.solid hC
  T.vote hC (fun w _ => one _ (T.root w _ (by omega))) (T.goes C one) fun w hw X hX => (T.locks w (T.chain.joined s hw) X hX).imp_left (one X)

/-- What a node confirms is such a block. -/
theorem confirmed {v C} (hC : r.Confirms (wider k c committee way Φ dom q) v s C) : Carried (wider k c committee way Φ dom q) q r s C ∨ r.Found s C := by
  obtain ⟨qr, -, -⟩ := T.reading
  obtain ⟨⟨R, hR, hCR⟩, -⟩ := hC
  exact (output_from qr hR hCR).elim Or.inr fun h => Or.inl (T.down h (T.root v _ (by omega)))

/-- Every awake node confirms what all voted for. -/
theorem confirms {v C} (hC : (r.outcome (wider k c committee way Φ dom q)).AllVoteFor s C) (hv : v ∈ r.awake s) : r.Confirms (wider k c committee way Φ dom q) v s C := by
  obtain ⟨qr, hq, -⟩ := T.reading
  have one := T.solid (Or.inl (Or.inl hC))
  refine ⟨in_output T.chain T.counted qr T.good.toOnTime hC (hq ▸ T.clear C one) (one _ (T.root v _ (by omega))) hv, fun X hX => ?_⟩
  rcases T.vetoes v hv X hX with h | ⟨E, hE, h⟩
  · exact one X h
  · obtain ⟨x, hx, h1⟩ := (T.sound (s + 1) (Nat.le_succ_of_le T.from')).voted v E hE
    exact T.chain.tree _ _ _ (T.next (Or.inl (Or.inl hC)) x hx) (h.trans h1)
/-- **The block of a sole honest proposer is confirmed early** by nodes whose locks are carried. -/
theorem fast (rule : q.Rule (Today.locks count committee k c) Φ (Fresh.fast k c way.moved) count committee way.ballot r) {p : V} {Q : Proposal V B} (ho : way.leads r s p Q) (hon : r.OnTime ((wider k c committee way Φ dom q)).toCount (s + 1))
    (hq : 3 * count (s + 1) (committee (s + 1)) ≤ 4 * count (s + 1) (r.voters (s + 1) ∩ committee (s + 1))) {v : V} (hv : v ∈ r.awake s) (hv2 : v ∈ r.up (s + 1) 2)
    (held : ∀ M ∈ (Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c way.moved) q way.ballot r v s).all, Carried (wider k c committee way Φ dom q) q r s M.block) : q.Shows v (s + 1) Q.block := by
  have h := T.chain
  have exact' : ∀ w ∈ r.voters (s + 1), r.vote (s + 1) w = Q.block := works.leader s T.common p Q ho
  obtain ⟨x₀, hx₀⟩ := T.counted.someone _ hon
  have low : ∀ {X}, Carried (wider k c committee way Φ dom q) q r s X → X ≤ Q.block := fun hX => (T.next (Or.inl hX) x₀ hx₀).trans (exact' x₀ hx₀).le
  have hr : (Φ v (4 * (s + 1) + 2)).root ≤ Q.block := low (T.root v _ le_rfl)
  have there : ∀ x ∈ r.voters (s + 1), r.vote (s + 1) x ∈ r.has v (4 * (s + 1) + 2) := fun x hx => hon.blocks x hx v hv2 (hr.trans (exact' x hx).ge)
  have passes : ThreeQuarters count committee (s + 1) (r.look v (s + 1) 2 (4 * (s + 1) + 2)) Q.block := by
    have h2 := Set.ncard_le_ncard (s := r.voters (s + 1) ∩ committee (s + 1)) (t := backers (r.look v (s + 1) 2 (4 * (s + 1) + 2)) Q.block ∩ committee (s + 1))
      (fun x ⟨hx, hc⟩ => ⟨⟨_, ⟨hon.arrive x hx v hv2, there x hx, (h.roots v _).le.trans (hr.trans (exact' x hx).ge)⟩, (exact' x hx).ge⟩, hc⟩) (Set.toFinite _)
    exact hq.trans (Nat.mul_le_mul_left 4 h2)
  refine rule.must v s hv hv2 Q.block hr passes (fun M hM => Or.inr (low (held M hM))) fun w hw => ?_
  obtain ⟨x, hx, h2⟩ := (T.sound (s + 1) (Nat.le_succ_of_le T.from')).voted v w hw
  exact Or.inr (h2.trans (exact' x hx).le)

/-- **What all vote for is confirmed early** by nodes whose locks are carried, if somebody did not vote for it a slot before already. -/
theorem fast_of (rule : q.Rule (Today.locks count committee k c) Φ (Fresh.fast k c way.moved) count committee way.ballot r) {C : B} (hC : ∀ x ∈ r.voters (s + 1), C ≤ r.vote (s + 1) x) (hon : r.OnTime ((wider k c committee way Φ dom q)).toCount (s + 1))
    (hq : 3 * count (s + 1) (committee (s + 1)) ≤ 4 * count (s + 1) (r.voters (s + 1) ∩ committee (s + 1))) {v : V} (hv : v ∈ r.awake s) (hv2 : v ∈ r.up (s + 1) 2)
    (held : ∀ M ∈ (Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c way.moved) q way.ballot r v s).all, Carried (wider k c committee way Φ dom q) q r s M.block) : (∃ x ∈ r.voters s, C ≤ r.vote s x) ∨ q.Shows v (s + 1) C := by
  have h := T.chain
  obtain ⟨x₀, hx₀⟩ := T.counted.someone _ hon
  have one : ∀ {X}, Carried (wider k c committee way Φ dom q) q r s X → OneChain C X := fun hX => h.tree _ _ _ (hC x₀ hx₀) (T.next (Or.inl hX) x₀ hx₀)
  have root := T.root v (4 * (s + 1) + 2) le_rfl
  rcases one root with hr | hr
  · obtain ⟨x, hx, h1⟩ := T.behind root
    exact Or.inl ⟨x, hx, hr.trans h1⟩
  have there : ∀ x ∈ r.voters (s + 1), r.vote (s + 1) x ∈ r.has v (4 * (s + 1) + 2) := fun x hx => hon.blocks x hx v hv2 (hr.trans (hC x hx))
  have passes : ThreeQuarters count committee (s + 1) (r.look v (s + 1) 2 (4 * (s + 1) + 2)) C := by
    have h2 := Set.ncard_le_ncard (s := r.voters (s + 1) ∩ committee (s + 1)) (t := backers (r.look v (s + 1) 2 (4 * (s + 1) + 2)) C ∩ committee (s + 1))
      (fun x ⟨hx, hc⟩ => ⟨⟨_, ⟨hon.arrive x hx v hv2, there x hx, (h.roots v _).le.trans (hr.trans (hC x hx))⟩, hC x hx⟩, hc⟩) (Set.toFinite _)
    exact hq.trans (Nat.mul_le_mul_left 4 h2)
  refine Or.inr (rule.must v s hv hv2 C hr passes (fun M hM => one (held M hM)) fun w hw => ?_)
  obtain ⟨x, hx, h2⟩ := (T.sound (s + 1) (Nat.le_succ_of_le T.from')).voted v w hw
  exact h.tree _ _ _ (hC x hx) h2
end Round
end

end Consensus.Layers.Optimistic
end

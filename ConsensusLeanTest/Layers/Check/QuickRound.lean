module
public import ConsensusLeanTest.Layers.Check.QuickChain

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

section
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V} {way : Way V B} {Φ : V → Nat → Limits B} {dom : V → Nat → Set B} {q : Quick V B} {r : Run V B}

/-- A good slot. -/
structure Turn (k c : Nat) (committee : Nat → Set V) (way : Way V B) (Φ : V → Nat → Limits B) (dom : V → Nat → Set B) (q : Quick V B) (r : Run V B) (s : Nat) (lo : Nat := 0) : Prop extends
    Given k c committee way Φ dom q r lo where
  from' : lo ≤ s := by omega
  good : r.Good (wider k c committee way Φ dom q).toCount s
  arrive : q.Arrive r s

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

theorem all_view {C w} (hC : (r.outcome (wider k c committee way Φ dom q)).AllVoteFor s C) (hw : w ∈ r.up s 5) (hr : (Φ w (4 * s + 5)).root ≤ C) : Majority count s (r.view way.ballot w s).resolved (r.view way.ballot w s).all C :=
  T.counted.all s C T.good.toOnTime hC w (T.chain.before s 2 5 (by omega) hw) (4 * s + 5) (by omega) (fun x hx => hr.trans (hC x hx)) w 5 _ _
    ((resolved_mono T.chain (T.chain.before s 3 5 (by omega) hw) (by omega) (by omega) le_rfl).trans Set.subset_union_left) (view_le T.chain hw)
theorem quick_view {C w} (hC : Quickly q s C) (hw : w ∈ r.up s 5) (hr : (Φ w (4 * s + 5)).root ≤ C) : Heavy count committee s (r.view way.ballot w s) C :=
  T.quick_heavy hC (T.chain.before s 3 5 (by omega) hw) (by omega) hr Set.subset_union_left Set.subset_union_left
theorem view_looked {w} (hw : w ∈ r.up s 5) : heard (r.view way.ballot w s).all ⊆ committee s ∧ FewTwice count committee s (r.view way.ballot w s).all :=
  T.looked (show Backed _ (r.seen w s 5) from view_le T.chain hw) T.from'

/-- A block that three quarters back is on one chain with each one that more than half of single votes support, whatever blocks the node has. -/
theorem quick_maj {X C : B} {y d} {S : Look V B} (hX : Quickly q s X) (hy : y ∈ r.up s 3) (h3 : r.seen y s 3 ⊆ S.all) (hb : Backed S.all (r.seen y s d)) (hsub : S.resolved ⊆ S.all) (hC : Majority count s S.resolved S.all C) : OneChain C X := by
  obtain ⟨n, rfl⟩ := T.start hX
  obtain ⟨v, w, hw, hXw⟩ := hX
  have h4 := (quick_allowed T.rule w hw).2
  have g := T.rule.genuine v _ w hw
  have b1 := (T.arrive v w hw y hy).1
  have there : ∀ x Y, (x, Y) ∈ w.votes.resolved → (x, Y) ∈ S.all ∨ x ∈ votedTwice S.all := fun x Y hY => (b1 x Y (g.1 hY)).imp (h3 ·) (twice_mono h3 ·)
  obtain ⟨x, ⟨⟨Y, hY, hwY⟩, -⟩, ⟨Z, hZ, hCZ⟩, h5⟩ : ((backers w.votes w.block ∩ committee (n + 1)) ∩ support S.resolved S.all C).Nonempty := by
    by_contra hn
    have a1 := T.counts.union (n + 1) (backers w.votes w.block ∩ committee (n + 1)) (support S.resolved S.all C)
    have a2 := T.counts.mono (n + 1) (backers w.votes w.block ∩ committee (n + 1) ∪ support S.resolved S.all C) (heard S.all) (by
      rintro x (⟨⟨Y, hY, _⟩, _⟩ | ⟨⟨Z, hZ, _⟩, _⟩)
      · exact (there x Y hY).elim (fun h => ⟨Y, h⟩) fun ⟨Y, _, h, _⟩ => ⟨Y, h⟩
      · exact ⟨Z, hsub hZ⟩)
    have a3 := T.counts.mono (n + 1) _ _ (T.looked hb T.from').1
    rw [Set.not_nonempty_iff_eq_empty.1 hn, T.counts.empty] at a1
    unfold ThreeQuarters at h4
    unfold Majority at hC
    omega
  have hY' := (there x Y hY).resolve_right fun h => once_iff.2 h5 h
  obtain rfl := h5 Y Z hY' (hsub hZ)
  exact T.chain.tree _ _ _ hCZ (hXw.trans hwY)

/-- What has a majority in a view is on one chain with what is carried. -/
theorem maj_carried {C X w} (hw : w ∈ r.up s 5) (hC : Majority count s (r.view way.ballot w s).resolved (r.view way.ballot w s).all C) (hX : Carried (wider k c committee way Φ dom q) q r s X) : OneChain C X := by
  have h3 := T.chain.before s 3 5 (by omega) hw
  rcases hX with hX | hX
  · exact (Today.maj_meets T.counts T.chain T.good.toOnTime (T.chain.before s 2 5 (by omega) hw) view_sub ((T.chain.keeps s 3 (by omega) w h3 2 (by omega)).trans Set.subset_union_left) (view_le T.chain hw) hX hC).symm
  · exact T.quick_maj hX h3 Set.subset_union_left (view_le T.chain hw) view_sub hC
end Turn

/-- A good slot in which all is followed that nodes go by. -/
structure Round (k c : Nat) (committee : Nat → Set V) (way : Way V B) (Φ : V → Nat → Limits B) (dom : V → Nat → Set B) (q : Quick V B) (r : Run V B) (s : Nat) (lo : Nat := 0) : Prop extends
    Turn k c committee way Φ dom q r s lo where
  root : ∀ v, ∀ t ≤ 4 * (s + 1) + 2, Carried (wider k c committee way Φ dom q) q r s (Φ v t).root
  /-- Finality rules out nothing that is on one chain with all that is carried. -/
  clear : ∀ C, (∀ X, Carried (wider k c committee way Φ dom q) q r s X → OneChain C X) → Clear Φ dom (wider k c committee way Φ dom q) r (s + 1) C
  goes : ∀ C, (∀ X, Carried (wider k c committee way Φ dom q) q r s X → OneChain C X) → ∀ w ∈ r.up s 5, InTime r w s C → Goes Φ dom w s C
  free : ∀ v, ∀ t ≤ 4 * (s + 1) + 1, ∀ C ∈ r.has v t, (∀ X, Carried (wider k c committee way Φ dom q) q r s X → X ≤ C) → C ∈ (Φ v t).stop
  /-- The locks of a proposer, of a voter, and those after the count. -/
  binds : ∀ w ∈ r.up s 4, ∀ X ∈ (wider k c committee way Φ dom q).binds r w s (r.look w s 4 (4 * s + 4)), Carried (wider k c committee way Φ dom q) q r s X
  locks : ∀ w ∈ r.up s 5, ∀ X ∈ r.locks (wider k c committee way Φ dom q) w (s + 1), Carried (wider k c committee way Φ dom q) q r s X ∨ ∃ E ∈ q w (s + 1) 1, X ≤ E.block
  vetoes : ∀ w ∈ r.awake s, ∀ X ∈ (wider k c committee way Φ dom q).vetoes r w s, Carried (wider k c committee way Φ dom q) q r s X ∨ ∃ E ∈ q.all w (s + 1), X ≤ E.block

/-- **What the proofs need to know of a way**, in a run in which the others are few. -/
class Way.Works (way : Way V B) (k c : Nat) (committee : Nat → Set V) (Φ : V → Nat → Limits B) (dom : V → Nat → Set B) (q : Quick V B) (r : Run V B) : Prop where
  /-- Nodes read results and heads as the proofs of the chain ask. -/
  reads : ∀ {lo}, Given k c committee way Φ dom q r lo → ∃ qr : r.Reading (wider k c committee way Φ dom q), qr.clear = Clear Φ dom (wider k c committee way Φ dom q) r ∧ ∀ v s C, Goes Φ dom v s C → qr.able v s C
  /-- A vote extends a head of the voter. -/
  votes : ∀ {lo}, Given k c committee way Φ dom q r lo → ∀ s, ∀ w ∈ r.voters (s + 1), ∃ H ∈ way.heads Φ dom w s (r.locks (wider k c committee way Φ dom q) w (s + 1)) (r.view way.ballot w s), H ≤ r.vote (s + 1) w
  /-- The head of a voter extends a block that three quarters back, if limits and locks allow this. -/
  passes : ∀ {lo}, Given k c committee way Φ dom q r lo → ∀ s C, lo ≤ s → ∀ w ∈ r.up s 5, Heavy Optimistic.count committee s (r.view way.ballot w s) C → (Φ w (4 * s + 5)).root ≤ C → Goes Φ dom w s C → ∀ L : Set B, (∀ X ∈ L, OneChain C X) →
    ∀ H ∈ way.heads Φ dom w s L (r.view way.ballot w s), C ≤ H
  /-- **Voters vote for the proposal of a sole leader**, and for nothing beyond it. -/
  leader : ∀ s {lo}, Round k c committee way Φ dom q r s lo → ∀ p Q, way.leads r s p Q → ∀ w ∈ r.voters (s + 1), r.vote (s + 1) w = Q.block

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
theorem vote_majority {s w C} (hw : w ∈ r.voters (s + 1)) (hC : Majority Optimistic.count s (r.view way.ballot w s).resolved (r.view way.ballot w s).all C) (hX : ∀ X ∈ r.locks (wider k c committee way Φ dom q) w (s + 1), OneChain C X)
    (hc : Clear Φ dom (wider k c committee way Φ dom q) r (s + 1) C) (ha : Goes Φ dom w s C) : C ≤ r.vote (s + 1) w :=
  have ⟨qr, hq, h1⟩ := works.reads G
  have ⟨H, hH, h⟩ := works.votes G s w hw
  (qr.reaches s w C _ (Or.inr ⟨G.chain.joined s hw, rfl, h1 w s C ha⟩) _ H hH hC hX (hq ▸ hc)).trans h
/-- **What all voters voted for is in every vote of the next slot**, if no lock is against it. -/
theorem in_vote {s w C} (hs : r.OnTime (wider k c committee way Φ dom q).toCount s) (hC : (r.outcome (wider k c committee way Φ dom q)).AllVoteFor s C) (hu : r.Uncontested (wider k c committee way Φ dom q) (s + 1) C)
    (hw : w ∈ r.voters (s + 1)) (ready : r.Ready (wider k c committee way Φ dom q) w s) (hX : ∀ X ∈ r.locks (wider k c committee way Φ dom q) w (s + 1), OneChain C X) : C ≤ r.vote (s + 1) w := by
  have h := G.chain
  obtain ⟨qr, -⟩ := works.reads G
  rcases one_down h.tree (root_one h qr hu w) le_rfl (h.climbs w (4 * s + 5) _ (by omega)) with h1 | h1
  · exact h1.trans (G.vote_root hw)
  · have hws := h.joined s hw
    obtain ⟨H, hH, hv⟩ := works.votes G s w hw
    exact (qr.reaches s w C _ (Or.inr ⟨hws, rfl, qr.isAble s w hws ready C (vote_there h G.counted hs hC hws fun x hx => (h.climbs w _ _ (by omega)).trans (h1.trans (hC x hx)))⟩) _ H hH
      (G.counted.all s C hs hC w (h.before s 2 5 (by omega) hws) (4 * s + 5) (by omega) (fun x hx => h1.trans (hC x hx)) w 5 _ _
        ((resolved_mono h (h.before s 3 5 (by omega) hws) (by omega) (by omega) le_rfl).trans Set.subset_union_left) (view_le h hws)) hX (qr.isClear _ _ hu)).trans hv
end Given

namespace Turn
variable {s lo : Nat} (T : Turn k c committee way Φ dom q r s lo)
include T works

/-- How nodes read results and heads. It says nothing of locks. -/
theorem reading : ∃ qr : r.Reading (wider k c committee way Φ dom q), qr.clear = Clear Φ dom (wider k c committee way Φ dom q) r ∧ ∀ v s C, Goes Φ dom v s C → qr.able v s C := works.reads T.toGiven

/-- What a result extends has a majority at this node, also in its view. -/
theorem found_own {C y R} (hR : r.result y s = some R) (hC : C ≤ R) : Majority count s (r.view way.ballot y s).resolved (r.view way.ballot y s).all C := by
  obtain ⟨qr, -, -⟩ := T.reading
  exact T.counted.own s C y (awake_of T.chain hR) (qr.sound y s R C hR hC)

theorem found_carried {C X} (hC : r.Found s C) (hX : Carried (wider k c committee way Φ dom q) q r s X) : OneChain C X :=
  let ⟨_, _, hR, hCR⟩ := hC
  T.maj_carried (T.chain.before s 5 6 (by omega) (awake_of T.chain hR)) (T.found_own hR hCR) hX

theorem found_view {C w} (hC : r.Found s C) (hw : w ∈ r.up s 5) (hr : (Φ w (4 * s + 5)).root ≤ C) :
    Majority count s (r.view way.ballot w s).resolved (r.view way.ballot w s).all C ∧ InTime r w s C := by
  obtain ⟨qr, -, -⟩ := T.reading
  obtain ⟨y, R, hR, hCR⟩ := hC
  exact T.counted.passed s C T.good y (awake_of T.chain hR) (qr.sound y s R C hR hCR) w hw hr
/-- Two results are on one chain below `C` and `C'`, if no root is against `C`. -/
theorem found_found {C C'} (root : ∀ w, OneChain C (Φ w (4 * s + 5)).root) (hC : r.Found s C) (hC' : r.Found s C') : OneChain C C' := by
  obtain ⟨qr, -, -⟩ := T.reading
  obtain ⟨y, R, hR, hCR⟩ := id hC'
  have hy5 := T.chain.before s 5 6 (by omega) (awake_of T.chain hR)
  rcases root y with h | h
  · exact T.chain.tree _ _ R ((h.trans (T.chain.climbs y _ _ (by omega))).trans (qr.aboveRoot y s R hR)) hCR
  · exact T.counted.one s _ _ _ view_sub (T.found_view hC hy5 h).1 (T.found_own hR hCR)
theorem solid_one {X Y} (root : ∀ w, OneChain X (Φ w (4 * s + 5)).root) (hX : Carried (wider k c committee way Φ dom q) q r s X ∨ r.Found s X) (hY : Carried (wider k c committee way Φ dom q) q r s Y ∨ r.Found s Y) : OneChain X Y :=
  hX.elim (fun hX => hY.elim (T.carried_one hX) fun hY => (T.found_carried hY hX).symm) fun hX => hY.elim (T.found_carried hX) (T.found_found root hX)

/-- A walk of a voter passes an optimistic lock, if no lock of the node is against it. -/
theorem quick_reach {C w L H} (hC : Quickly q s C) (hw : w ∈ r.up s 5) (hr : (Φ w (4 * s + 5)).root ≤ C) (hL : ∀ X ∈ L, OneChain C X) (go : InTime r w s C → Goes Φ dom w s C)
    (hH : H ∈ (wider k c committee way Φ dom q).heads w s L (r.view way.ballot w s)) : C ≤ H := by
  exact works.passes T.toGiven s C T.from' w hw (T.quick_view hC hw hr) hr (go ⟨C, T.chain.stores w _ _ (by omega) (T.there (Or.inr hC) (T.chain.before s 2 5 (by omega) hw) ((T.chain.climbs w (4 * s + 2) (4 * s + 5) (by omega)).trans hr)), le_rfl⟩) L hL H hH

/-- **All votes of the next slot extend `C`**, if finality does not rule it out and no lock is against it, but for those from the same slot. -/
theorem vote {C} (hC : Carried (wider k c committee way Φ dom q) q r s C ∨ r.Found s C) (roots : ∀ w, OneChain C (Φ w (4 * s + 5)).root) (clear : Clear Φ dom (wider k c committee way Φ dom q) r (s + 1) C) (goes : ∀ w ∈ r.up s 5, InTime r w s C → Goes Φ dom w s C)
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
    rcases roots w with h | h
    · exact h.trans (T.vote_root hw)
    have maj : Majority count s (r.view way.ballot w s).resolved (r.view way.ballot w s).all C → InTime r w s C → C ≤ r.vote (s + 1) w := fun h1 h2 =>
      T.vote_majority hw h1 hl clear (goes w hw5 h2)
    rcases hC with (hA | hQ) | hF
    · exact maj (T.all_view hA hw5 h) ⟨C, T.chain.stores w _ _ (by omega) (T.there (Or.inl hA) (T.chain.before s 2 5 (by omega) hw5) ((T.chain.climbs w (4 * s + 2) (4 * s + 5) (by omega)).trans h)), le_rfl⟩
    · obtain ⟨H, hH, hv⟩ := works.votes T.toGiven s w hw
      exact (T.quick_reach hQ hw5 h hl (goes w hw5) hH).trans hv
    · obtain ⟨h1, h2⟩ := T.found_view hF hw5 h
      exact maj h1 h2
  exact fun w hw => key _ w hw rfl

end Turn

namespace Round
variable {s lo : Nat} (T : Round k c committee way Φ dom q r s lo)
include T

omit works in
/-- **The highest block with enough votes at a proposer**: half of single votes, or three quarters of the committee. All that is carried is part of it, and a node may stop at each block after it. -/
theorem top {p : V} (hp : p ∈ r.up s 4) : let S := r.look p s 4 (4 * s + 4)
    ∃ Z, (Majority Optimistic.count s S.resolved S.all Z ∨ Heavy Optimistic.count committee s S Z) ∧ (Φ p (4 * s + 4)).root ≤ Z ∧ (∀ C, Carried (wider k c committee way Φ dom q) q r s C → C ≤ Z) ∧
      (∃ x Y, (x, Y) ∈ S.resolved ∧ Z ≤ Y ∧ x ∉ votedTwice S.all) ∧ ∀ v, ∀ t ≤ 4 * (s + 1) + 1, ∀ E ∈ r.has v t, Z ≤ E → E ∈ (Φ v t).stop := by
  have h := T.chain
  have hc := T.counts
  have ht := h.tree
  intro S
  have hl : heard S.all ⊆ committee s ∧ FewTwice Optimistic.count committee s S.all := T.looked (show Backed _ (r.seen p s 4) from backed_of le_rfl) T.from'
  let Has : B → Prop := fun C => Majority Optimistic.count s S.resolved S.all C ∨ Heavy Optimistic.count committee s S C
  have has : ∀ {C}, Carried (wider k c committee way Φ dom q) q r s C → (Φ p (4 * s + 4)).root ≤ C → Has C := by
    intro C hC hr
    rcases hC with hC | hC
    · exact Or.inl (T.counted.all s C T.good.toOnTime hC p (h.before s 2 4 (by omega) hp) (4 * s + 4) (by omega) (fun x hx => hr.trans (hC x hx)) p 4 _ _ (resolved_mono h hp (by omega) (by omega) le_rfl) (backed_of le_rfl))
    · exact Or.inr (T.quick_heavy hC (h.before s 3 4 (by omega) hp) (by omega) hr (resolved_mono h hp (by omega) (by omega) le_rfl) (h.keeps s 4 (by omega) p hp 3 (by omega)))
  have single : ∀ {C}, Has C → ∃ x Y, (x, Y) ∈ S.resolved ∧ C ≤ Y ∧ x ∉ votedTwice S.all := fun hC => hC.elim (Chain.supporter hc) fun hC => hC.supporter hc hl.2
  have one : ∀ {C E}, Has C → Has E → OneChain C E := fun hC hE => hC.elim
    (fun hC => hE.elim (share look_sub hc ht hC) fun hE => (Heavy.majority hc ht look_sub hl.1 hE hC).symm)
    fun hC => hE.elim (Heavy.majority hc ht look_sub hl.1 hC) (Heavy.one hc ht look_sub hl.2 hC)
  obtain ⟨Z, ⟨hZ, hrZ⟩, top⟩ := greatest (S := {C | Has C ∧ (Φ p (4 * s + 4)).root ≤ C}) ((T.knows.finite p (4 * s + 4)).subset fun C hC =>
      have ⟨_, _, hY, hCY, _⟩ := single hC.1
      T.knows.below p _ _ hY.2.1 C hCY) ⟨_, has (T.root _ _ (by omega)) le_rfl, le_rfl⟩ fun C hC E hE => one hC.1 hE.1
  have low : ∀ {C}, Carried (wider k c committee way Φ dom q) q r s C → C ≤ Z := fun hC => (T.carried_one hC (T.root p (4 * s + 4) (by omega))).elim (·.trans hrZ) fun hr => top ⟨has hC hr, hr⟩
  exact ⟨Z, hZ, hrZ, fun _ => low, single hZ, fun v t ht E hE hZE => T.free _ _ ht _ hE fun X hX => (low hX).trans hZE⟩

include works
theorem solid {C} (hC : Carried (wider k c committee way Φ dom q) q r s C ∨ r.Found s C) : ∀ X, Carried (wider k c committee way Φ dom q) q r s X → OneChain C X := fun _ hX => hC.elim (fun h => T.carried_one h hX) fun h => T.found_carried h hX

/-- **All votes of the next slot extend it.** -/
theorem next {C} (hC : Carried (wider k c committee way Φ dom q) q r s C ∨ r.Found s C) : (r.outcome (wider k c committee way Φ dom q)).AllVoteFor (s + 1) C :=
  have one := T.solid hC
  T.vote hC (fun w => one _ (T.root w _ (by omega))) (T.clear C one) (T.goes C one) fun w hw X hX => (T.locks w (T.chain.joined s hw) X hX).imp_left (one X)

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
theorem fast {p : V} {Q : Proposal V B} (ho : way.leads r s p Q) (hon : r.OnTime ((wider k c committee way Φ dom q)).toCount (s + 1))
    (hq : 3 * count (s + 1) (committee (s + 1)) ≤ 4 * count (s + 1) (r.voters (s + 1) ∩ committee (s + 1))) {v : V} (hv : v ∈ r.awake s) (hv' : v ∈ r.awake (s + 1))
    (held : ∀ M ∈ (Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c way.moved) q way.ballot r v s).all, Carried (wider k c committee way Φ dom q) q r s M.block) : q.Shows v (s + 1) Q.block := by
  have h := T.chain
  have exact' : ∀ w ∈ r.voters (s + 1), r.vote (s + 1) w = Q.block := works.leader s T p Q ho
  obtain ⟨x₀, hx₀⟩ := T.counted.someone _ hon
  have low : ∀ {X}, Carried (wider k c committee way Φ dom q) q r s X → X ≤ Q.block := fun hX => (T.next (Or.inl hX) x₀ hx₀).trans (exact' x₀ hx₀).le
  have hv2 := h.before (s + 1) 2 6 (by omega) hv'
  have hr : (Φ v (4 * (s + 1) + 2)).root ≤ Q.block := low (T.root v _ le_rfl)
  have there : ∀ x ∈ r.voters (s + 1), r.vote (s + 1) x ∈ r.has v (4 * (s + 1) + 2) := fun x hx => hon.blocks x hx v hv2 (hr.trans (exact' x hx).ge)
  have passes : ThreeQuarters count committee (s + 1) (r.look v (s + 1) 2 (4 * (s + 1) + 2)) Q.block := by
    have h2 := Set.ncard_le_ncard (s := r.voters (s + 1) ∩ committee (s + 1)) (t := backers (r.look v (s + 1) 2 (4 * (s + 1) + 2)) Q.block ∩ committee (s + 1))
      (fun x ⟨hx, hc⟩ => ⟨⟨_, ⟨hon.arrive x hx v hv2, there x hx, (h.roots v _).le.trans (hr.trans (exact' x hx).ge)⟩, (exact' x hx).ge⟩, hc⟩) (Set.toFinite _)
    exact hq.trans (Nat.mul_le_mul_left 4 h2)
  refine T.rule.must v s hv hv2 Q.block hr passes (fun M hM => Or.inr (low (held M hM))) fun w hw => ?_
  obtain ⟨x, hx, h2⟩ := (T.sound (s + 1) (Nat.le_succ_of_le T.from')).voted v w hw
  exact Or.inr (h2.trans (exact' x hx).le)
end Round
end

end Consensus.Layers.Optimistic
end

module
public import ConsensusLeanTest.Layers.Check.QuickClaims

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
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V} {rank : B → Nat} {Φ : V → Nat → Limits B} {dom : V → Nat → Set B} {q : Quick V B} {r : Run V B}

/-- A good slot. -/
structure Turn (k c : Nat) (committee : Nat → Set V) (rank : B → Nat) (Φ : V → Nat → Limits B) (dom : V → Nat → Set B) (q : Quick V B) (r : Run V B) (s : Nat) : Prop extends
    Given k c committee rank Φ dom q r where
  good : r.Good (wide k c committee rank Φ dom q).toCount s
  arrive : q.Arrive r s

namespace Turn
variable {s : Nat} (T : Turn k c committee rank Φ dom q r s)
include T

theorem down {X Y : B} (h : X ≤ Y) (hY : Carried (wide k c committee rank Φ dom q) q r s Y) : Carried (wide k c committee rank Φ dom q) q r s X := hY.imp (fun hY x hx => h.trans (hY x hx)) fun ⟨v, L, hL, h1⟩ => ⟨v, L, hL, h.trans h1⟩
theorem behind {X} (hX : Carried (wide k c committee rank Φ dom q) q r s X) : ∃ x ∈ r.voters s, X ≤ r.vote s x := by
  rcases hX with hX | ⟨v, L, hL, h1⟩
  · obtain ⟨x, hx⟩ := T.counted.someone s T.good.toOnTime
    exact ⟨x, hx, hX x hx⟩
  · obtain ⟨x, hx, h2⟩ := (T.sound s).voted v L hL
    exact ⟨x, hx, h1.trans h2⟩
/-- Two such blocks are on one chain. -/
theorem carried_one {X Y} (hX : Carried (wide k c committee rank Φ dom q) q r s X) (hY : Carried (wide k c committee rank Φ dom q) q r s Y) : OneChain X Y := by
  rcases hX with hX | hX
  · obtain ⟨x, hx, h⟩ := T.behind hY
    exact T.chain.tree _ _ _ (hX x hx) h
  rcases hY with hY | hY
  · obtain ⟨x, hx, h⟩ := T.behind (Or.inr hX)
    exact T.chain.tree _ _ _ h (hY x hx)
  · obtain ⟨v, L, hL, h1⟩ := hX
    obtain ⟨w, M, hM, h2⟩ := hY
    exact one_down T.chain.tree ((T.sound s).one v w L hL M hM) h1 h2
/-- A node has such a block in time, unless its root is against it. -/
theorem there {X w} (hX : Carried (wide k c committee rank Φ dom q) q r s X) (hw : w ∈ r.up s 2) (hr : (Φ w (4 * s + 2)).root ≤ X) : X ∈ r.has w (4 * s + 2) := by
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

/-- How nodes read results and heads. It says nothing of locks. -/
theorem reading : ∃ qr : r.Reading (wide k c committee rank Φ dom q), qr.clear = Clear Φ dom (wide k c committee rank Φ dom q) r ∧ ∀ v s C, Goes Φ dom v s C → qr.able v s C := clearReads T.counts T.domain T.knows T.finite T.chain T.law

theorem all_view {C w} (hC : (r.outcome (wide k c committee rank Φ dom q)).AllVoteFor s C) (hw : w ∈ r.up s 5) (hr : (Φ w (4 * s + 5)).root ≤ C) : Majority count s (r.view twoProposals w s).resolved (r.view twoProposals w s).all C :=
  T.counted.all s C T.good.toOnTime hC w (T.chain.before s 2 5 (by omega) hw) (4 * s + 5) (by omega) (fun x hx => hr.trans (hC x hx)) w 5 _ _
    ((resolved_mono T.chain (T.chain.before s 3 5 (by omega) hw) (by omega) (by omega) le_rfl).trans Set.subset_union_left) (view_le T.chain hw)
theorem quick_view {C w} (hC : Quickly q s C) (hw : w ∈ r.up s 5) (hr : (Φ w (4 * s + 5)).root ≤ C) : Heavy count committee s (r.view twoProposals w s) C :=
  T.quick_heavy hC (T.chain.before s 3 5 (by omega) hw) (by omega) hr Set.subset_union_left Set.subset_union_left
theorem view_looked {w} (hw : w ∈ r.up s 5) : heard (r.view twoProposals w s).all ⊆ committee s ∧ FewTwice count committee s (r.view twoProposals w s).all :=
  T.looked (show Backed _ (r.seen w s 5) from view_le T.chain hw)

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
    have a3 := T.counts.mono (n + 1) _ _ (T.looked hb).1
    rw [Set.not_nonempty_iff_eq_empty.1 hn, T.counts.empty] at a1
    unfold ThreeQuarters at h4
    unfold Majority at hC
    omega
  have hY' := (there x Y hY).resolve_right fun h => once_iff.2 h5 h
  obtain rfl := h5 Y Z hY' (hsub hZ)
  exact T.chain.tree _ _ _ hCZ (hXw.trans hwY)

/-- What a result extends has a majority at this node, also in its view. -/
theorem found_own {C y R} (hR : r.result y s = some R) (hC : C ≤ R) : Majority count s (r.view twoProposals y s).resolved (r.view twoProposals y s).all C := by
  obtain ⟨qr, -, -⟩ := T.reading
  exact T.counted.own s C y (awake_of T.chain hR) (qr.sound y s R C hR hC)

/-- What has a majority in a view is on one chain with what is carried. -/
theorem maj_carried {C X w} (hw : w ∈ r.up s 5) (hC : Majority count s (r.view twoProposals w s).resolved (r.view twoProposals w s).all C) (hX : Carried (wide k c committee rank Φ dom q) q r s X) : OneChain C X := by
  have h3 := T.chain.before s 3 5 (by omega) hw
  rcases hX with hX | hX
  · exact (Today.maj_meets T.counts T.chain T.good.toOnTime (T.chain.before s 2 5 (by omega) hw) view_sub ((T.chain.keeps s 3 (by omega) w h3 2 (by omega)).trans Set.subset_union_left) (view_le T.chain hw) hX hC).symm
  · exact T.quick_maj hX h3 Set.subset_union_left (view_le T.chain hw) view_sub hC
theorem found_carried {C X} (hC : r.Found s C) (hX : Carried (wide k c committee rank Φ dom q) q r s X) : OneChain C X :=
  let ⟨_, _, hR, hCR⟩ := hC
  T.maj_carried (T.chain.before s 5 6 (by omega) (awake_of T.chain hR)) (T.found_own hR hCR) hX

theorem found_view {C w} (hC : r.Found s C) (hw : w ∈ r.up s 5) (hr : (Φ w (4 * s + 5)).root ≤ C) :
    Majority count s (r.view twoProposals w s).resolved (r.view twoProposals w s).all C ∧ InTime r w s C := by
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
theorem solid_one {X Y} (root : ∀ w, OneChain X (Φ w (4 * s + 5)).root) (hX : Carried (wide k c committee rank Φ dom q) q r s X ∨ r.Found s X) (hY : Carried (wide k c committee rank Φ dom q) q r s Y ∨ r.Found s Y) : OneChain X Y :=
  hX.elim (fun hX => hY.elim (T.carried_one hX) fun hY => (T.found_carried hY hX).symm) fun hX => hY.elim (T.found_carried hX) (T.found_found root hX)

/-- A walk of a voter passes an optimistic lock, if no lock of the node is against it. -/
theorem quick_reach {C w L H} (hC : Quickly q s C) (hw : w ∈ r.up s 5) (hr : (Φ w (4 * s + 5)).root ≤ C) (hL : ∀ X ∈ L, OneChain C X) (go : InTime r w s C → Goes Φ dom w s C)
    (hH : H ∈ (wide k c committee rank Φ dom q).heads w s L (r.view twoProposals w s)) : C ≤ H := by
  obtain ⟨X, hX, hwk, he⟩ := hH
  have hCw := T.there (Or.inr hC) (T.chain.before s 2 5 (by omega) hw) ((T.chain.climbs w (4 * s + 2) (4 * s + 5) (by omega)).trans hr)
  have one : OneChain C X := hX.1.elim (fun e => by rw [e, forHead_root]; exact Or.inr hr) (hL X)
  refine one.elim (·.trans (walk_le hwk)) fun hle => ?_
  have hRX : (Φ w (4 * s + 5)).root ≤ X := forHead_root.symm.le.trans (hX.2 (Or.inl rfl))
  have hin : ((Φ w (4 * s + 5)).inside (dom w s)).Fits C := go ⟨C, T.chain.stores w _ _ (by omega) hCw, le_rfl⟩
  have hin : (forHead Φ dom w s (r.view twoProposals w s).time).Fits C := by
    change (forHead Φ dom w s (4 * s + 5)).Fits C
    rwa [forHead_vote]
  rcases hin with hin | hin
  · have hl := T.view_looked hw
    exact walk_le (heavy_passes view_sub T.counts T.chain.tree ((T.finite w _).subset forHead_sub) hle hl.1 hl.2 (T.quick_view hC hw hr)
      (fun E h1 h2 => cross_between hin ((hX.2 (Or.inl rfl)).trans h1.le) h2) hwk he).2
  · exact (hin.trans (hX.2 (Or.inl rfl))).trans (walk_le hwk)

/-- **All votes of the next slot extend `C`**, if finality does not rule it out and no lock is against it, but for those from the same slot. -/
theorem vote {C} (hC : Carried (wide k c committee rank Φ dom q) q r s C ∨ r.Found s C) (roots : ∀ w, OneChain C (Φ w (4 * s + 5)).root) (clear : Clear Φ dom (wide k c committee rank Φ dom q) r (s + 1) C) (goes : ∀ w ∈ r.up s 5, InTime r w s C → Goes Φ dom w s C)
    (locks : ∀ w ∈ r.voters (s + 1), ∀ X ∈ r.locks (wide k c committee rank Φ dom q) w (s + 1), OneChain C X ∨ ∃ E ∈ q w (s + 1) 1, X ≤ E.block) : (r.outcome (wide k c committee rank Φ dom q)).AllVoteFor (s + 1) C := by
  obtain ⟨qr, hq, ha⟩ := T.reading
  have hb := (TwoProposers.twoProposalsOk V B).1
  obtain ⟨place, hp⟩ := T.rule.order (s + 1)
  have key : ∀ n, ∀ w ∈ r.voters (s + 1), place w = n → C ≤ r.vote (s + 1) w := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    rintro w hw rfl
    have hw5 := T.chain.joined s hw
    have hl : ∀ X ∈ r.locks (wide k c committee rank Φ dom q) w (s + 1), OneChain C X := fun X hX => by
      rcases locks w hw X hX with h | ⟨E, hE, h⟩
      · exact h
      · obtain ⟨x, hx, h1, h2⟩ := T.early_voter hE
        exact T.chain.tree _ _ _ (ih _ (hp w hw E hE x hx h2) x hx rfl) (h.trans h1)
    rcases roots w with h | h
    · exact h.trans (vote_root T.chain qr hb hw)
    have maj : Majority count s (r.view twoProposals w s).resolved (r.view twoProposals w s).all C → InTime r w s C → C ≤ r.vote (s + 1) w := fun h1 h2 =>
      vote_majority T.chain qr hb hw h1 hl (hq ▸ clear) (ha w s C (goes w hw5 h2))
    rcases hC with (hA | hQ) | hF
    · exact maj (T.all_view hA hw5 h) ⟨C, T.chain.stores w _ _ (by omega) (T.there (Or.inl hA) (T.chain.before s 2 5 (by omega) hw5) ((T.chain.climbs w (4 * s + 2) (4 * s + 5) (by omega)).trans h)), le_rfl⟩
    · obtain ⟨H, hH, hpk⟩ := voter_head T.chain hw
      exact (T.quick_reach hQ hw5 h hl (goes w hw5) hH).trans (hb.up _ _ _ _ _ (fun Q hQ => (T.chain.onParent _ _ Q hQ.1).1) hpk)
    · obtain ⟨h1, h2⟩ := T.found_view hF hw5 h
      exact maj h1 h2
  exact fun w hw => key _ w hw rfl

end Turn

/-- A good slot in which all is followed that nodes go by. -/
structure Round (k c : Nat) (committee : Nat → Set V) (rank : B → Nat) (Φ : V → Nat → Limits B) (dom : V → Nat → Set B) (q : Quick V B) (r : Run V B) (s : Nat) : Prop extends
    Turn k c committee rank Φ dom q r s where
  root : ∀ v, ∀ t ≤ 4 * (s + 1) + 2, Carried (wide k c committee rank Φ dom q) q r s (Φ v t).root
  /-- Finality rules out nothing that is on one chain with all that is carried. -/
  clear : ∀ C, (∀ X, Carried (wide k c committee rank Φ dom q) q r s X → OneChain C X) → Clear Φ dom (wide k c committee rank Φ dom q) r (s + 1) C
  goes : ∀ C, (∀ X, Carried (wide k c committee rank Φ dom q) q r s X → OneChain C X) → ∀ w ∈ r.up s 5, InTime r w s C → Goes Φ dom w s C
  free : ∀ v, ∀ t ≤ 4 * (s + 1) + 1, ∀ C ∈ r.has v t, (∀ X, Carried (wide k c committee rank Φ dom q) q r s X → X ≤ C) → C ∈ (Φ v t).stop
  /-- The locks of a proposer, of a voter, and those after the count. -/
  binds : ∀ w ∈ r.up s 4, ∀ X ∈ (wide k c committee rank Φ dom q).binds r w s (r.look w s 4 (4 * s + 4)), Carried (wide k c committee rank Φ dom q) q r s X
  locks : ∀ w ∈ r.up s 5, ∀ X ∈ r.locks (wide k c committee rank Φ dom q) w (s + 1), Carried (wide k c committee rank Φ dom q) q r s X ∨ ∃ E ∈ q w (s + 1) 1, X ≤ E.block
  vetoes : ∀ w ∈ r.awake s, ∀ X ∈ (wide k c committee rank Φ dom q).vetoes r w s, Carried (wide k c committee rank Φ dom q) q r s X ∨ ∃ E ∈ q.all w (s + 1), X ≤ E.block

namespace Round
variable {s : Nat} (T : Round k c committee rank Φ dom q r s)
include T

theorem solid {C} (hC : Carried (wide k c committee rank Φ dom q) q r s C ∨ r.Found s C) : ∀ X, Carried (wide k c committee rank Φ dom q) q r s X → OneChain C X := fun _ hX => hC.elim (fun h => T.carried_one h hX) fun h => T.found_carried h hX

/-- **All votes of the next slot extend it.** -/
theorem next {C} (hC : Carried (wide k c committee rank Φ dom q) q r s C ∨ r.Found s C) : (r.outcome (wide k c committee rank Φ dom q)).AllVoteFor (s + 1) C :=
  have one := T.solid hC
  T.vote hC (fun w => one _ (T.root w _ (by omega))) (T.clear C one) (T.goes C one) fun w hw X hX => (T.locks w (T.chain.joined s hw) X hX).imp_left (one X)

/-- What a node confirms is such a block. -/
theorem confirmed {v C} (hC : r.Confirms (wide k c committee rank Φ dom q) v s C) : Carried (wide k c committee rank Φ dom q) q r s C ∨ r.Found s C := by
  obtain ⟨qr, -, -⟩ := T.reading
  obtain ⟨⟨R, hR, hCR⟩, -⟩ := hC
  exact (output_from qr hR hCR).elim Or.inr fun h => Or.inl (T.down h (T.root v _ (by omega)))

/-- Every awake node confirms what all voted for. -/
theorem confirms {v C} (hC : (r.outcome (wide k c committee rank Φ dom q)).AllVoteFor s C) (hv : v ∈ r.awake s) : r.Confirms (wide k c committee rank Φ dom q) v s C := by
  obtain ⟨qr, hq, -⟩ := T.reading
  have one := T.solid (Or.inl (Or.inl hC))
  refine ⟨in_output T.chain T.counted qr T.good.toOnTime hC (hq ▸ T.clear C one) (one _ (T.root v _ (by omega))) hv, fun X hX => ?_⟩
  rcases T.vetoes v hv X hX with h | ⟨E, hE, h⟩
  · exact one X h
  · obtain ⟨x, hx, h1⟩ := (T.sound (s + 1)).voted v E hE
    exact T.chain.tree _ _ _ (T.next (Or.inl (Or.inl hC)) x hx) (h.trans h1)

/-- **Voters vote for the proposal of a sole leader**, and for nothing beyond it. -/
theorem leader {p : V} {Q : Proposal V B} (ho : r.OnlyLeader s p Q) : ∀ w ∈ r.voters (s + 1), r.vote (s + 1) w = Q.block := by
  have h := T.chain
  have hc := T.counts
  have ht := h.tree
  have hb := (TwoProposers.twoProposalsOk V B).1
  obtain ⟨hlead, honly⟩ := ho
  obtain ⟨hp, hlt, hD, H, hH, hbd⟩ := h.proposes s p Q (hlead ▸ rfl)
  rw [hD] at hH
  obtain ⟨X, hX, h1, h2⟩ := hH
  rw [show forHead Φ dom p s (r.look p s 4 (4 * s + 4)).time = Φ p (4 * s + 4) from forHead_propose] at hX h1 h2
  set S := r.look p s 4 (4 * s + 4)
  have hl : heard S.all ⊆ committee s ∧ FewTwice count committee s S.all := T.looked (show Backed _ (r.seen p s 4) from backed_of le_rfl)
  -- blocks with enough votes at the proposer
  let Has : B → Prop := fun C => Majority count s S.resolved S.all C ∨ Heavy count committee s S C
  have has : ∀ {C}, Carried (wide k c committee rank Φ dom q) q r s C → (Φ p (4 * s + 4)).root ≤ C → Has C := by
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
  have low : ∀ {C}, Carried (wide k c committee rank Φ dom q) q r s C → C ≤ Z := fun hC => (T.carried_one hC (T.root p (4 * s + 4) (by omega))).elim (·.trans hrZ) fun hr => top ⟨has hC hr, hr⟩
  -- the proposer passes the highest of them
  have free : ∀ {v t E}, t ≤ 4 * (s + 1) + 1 → E ∈ r.has v t → Z ≤ E → E ∈ (Φ v t).stop := fun ht hE hZE => T.free _ _ ht _ hE fun X hX => (low hX).trans hZE
  have hZp : Z ∈ r.has p (4 * s + 4) := let ⟨_, _, hY, hCY, _⟩ := single hZ; T.knows.below p _ _ hY.2.1 Z hCY
  have hXZ : X ≤ Z := by
    rcases hX.1 with rfl | hX
    · exact hrZ
    · exact low (T.binds p hp X hX)
  have hZs := free (by omega) hZp le_rfl
  have cr : ∀ E, X < E → E ≤ Z → E ∈ (Φ p (4 * s + 4)).cross := fun E h3 h4 => ⟨(hX.2 (Or.inl rfl)).trans h3.le, Z, hZs, h4⟩
  have hZH := hZ.elim (fun hZ => (walkPasses V B count rank _ _ s S X Z H look_sub hc ht (T.finite p _) hXZ hZ cr h1 h2).2)
    fun hZ => (heavy_passes look_sub hc ht (T.finite p _) hXZ hl.1 hl.2 hZ cr h1 h2).2
  have hHQ : H = Q.parent := hbd.symm
  obtain ⟨place, hplace⟩ := T.rule.order (s + 1)
  suffices key : ∀ n, ∀ w ∈ r.voters (s + 1), place w = n → r.vote (s + 1) w = Q.block from fun w hw => key _ w hw rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rintro w hw rfl
  have hws := h.joined s hw
  obtain ⟨H', ⟨X', hX', h1', h2'⟩, hpk, hea⟩ := h.votes s w hw
  -- who votes early votes for a proposal, and there is only this one
  by_cases he : w ∈ r.early (s + 1)
  · obtain ⟨Q', hQ', hv⟩ := hea he
    rw [hv, honly w hws hQ']
  have hrw : (Φ w (4 * s + 5)).root ≤ Z := low (T.root _ _ (by omega))
  have hZQ : Z ≤ Q.block := (walk_le hZH).trans (hHQ.le.trans hlt.le)
  have hrec : r.received (s + 1) w = {Q} := (honly w hws).antisymm (Set.singleton_subset_iff.2 (T.good.proposal (p, Q) (hlead ▸ rfl) w hws he (hrw.trans hZQ)))
  have hQr : Q ∈ r.received (s + 1) w := hrec ▸ rfl
  have hcov : H ⋖ Q.block := hHQ ▸ T.rule.direct _ _ Q hQr
  have hQw : Q.block ∈ r.has w (4 * s + 5) := (h.onParent _ _ Q hQr).2
  have al : Alike {X | (Φ p (4 * s + 4)).root ≤ X ∧ (Φ w (4 * s + 5)).root ≤ X} S (r.view twoProposals w s) := leader_view h hb T.good hp hD hws he hrec
  have alZ : Alike {E | Z ≤ E} S (r.view twoProposals w s) := ⟨al.1, fun x hx E => ⟨(al.2 x hx E).1, fun hE => (al.2 x hx E).2 ⟨hrZ.trans hE, hrw.trans hE⟩⟩⟩
  rw [show (wide k c committee rank Φ dom q).ballot = twoProposals from rfl] at hX' h1' h2'
  rw [show forHead Φ dom w s (r.view twoProposals w s).time = (Φ w (4 * s + 5)).inside (dom w s) from forHead_vote] at hX' h1' h2'
  have hd := T.domain
  -- from `Z` on, each block with enough votes has a vote, so both may stop there
  have stop : ∀ {E}, Z ≤ E → (∃ x Y, (x, Y) ∈ S.resolved ∧ E ≤ Y ∧ x ∉ votedTwice S.all) → E ∈ (Φ p (4 * s + 4)).stop ∧ E ∈ (Φ w (4 * s + 5)).stop := fun hE ⟨x, Y, hY, hEY, hx⟩ =>
    ⟨free (by omega) (T.knows.below p _ _ hY.2.1 _ hEY) hE, free (by omega) (Walk.sees h T.knows (Or.inr rfl) (((alZ.2 x hx Y).2 (hE.trans hEY)).1 hY) hEY) hE⟩
  have near : ∀ {E : B}, E ≤ Q.block → E ∈ dom w s := fun h3 => hd.proposed w s Q hQr _ h3
  have voted : ∀ {E}, (byScore count rank (Φ p (4 * s + 4)).cross (Φ p (4 * s + 4)).stop s S).counts E → ∃ x Y, (x, Y) ∈ S.resolved ∧ E ≤ Y ∧ x ∉ votedTwice S.all := by
    intro E hE
    by_contra hn
    -- otherwise only those who voted twice count, and they are fewer than the voters
    have e : support S.resolved S.all E = ∅ := Set.eq_empty_iff_forall_notMem.2 fun x ⟨⟨Y, hY, h3⟩, h4⟩ => hn ⟨x, Y, hY, h3, once_iff.2 h4⟩
    have h3 : count s (heard S.all) < 2 * score count s S E := hE
    rw [score_eq hc, e, hc.empty] at h3
    have h4 : votedTwice S.all ⊆ r.others s \ r.voters s := twice_others h fun x X hX => ⟨p, 4, hX⟩
    have h5 := hc.union s (votedTwice S.all) (r.voters s)
    rw [show votedTwice S.all ∩ r.voters s = ∅ from Set.eq_empty_iff_forall_notMem.2 fun x hx => (h4 hx.1).2 hx.2, hc.empty] at h5
    have h6 := hc.mono s (votedTwice S.all ∪ r.voters s) (heard S.all) (Set.union_subset (fun x ⟨X, _, hX, _⟩ => ⟨X, hX⟩) fun x hx =>
      ⟨_, h.keeps s 4 (by omega) p hp 2 (by omega) (T.good.arrive x hx p (h.before s 2 4 (by omega) hp))⟩)
    have h7 := hc.mono s _ _ (h4.trans Set.sdiff_subset)
    have h8 : count s (r.others s) < count s (r.voters s) := T.good.majority
    omega
  have hZs' := stop le_rfl (single hZ)
  have hZd : Z ∈ ((Φ w (4 * s + 5)).inside (dom w s)).stop := ⟨hZs'.2, fun _ => near hZQ⟩
  have in' : ∀ {E}, E ∈ (Φ w (4 * s + 5)).stop → E ∈ dom w s → E ∈ ((Φ w (4 * s + 5)).inside (dom w s)).stop := fun h3 h4 => ⟨h3, fun _ => h4⟩
  obtain ⟨a1, a2⟩ := walkAlong (cross' := ((Φ w (4 * s + 5)).inside (dom w s)).cross) (stop' := ((Φ w (4 * s + 5)).inside (dom w s)).stop) alZ hZs hZd (fun E h3 hE => by
    have hEs := stop h3.le (voted hE)
    exact ⟨fun _ => ⟨hrZ.trans h3.le, E, hEs.1, le_rfl⟩, fun _ h4 => ⟨hrw.trans h3.le, E, in' hEs.2 (near (h4.trans hcov.1.le)), le_rfl⟩, fun _ => hEs.1,
      fun ⟨_, W, ⟨_, h4⟩, h5⟩ => in' hEs.2 (hd.below w s W (h4 ⟨Z, hZs'.2, near hZQ⟩) E h5)⟩) hZH h2
  have hent : Q.block ∈ (wide k c committee rank Φ dom q).enters w s := by
    change Q.block ∈ (forHead Φ dom w s (4 * s + 5)).cross
    rw [show forHead Φ dom w s (4 * s + 5) = (Φ w (4 * s + 5)).inside (dom w s) from forHead_vote]
    exact ⟨hrw.trans hZQ, _, in' (free (by omega) hQw hZQ) (near le_rfl), le_rfl⟩
  -- where the walk of the voter starts
  have hXQ : X' ≤ Q.block := by
    rcases hX'.1 with rfl | hX'
    · exact hrw.trans hZQ
    · rcases T.locks w hws X' (by rw [Run.locks, used_view hws]; exact hX') with h3 | ⟨E, hE, h3⟩
      · exact (low h3).trans hZQ
      · obtain ⟨x, hx, h4, h5⟩ := T.early_voter hE
        exact (h3.trans h4).trans (ih _ (hplace w hw E hE x hx h5) x hx rfl).le
  have cr' : ∀ E, X' < E → E ≤ Z → E ∈ ((Φ w (4 * s + 5)).inside (dom w s)).cross := fun E h3 h4 => ⟨(hX'.2 (Or.inl rfl)).trans h3.le, Z, hZd, h4⟩
  have agree : X' ≤ H → H' = H := by
    intro hXH
    rcases ht _ _ H hXH (walk_le hZH) with h3 | h3
    · have hl' := T.view_looked hws
      have hf := (T.finite w (4 * s + 5)).subset (inside_sub (D := dom w s))
      have h4 := hZ.elim (fun hZ => (walkPasses V B count rank _ _ s _ X' Z H' view_sub hc ht hf h3 ((alZ.majority fun _ h => h).1 hZ) cr' h1' h2').2)
        fun hZ => (heavy_passes view_sub hc ht hf h3 hl'.1 hl'.2 (hZ.alike alZ fun _ h => h) cr' h1' h2').2
      exact ends_unique h4 a1 h2' a2 (fun _ _ => rfl) fun _ _ _ => Iff.rfl
    · exact ends_unique h1' (on_walk ht a1 h3 hXH) h2' a2 (fun _ _ => rfl) fun _ _ _ => Iff.rfl
  rw [show r.open (wide k c committee rank Φ dom q) w s = {Q} from Set.ext fun Q' => ⟨fun h => hrec ▸ h.1, fun h => by obtain rfl : Q' = Q := h; exact ⟨hQr, hent⟩⟩] at hpk
  by_cases hXH : X' ≤ H
  · obtain rfl := agree hXH
    rcases hpk with ⟨Q', hQ', -, h3⟩ | ⟨h3, -⟩
    · rw [h3, Set.mem_singleton_iff.1 hQ']
    · exact absurd hHQ.symm (h3 Q rfl)
  -- the voter holds a lock on the proposal
  obtain rfl : X' = Q.block := by
    have h3 := (ht _ _ _ hXQ hcov.1.le).resolve_left hXH
    exact hXQ.lt_or_eq.resolve_left fun h4 => hcov.2 (lt_of_le_not_ge h3 hXH) h4
  have hQs : Q.block ∈ ((Φ w (4 * s + 5)).inside (dom w s)).stop := in' (free (by omega) hQw hZQ) (near le_rfl)
  have end' : (byScore count rank ((Φ w (4 * s + 5)).inside (dom w s)).cross ((Φ w (4 * s + 5)).inside (dom w s)).stop s (r.view twoProposals w s)).children Q.block = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun E hE => ?_
    have hZE : Z ≤ E := hZQ.trans hE.1.1.le
    have hcE : (byScore count rank (Φ p (4 * s + 4)).cross (Φ p (4 * s + 4)).stop s S).counts E := by
      change count s (heard S.all) < 2 * score count s S E
      rw [alike_all alZ, alZ.score fun _ h => hZE.trans h]
      exact hE.2.2 hQs
    obtain ⟨x, Y, hY, hEY, hx⟩ := voted hcE
    have hQ1 := (stop hZQ ⟨x, Y, hY, hE.1.1.le.trans hEY, hx⟩).1
    refine (h2 ▸ (⟨hcov, ⟨hrZ.trans hZQ, _, hQ1, le_rfl⟩, fun _ => ?_⟩ : Q.block ∈ (byScore count rank (Φ p (4 * s + 4)).cross (Φ p (4 * s + 4)).stop s S).children H) : Q.block ∈ (∅ : Set B))
    have h3 := hc.mono s (votedTwice S.all ∪ support S.resolved S.all E) (votedTwice S.all ∪ support S.resolved S.all Q.block) (Set.union_subset_union_right _ fun x ⟨⟨Y, hY, h3⟩, h4⟩ => ⟨⟨Y, hY, hE.1.1.le.trans h3⟩, h4⟩)
    change count s (heard S.all) < 2 * score count s S Q.block
    change count s (heard S.all) < 2 * score count s S E at hcE
    unfold score at hcE ⊢
    omega
  obtain rfl : Q.block = H' := by
    rcases h1'.cases_head with h3 | ⟨E, hE, -⟩
    · exact h3
    · exact (end' ▸ hE.1 : E ∈ (∅ : Set B)).elim
  rcases hpk with ⟨Q', hQ', h3, -⟩ | ⟨-, h3⟩
  · rw [Set.mem_singleton_iff.1 hQ'] at h3
    exact absurd h3 hlt.ne
  · exact h3
end Round

/-- **The claims, once every settled slot is such a round.** -/
theorem round_later {s C} (hC : Carried (wide k c committee rank Φ dom q) q r s C ∨ r.Found s C) : ∀ s' ≥ s, (∀ i, s ≤ i → i ≤ s' → Round k c committee rank Φ dom q r i) → (r.outcome (wide k c committee rank Φ dom q)).AllVoteFor (s' + 1) C := by
  intro s' h
  induction s', h using Nat.le_induction with
  | base => exact fun T => (T s le_rfl le_rfl).next hC
  | succ n hn ih => exact fun T => (T (n + 1) (by omega) le_rfl).next (Or.inl (Or.inl (ih fun i h1 h2 => T i h1 (by omega))))

theorem round_claims {life g : Nat} (T : ∀ s, (q.outcome (wide k c committee rank Φ dom q) r).Settled life g s → Round k c committee rank Φ dom q r s) :
    (q.outcome (wide k c committee rank Φ dom q) r).Safe life g ∧ q.Safe (q.outcome (wide k c committee rank Φ dom q) r) life g ∧ (q.outcome (wide k c committee rank Φ dom q) r).Live life g := by
  have upto : ∀ {s s'}, (q.outcome (wide k c committee rank Φ dom q) r).Settled life g s → (q.outcome (wide k c committee rank Φ dom q) r).Settled life g s' → ∀ i, s ≤ i → i ≤ s' → Round k c committee rank Φ dom q r i := fun hs hs' i h1 h2 =>
    T i ⟨fun j a b => hs'.1 j a (by omega), hs.2.1.trans h1, hs.2.2.imp id fun h => by omega⟩
  have all : ∀ {s s' C}, (q.outcome (wide k c committee rank Φ dom q) r).Settled life g s → (q.outcome (wide k c committee rank Φ dom q) r).Settled life g s' → s < s' → Carried (wide k c committee rank Φ dom q) q r s C ∨ r.Found s C → (r.outcome (wide k c committee rank Φ dom q)).AllVoteFor s' C := by
    intro s s' C hs hs' h hC
    obtain ⟨n, rfl⟩ : ∃ n, s' = n + 1 := ⟨s' - 1, by omega⟩
    exact round_later hC n (by omega) fun i h1 h2 => upto hs hs' i h1 (by omega)
  have pair : ∀ {s s' C C'}, (q.outcome (wide k c committee rank Φ dom q) r).Settled life g s → (q.outcome (wide k c committee rank Φ dom q) r).Settled life g s' → Carried (wide k c committee rank Φ dom q) q r s C ∨ r.Found s C → Carried (wide k c committee rank Φ dom q) q r s' C' ∨ r.Found s' C' → OneChain C C' := by
    have one : ∀ {s C C'}, (q.outcome (wide k c committee rank Φ dom q) r).Settled life g s → Carried (wide k c committee rank Φ dom q) q r s C ∨ r.Found s C → Carried (wide k c committee rank Φ dom q) q r s C' ∨ r.Found s C' → OneChain C C' := fun hs hC hC' =>
      (T _ hs).toTurn.solid_one (fun w => (T _ hs).solid hC _ ((T _ hs).root w _ (by omega))) hC hC'
    intro s s' C C' hs hs' hC hC'
    rcases Nat.lt_trichotomy s s' with h | rfl | h
    · exact one hs' (Or.inl (Or.inl (all hs hs' h hC))) hC'
    · exact one hs hC hC'
    · exact one hs hC (Or.inl (Or.inl (all hs' hs h hC')))
  have next : ∀ {s C}, (q.outcome (wide k c committee rank Φ dom q) r).Settled life g s → Carried (wide k c committee rank Φ dom q) q r s C ∨ r.Found s C → (∀ s' ≥ s, (q.outcome (wide k c committee rank Φ dom q) r).Settled life g s' → (r.outcome (wide k c committee rank Φ dom q)).AllVoteFor (s' + 1) C) ∧
      ∀ s' > s, (q.outcome (wide k c committee rank Φ dom q) r).Settled life g s' → ∀ w ∈ r.awake s', r.Confirms (wide k c committee rank Φ dom q) w s' C := fun hs hC =>
    ⟨fun s' h hs' => round_later hC s' h (upto hs hs'), fun s' h hs' w hw => (T s' hs').confirms (all hs hs' h hC) hw⟩
  have shown : ∀ {s v C}, q.Shows v s C → Carried (wide k c committee rank Φ dom q) q r s C ∨ r.Found s C := fun ⟨w, hw, h⟩ => Or.inl (Or.inr ⟨_, w, hw, h⟩)
  refine ⟨fun s v C hs hC => ?_, fun s v C hs hC => ?_, fun s p Q hs ho _ s' h1 h2 v hv => ?_⟩
  · have hC := (T s hs).confirmed hC
    exact ⟨(next hs hC).1, (next hs hC).2, fun s' v' C' hs' hC' => pair hs hs' hC ((T s' hs').confirmed hC')⟩
  · have hC := shown hC
    exact ⟨(next hs hC).1, (next hs hC).2, fun s' v' C' hs' hC' => pair hs hs' hC (hC'.elim (T s' hs').confirmed shown)⟩
  · have st : ∀ i, s < i → i ≤ s' → (q.outcome (wide k c committee rank Φ dom q) r).Settled life g i := fun i a b => settled_upTo hs h2 (by omega) b
    have h3 : (r.outcome (wide k c committee rank Φ dom q)).AllVoteFor (s + 1) Q.block := fun w hw => ((T s hs).leader ho w hw).ge
    refine (T s' (st s' h1 le_rfl)).confirms ?_ hv
    rcases Nat.lt_or_ge (s + 1) s' with h4 | h4
    · exact all (st (s + 1) (by omega) (by omega)) (st s' h1 le_rfl) h4 (Or.inl (Or.inl h3))
    · obtain rfl : s' = s + 1 := by omega
      exact h3

/-- **The block of a sole honest proposer is confirmed early** by nodes whose locks are carried. -/
theorem Round.fast {s : Nat} (T : Round k c committee rank Φ dom q r s) {p : V} {Q : Proposal V B} (ho : r.OnlyLeader s p Q) (hon : r.OnTime ((wide k c committee rank Φ dom q)).toCount (s + 1))
    (hq : 3 * count (s + 1) (committee (s + 1)) ≤ 4 * count (s + 1) (r.voters (s + 1) ∩ committee (s + 1))) {v : V} (hv : v ∈ r.awake s) (hv' : v ∈ r.awake (s + 1))
    (held : ∀ M ∈ (Quick.stock (Today.locks count committee k c) Φ (addsUp k c) q twoProposals r v s).all, Carried (wide k c committee rank Φ dom q) q r s M.block) : q.Shows v (s + 1) Q.block := by
  have h := T.chain
  have exact' : ∀ w ∈ r.voters (s + 1), r.vote (s + 1) w = Q.block := T.leader ho
  obtain ⟨x₀, hx₀⟩ := T.counted.someone _ hon
  have low : ∀ {X}, Carried (wide k c committee rank Φ dom q) q r s X → X ≤ Q.block := fun hX => (T.next (Or.inl hX) x₀ hx₀).trans (exact' x₀ hx₀).le
  have hv2 := h.before (s + 1) 2 6 (by omega) hv'
  have hr : (Φ v (4 * (s + 1) + 2)).root ≤ Q.block := low (T.root v _ le_rfl)
  have there : ∀ x ∈ r.voters (s + 1), r.vote (s + 1) x ∈ r.has v (4 * (s + 1) + 2) := fun x hx => hon.blocks x hx v hv2 (hr.trans (exact' x hx).ge)
  have passes : ThreeQuarters count committee (s + 1) (r.look v (s + 1) 2 (4 * (s + 1) + 2)) Q.block := by
    have h2 := Set.ncard_le_ncard (s := r.voters (s + 1) ∩ committee (s + 1)) (t := backers (r.look v (s + 1) 2 (4 * (s + 1) + 2)) Q.block ∩ committee (s + 1))
      (fun x ⟨hx, hc⟩ => ⟨⟨_, ⟨hon.arrive x hx v hv2, there x hx, (h.roots v _).le.trans (hr.trans (exact' x hx).ge)⟩, (exact' x hx).ge⟩, hc⟩) (Set.toFinite _)
    exact hq.trans (Nat.mul_le_mul_left 4 h2)
  refine T.rule.must v s hv hv2 Q.block hr passes (fun M hM => Or.inr (low (held M hM))) fun w hw => ?_
  obtain ⟨x, hx, h2⟩ := (T.sound (s + 1)).voted v w hw
  exact Or.inr (h2.trans (exact' x hx).le)
end

end Consensus.Layers.Optimistic
end

module
public import ConsensusLeanLayers.Check.QuickLive

public section

/-! # Optimistic confirmation through an outage, and that there is always a head

Not part of the design and not measured. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Optimistic

open Chain Finality Framed Relation

section
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V} {way : Way V B} {Φ : V → Nat → Limits B} {dom : V → Nat → Set B} {q : Quick V B} {r : Run V B}

omit [Finite V] in
theorem out_outage {m e} (O : (Quick.outcome q (wider k c committee way Φ dom q) r).Outage k k m e) : (r.outcome (wider k c committee way Φ dom q)).Outage k k m e := ⟨fun i h => (O.before i h).1, O.last, O.short, O.binds, O.stayed⟩

namespace Given
variable (G : Given k c committee way Φ dom q r) [works : way.Works k c committee Φ dom q r]
include G works

theorem laws : (Today.locks (B := B) count committee k c).writes.Covers k k ∧ (Today.locks count committee k c).writes.Fair r (wider k c committee way Φ dom q) k ∧ (Today.locks count committee k c).Keeps r (wider k c committee way Φ dom q) := by
  obtain ⟨qr, -⟩ := G.plain_reads
  obtain ⟨-, -, l3, l4⟩ := Today.locks_laws (V := V) (B := B) chainWorks FastLocks.fastWorks FastLocks.addsUpWithin Paper.slowLocks_ok Paper.slowFair GiveUp.givingUpLowers
    GiveUp.givingUpKeeps count committee k c G.counts
  exact ⟨l3, l4 (wider k c committee way Φ dom q) r rfl G.chain G.few qr⟩

/-- A lock on `C` stays where it is at a vote, if the votes are for `C` too. -/
theorem move_keeps {v s C} (hu : r.Uncontested (wider k c committee way Φ dom q) (s + 1) C) {L : Lock B} (hL : L.block = C) (hR : ∃ i < s, ∃ R, r.result v i = some R ∧ C ≤ R) (hC : (Outcome.AllVoteFor (Run.outcome r (wider k c committee way Φ dom q))) s C) (hs : Spared q r v (s + 1) C) :
    ((Locks.within Φ (Today.locks count committee k c)).moves v s (r.used way.ballot v s) L).block = C := by
  subst hL
  unfold Locks.within Run.used
  refine pull_eq ?_ ((G.laws.2.2 v s _ hu L rfl).1 hR hC).ge
  obtain ⟨i, hi, R, hR, hCR⟩ := hR
  exact G.fitsVote (by omega) (G.result_known hR hCR) hu hs
/-- And at a count, if no optimistic lock of the slot that has begun is against `C`. -/
theorem trim_keeps {v s C} (hu : r.Uncontested (wider k c committee way Φ dom q) (s + 1) C) (hq : ∀ u, ∀ w ∈ q.all u (s + 1), OneChain C w.block) {L : Lock B} (hL : L.block = C) (hR : ∃ i ≤ s, ∃ R, r.result v i = some R ∧ C ≤ R) :
    ((Locks.within Φ (Today.locks count committee k c)).trims v s L).block = C := by
  subst hL
  refine pull_eq ?_ ((G.laws.2.2 v s _ hu L rfl).2 hR).ge
  obtain ⟨i, hi, R, hR, hCR⟩ := hR
  exact G.late v (s + 1) (4 * s + 6) (by omega) (4 * i + 2) (by omega) L.block (G.result_known hR hCR) hu hq

/-- A lock on `C` stays at the writes before a vote and at the vote. -/
theorem after_keep {v s C} (hu : r.Uncontested (wider k c committee way Φ dom q) (s + 1) C) (hR : ∃ i < s, ∃ R, r.result v i = some R ∧ C ≤ R) (hC : (Outcome.AllVoteFor (Run.outcome r (wider k c committee way Φ dom q))) s C) (hs : Spared q r v (s + 1) C) {S : Stock B} {L : Lock B} (hL : L ∈ S.older) (hb : L.block = C) :
    ∃ M ∈ ((Quick.after (Today.locks count committee k c) Φ (Fresh.fast k c way.moved) q way.ballot r) v s S).older, M.block = C ∧ M.last = L.last := by
  classical
  have has : C ∈ r.has v (4 * (s + 1)) := let ⟨i, hi, R, hR, hCR⟩ := hR; G.chain.stores v _ _ (by omega) (G.result_known hR hCR)
  obtain ⟨M, hM, h1, h2⟩ := writes_keep (e := Fresh.fast k c way.moved) (s := s + 1) (ws := q v (s + 1) 1) hL fun w hw => hb ▸ G.earlyFits v s w hw C has hu hs
  change ∃ M ∈ (if v ∈ r.up s 5 then _ else _ : Stock B).older, _
  split
  · exact ⟨_, ⟨M, hM, rfl⟩, G.move_keeps hu (h1.trans hb) hR hC hs, ((Today.today_lowers (k := k) (c := c) (committee := committee) (Φ := Φ)).1 _ _ _ _).2.trans h2⟩
  · exact ⟨M, hM, h1.trans hb, h2⟩
/-- And at the writes after it. -/
theorem late_keep {v s C} (hu : r.Uncontested (wider k c committee way Φ dom q) (s + 1) C) (hq : ∀ u, ∀ w ∈ q.all u (s + 1), OneChain C w.block) (hR : ∃ i < s, ∃ R, r.result v i = some R ∧ C ≤ R) {S : Stock B} {L : Lock B} (hL : L ∈ S.older) (hb : L.block = C) :
    ∃ M ∈ ((q v (s + 1) 2).foldl (Stock.write (Fresh.fast k c way.moved) (s + 1)) S).older, M.block = C ∧ M.last = L.last := by
  have has : C ∈ r.has v (4 * (s + 1)) := let ⟨i, hi, R, hR, hCR⟩ := hR; G.chain.stores v _ _ (by omega) (G.result_known hR hCR)
  obtain ⟨M, hM, h1, h2⟩ := writes_keep (e := Fresh.fast k c way.moved) (s := s + 1) (ws := q v (s + 1) 2) hL fun w hw => hb ▸ G.lateFits v s w hw C has hu hq
  exact ⟨M, hM, h1.trans hb, h2⟩

/-- What the proof about an outage goes by: `C` was fixed in slot `s₀`, early enough, and voters have voted for it until slot `w`. -/
structure Through (_ : Given k c committee way Φ dom q r) (m e s₀ w : Nat) (C : B) : Prop where
  outage : (Quick.outcome q (wider k c committee way Φ dom q) r).Outage k k m e
  early : s₀ + k ≤ m
  solid : ∀ j ≤ s₀, ∀ X, Fixed q r j X → OneChain C X
  votes : ∀ i, s₀ < i → i < w → (Outcome.AllVoteFor (Run.outcome r (wider k c committee way Φ dom q))) i C
  good : ∀ i, e ≤ i → i + 1 < w → (Quick.outcome q (wider k c committee way Φ dom q) r).good i

namespace Through
variable {G} {m e s₀ w : Nat} {C : B} (O : G.Through m e s₀ w C)
include O

/-- No optimistic lock is against `C`. -/
theorem quick {j X} (hj : j < w) (hX : Quickly q j X) : OneChain C X := by
  rcases Nat.lt_or_ge s₀ j with h | h
  · obtain ⟨v, w', hw, h1⟩ := hX
    obtain ⟨x, hx, h2⟩ := (G.sound j).voted v w' hw
    exact G.chain.tree _ _ _ (O.votes j h hj x hx) (h1.trans h2)
  · exact O.solid j h X (Or.inr hX)

/-- One of the last `k` slots was on time. -/
theorem onTime {j} (hj : j + 1 < w) (hs : s₀ < j) : ∃ i, s₀ < i ∧ i ≤ j ∧ j < i + k ∧ r.OnTime (wider k c committee way Φ dom q).toCount i := by
  have h0 := O.outage.short
  have h1 := O.outage.binds
  have h2 := O.early
  rcases Nat.lt_or_ge m j with h | h
  · rcases Nat.lt_or_ge j e with h' | h'
    · exact ⟨m, by omega, h.le, by omega, O.outage.last⟩
    · exact ⟨j, hs, le_rfl, by omega, (O.good j h' hj).1.toOnTime⟩
  · exact ⟨j, hs, le_rfl, by omega, outage_time (out_outage O.outage) h⟩

/-- **No lock is against `C`.** -/
theorem fit : ∀ t < w, ∀ u, ∀ X ∈ (wider k c committee way Φ dom q).holds r u t, OneChain C X := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro ht u X hX
  obtain ⟨L, (hL | hL) | hL, rfl⟩ | ⟨w', hw, rfl⟩ | ⟨hw, -⟩ := hX
  rotate_left
  · obtain ⟨w', hw, h, -⟩ := (stock_own t).2 L hL
    exact O.quick ht ⟨u, w', hw, h⟩
  · rw [stock_new] at hL; exact hL.elim
  · exact O.quick ht ⟨u, w', hw, le_rfl⟩
  · exact absurd (G.few (t + 1) (Nat.zero_le _)) (not_lt.2 hw)
  obtain ⟨-, j, hj, h | ⟨H, N, hN, h1, h2⟩⟩ := held_origin L hL
  · exact O.quick (by omega) h
  refine one_down G.chain.tree (?_ : OneChain C N.block) le_rfl h1
  rcases Nat.lt_or_ge s₀ j with h | h
  · exact (G.laws.2.1 u j H N hN h2).one s₀ C (fun i a b => O.votes i a (by omega)) (O.onTime (by omega) h) fun u' i hi Y hY => ih i (by omega) (by omega) u' Y hY
  · obtain ⟨R, hR, h3⟩ := (Today.today_sound (Φ := Φ)).rests _ _ _ N hN h2
    exact O.solid j h _ (Or.inl ⟨u, R, hR, h3⟩)
theorem uncontested {t} (ht : t ≤ w) : r.Uncontested (wider k c committee way Φ dom q) t C := fun u i hi X hX => O.fit i (by omega) u X hX

/-- **Every lock lies below a vote.** -/
theorem voted : ∀ t < w, ∀ u, ∀ X ∈ (wider k c committee way Φ dom q).holds r u t, r.Voted t X := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  rintro ht u X hX
  have behind : ∀ j ≤ t, Quickly q j X → r.Voted t X := fun j hj ⟨v, w', hw, h1⟩ =>
    let ⟨x, hx, h2⟩ := (G.sound j).voted v w' hw
    Or.inr ⟨j, hj, x, hx, h1.trans h2⟩
  obtain ⟨L, (hL | hL) | hL, rfl⟩ | ⟨w', hw, rfl⟩ | ⟨hw, -⟩ := hX
  rotate_left
  · obtain ⟨w', hw, h, -⟩ := (stock_own t).2 L hL
    exact behind t le_rfl ⟨u, w', hw, h⟩
  · rw [stock_new] at hL; exact hL.elim
  · exact behind t le_rfl ⟨u, w', hw, le_rfl⟩
  · exact absurd (G.few (t + 1) (Nat.zero_le _)) (not_lt.2 hw)
  obtain ⟨-, j, hj, h | ⟨H, N, hN, h1, h2⟩⟩ := held_origin L hL
  · exact behind j hj.le h
  have h9 := O.outage.binds
  have hV : r.Voted j N.block := (G.laws.2.1 u j H N hN h2).voted (by
    rcases Nat.lt_or_ge s₀ j with h | h
    · obtain ⟨i, -, a, b, c⟩ := O.onTime (by omega) h; exact ⟨i, a, b, c⟩
    · exact ⟨j, le_rfl, by omega, outage_time (out_outage O.outage) (by have := O.early; omega)⟩) fun u' i hi Y hY => voted_mono (ih i (by omega) (by omega) u' Y hY) hi
  exact voted_mono (hV.imp (fun h => le_bot_iff.1 (h1.trans h.le)) fun ⟨i, a, x, b, h⟩ => ⟨i, a, x, b, h1.trans h⟩) hj.le

/-- **A lock on `C` stays**, if the results of a node in `k` slots in a row extend `C`. -/
theorem stay (hC : C ≠ ⊥) {n u} (hn : s₀ ≤ n) (hR : Past.Rests (j := n) (fun i _ => r.notes u i) k C) : ∀ t, n < t → t < n + k → t < w → ∃ L ∈ ((Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c way.moved) q way.ballot r) u t).older, L.block = C ∧ n + k ≤ L.last := by
  classical
  have hk := O.outage.binds
  have hres : ∀ t, n < t → ∃ i < t, ∃ R, r.result u i = some R ∧ C ≤ R := fun t ht => ⟨n, ht, hR.2 n le_rfl (by omega)⟩
  have quick : ∀ {t}, t < w → ∀ v, ∀ w' ∈ q.all v t, OneChain C w'.block := fun ht v w' hw => O.quick ht ⟨v, w', hw, le_rfl⟩
  have fits : ∀ {t}, n ≤ t → t + 1 < w → (Φ u (4 * t + 6)).Fits C := fun {t} h1 h2 =>
    let ⟨R, hR', hCR⟩ := hR.2 n le_rfl (by omega)
    G.late u (t + 1) (4 * t + 6) (by omega) (4 * n + 2) (by omega) C (G.result_known hR' hCR) (O.uncontested (by omega)) (quick h2)
  intro t
  induction t with
  | zero => omega
  | succ t ih =>
    intro h1 h2 h3
    rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | rfl
    · obtain ⟨L, hL, hb, hl⟩ := ih h (by omega) (by omega)
      have hu : r.Uncontested (wider k c committee way Φ dom q) (t + 1) C := O.uncontested (by omega)
      obtain ⟨M, hM, hb', hl'⟩ := G.after_keep hu (hres t h) (O.votes t (by omega) (by omega)) (Or.inr (quick h3)) hL hb
      obtain ⟨N, hN, hb'', hl''⟩ := G.late_keep hu (quick h3) (hres t h) hM hb'
      obtain ⟨N', hN', hb₃, hl₃⟩ : ∃ N' ∈ (keptBy way.ballot way.moved k c committee Φ q r u t).older, N'.block = C ∧ N'.last = N.last := by
        unfold keptBy
        split
        · exact ⟨N, hN, hb'', rfl⟩
        · obtain ⟨N', h5, h6, h7⟩ := store_keeps hN (hb'' ▸ fits h.le h3)
          exact ⟨N', h5, h6.trans hb'', h7⟩
      exact ⟨N', ⟨Or.inl (Or.inl hN'), by omega⟩, hb₃, by omega⟩
    · obtain ⟨N, hN, hb, hl⟩ := G.laws.1 n (fun i _ => r.notes u i) (keptBy way.ballot way.moved k c committee Φ q r u n).older C hR
      have fits' : ∀ M ∈ (keptBy way.ballot way.moved k c committee Φ q r u n).all, OneChain C M.block := by
        obtain ⟨k1, k2, k3⟩ := kept_from (k := k) (c := c) (committee := committee) (Φ := Φ) (q := q) (r := r) (v := u) (s := n)
        rintro M ((hM | hM) | hM)
        · obtain ⟨M', hM', h4, -⟩ := k1 M hM
          obtain ⟨M₂, hM₂, h5, -⟩ := count_older M' hM'
          exact one_down G.chain.tree (O.fit n (by omega) u _ (way_stock_holds (Or.inl hM₂))) le_rfl (h4.trans h5)
        · obtain ⟨M', hM', h4, -⟩ := k2 M hM
          obtain ⟨M₂, hM₂, h5, -⟩ := count_recent M' hM'
          exact one_down G.chain.tree (O.fit n (by omega) u _ (way_stock_holds (Or.inr hM₂))) le_rfl (h4.trans h5)
        · obtain ⟨M', hM', h4, -⟩ := k3 M hM
          obtain ⟨w', hw, h5, -⟩ := count_new M' hM'
          exact one_down G.chain.tree (quick h3 u w' hw) le_rfl (h4.trans h5)
      have e := backTo_eq (stays := fun X => ∀ M ∈ (keptBy way.ballot way.moved k c committee Φ q r u n).all, OneChain X M.block) (hb.symm ▸ fits')
      obtain ⟨L, hL, hb', hl'⟩ := put_keeps (e := Fresh.fast k c way.moved) (l := Φ u (4 * n + 6)) (H := {L ∈ Lock.backTo (fun X => ∀ M ∈ (keptBy way.ballot way.moved k c committee Φ q r u n).all, OneChain X M.block) ''
        (Today.locks count committee k c).writes n (fun i _ => r.notes u i) (keptBy way.ballot way.moved k c committee Φ q r u n).older | L.block ≠ ⊥}) ⟨⟨N, hN, rfl⟩, by rw [e, hb]; exact hC⟩ (by rw [e, hb]; exact fits le_rfl h3)
      have h5 : L.last = N.last := hl'
      exact ⟨L, ⟨Or.inr hL, by omega⟩, (hb'.trans e).trans hb, by omega⟩
end Through

/-- After good slots and one on time, every voter is ready: an older lock lies below all votes of the
last slot, and an optimistic one of that slot lies below one of them. -/
theorem ready_last {m v} (before : ∀ i < m, (Quick.outcome q (wider k c committee way Φ dom q) r).good i) (last : r.OnTime (wider k c committee way Φ dom q).toCount m) (hv : v ∈ r.up m 5) :
    r.Ready (wider k c committee way Φ dom q) v m := by
  obtain ⟨x₀, hx₀⟩ := G.counted.someone m last
  have fixed : ∀ j < m, ∀ Y, Fixed q r j Y → ∃ x ∈ r.voters m, Y ≤ r.vote m x := fun j hj Y hY => ⟨x₀, hx₀, G.follow m before j hj Y hY x₀ hx₀⟩
  refine ready_in G.chain last hv fun u t ht X hX => ?_
  rcases way_holds_fixed hX with ⟨j, hj, h⟩ | h | ⟨hw, -⟩
  · exact fixed j (by omega) X h
  · rcases ht.lt_or_eq with ht | rfl
    · exact fixed t ht X (Or.inr h)
    · obtain ⟨u', w', hw, h1⟩ := h
      obtain ⟨x, hx, h2⟩ := (G.sound t).voted u' w' hw
      exact ⟨x, hx, h1.trans h2⟩
  · exact absurd (G.few (t + 1) (Nat.zero_le _)) (not_lt.2 hw)

/-- **All that happens to a block that was confirmed early enough before an outage.** -/
theorem outage_solid {m e s₀ C} (O : (Quick.outcome q (wider k c committee way Φ dom q) r).Outage k k m e) (hs : s₀ + k ≤ m) (hC : Carried (wider k c committee way Φ dom q) q r s₀ C ∨ r.Found s₀ C) :
    (∀ s' > s₀, (∀ i, e ≤ i → i < s' → (Quick.outcome q (wider k c committee way Φ dom q) r).good i) → (Outcome.AllVoteFor (Run.outcome r (wider k c committee way Φ dom q))) s' C) ∧ (∀ w, (∀ i, e ≤ i → i + 1 < w → (Quick.outcome q (wider k c committee way Φ dom q) r).good i) → G.Through m e s₀ w C) ∧
      ∀ u, (∀ i, m < i + k → i ≤ m → u ∈ r.awake i) → ∀ s', m ≤ s' → s' < e → ∀ E, r.Confirms (wider k c committee way Φ dom q) u s' E → OneChain C E := by
  classical
  have h := G.chain
  obtain ⟨qr, hq⟩ := G.plain_reads
  have h0 := O.short
  have h9 := O.binds
  have gd : ∀ i ≤ s₀, (Quick.outcome q (wider k c committee way Φ dom q) r).good i := fun i hi => O.before i (by omega)
  have T := G.slot gd
  have hS : T.Solid C := hC
  have early : ∀ i, s₀ < i → i ≤ m → (Outcome.AllVoteFor (Run.outcome r (wider k c committee way Φ dom q))) i C := fun i h1 h2 => by
    obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
    exact G.later gd hS n (by omega) fun i hi => O.before i (by omega)
  have solid : ∀ j ≤ s₀, ∀ X, Fixed q r j X → OneChain C X := fun j hj X hX => by
    rcases hj.lt_or_eq with hj | rfl
    · exact T.solid_one hS (Or.inl (Or.inl (T.before j hj X hX)))
    · exact T.solid_one hS (T.fixed_solid hX)
  have thr : ∀ w, (∀ i, s₀ < i → i < w → (Outcome.AllVoteFor (Run.outcome r (wider k c committee way Φ dom q))) i C) → (∀ i, e ≤ i → i + 1 < w → (Quick.outcome q (wider k c committee way Φ dom q) r).good i) → G.Through m e s₀ w C := fun w h1 h2 => ⟨O, hs, solid, h1, h2⟩
  have hbot : C = ⊥ → ∀ {X : B}, C ≤ X := fun e _ => e.le.trans bot_le
  -- what holds the nodes that were awake before the outage
  have armed : ∀ u t, (∀ i, m < i + k → i ≤ m → u ∈ r.awake i) → m < t → t < e → Spared q r u (t + 1) C → (∀ i, s₀ < i → i ≤ t → (Outcome.AllVoteFor (Run.outcome r (wider k c committee way Φ dom q))) i C) →
      C ≤ (Φ u (4 * (t + 1))).root ∨ (∃ L ∈ ((Quick.after (Today.locks count committee k c) Φ (Fresh.fast k c way.moved) q way.ballot r) u t ((Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c way.moved) q way.ballot r) u t)).older, L.block = C) ∧ ∃ i < t, ∃ R, r.result u i = some R ∧ C ≤ R := by
    intro u t hu h1 h2 hsp hall
    by_cases hC0 : C = ⊥
    · exact Or.inl (hbot hC0)
    have Th := thr (t + 1) (fun i a b => hall i a (by omega)) fun i a b => by omega
    by_cases low : C ≤ (Φ u (4 * (t + 1))).root
    · exact Or.inl low
    have res : Past.Rests (j := m) (fun i _ => r.notes u i) k C := ⟨by omega, fun i a b => by
      have hun : r.Uncontested (wider k c committee way Φ dom q) (i + 1) C := Th.uncontested (by omega)
      exact (in_result h G.counted qr (outage_time (out_outage O) a) (early i (by omega) a) (hq ▸ hun) (root_one h qr hun u) (hu i b a)).resolve_right
        fun h1 => low (h1.le.trans (h.climbs u _ _ (by omega)))⟩
    obtain ⟨L, hL, hb', hl⟩ := Th.stay hC0 (by omega) res t h1 (by omega) (Nat.lt_succ_self t)
    have hR : ∃ i < t, ∃ R, r.result u i = some R ∧ C ≤ R := ⟨m, h1, res.2 m le_rfl (by omega)⟩
    obtain ⟨M, hM, h9, -⟩ := G.after_keep (Th.uncontested le_rfl) hR (hall t (by omega) le_rfl) hsp hL hb'
    exact Or.inr ⟨⟨M, hM, h9⟩, hR⟩
  have all : ∀ s' > s₀, (∀ i, e ≤ i → i < s' → (Quick.outcome q (wider k c committee way Φ dom q) r).good i) → (Outcome.AllVoteFor (Run.outcome r (wider k c committee way Φ dom q))) s' C := by
    intro s' hs' hg
    induction s' using Nat.strong_induction_on with
    | _ s' ih =>
    rcases Nat.lt_or_ge m s' with hm | hm
    swap; · exact early s' hs' hm
    obtain ⟨t, rfl⟩ : ∃ t, s' = t + 1 := ⟨s' - 1, by omega⟩
    have ih' : ∀ i, s₀ < i → i ≤ t → (Outcome.AllVoteFor (Run.outcome r (wider k c committee way Φ dom q))) i C := fun i h1 h2 => ih i (by omega) h1 fun i' a b => hg i' a (by omega)
    have Th := thr (t + 1) (fun i a b => ih' i a (by omega)) fun i a b => hg i a (by omega)
    obtain ⟨place, hp⟩ := G.rule.order (t + 1)
    suffices key : ∀ n, ∀ w ∈ r.voters (t + 1), place w = n → C ≤ r.vote (t + 1) w from fun w hw => key _ w hw rfl
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
    rintro w hw rfl
    have hl : ∀ X ∈ r.locks (wider k c committee way Φ dom q) w (t + 1), OneChain C X := fun X hX => by
      rcases way_binds_from hX with ⟨Y, hY, h1⟩ | ⟨-, E, hE, h1⟩
      · exact one_down h.tree (Th.fit t (Nat.lt_succ_self t) w Y hY) le_rfl h1
      · obtain ⟨x, hx, h2, h3⟩ := G.early_voter hE
        exact h.tree _ _ _ (ihn _ (hp w hw E hE x hx h3) x hx rfl) (h1.trans h2)
    rcases Nat.lt_or_ge e (t + 1) with he | he
    · have hgt := hg t (by omega) (Nat.lt_succ_self t)
      exact G.in_vote hgt.1.toOnTime (ih' t (by omega) le_rfl) (Th.uncontested le_rfl) hw
        (ready_voted h G.counted hgt.1 (h.joined t hw) fun u i hi X hX => voted_mono (Th.voted i (by omega) u X hX) hi) hl
    rcases Nat.lt_or_ge m t with hmt | hmt
    swap
    · -- slot `m + 1`: the votes of slot `m` have arrived, and so it needs no lock
      obtain rfl : t = m := by omega
      exact G.in_vote O.last (ih' t (by omega) le_rfl) (Th.uncontested le_rfl) hw (G.ready_last O.before O.last (h.joined t hw)) hl
    · rcases armed w t (O.stayed (t + 1) (by omega) he w hw) hmt (by omega) (Or.inl hw) ih' with low | ⟨⟨L, hL, hLC⟩, -⟩
      · exact (low.trans (h.climbs w _ _ (by omega))).trans (G.vote_root hw)
      · have hup : w ∈ r.up t 5 := h.joined t hw
        have hL : L ∈ (if w ∈ r.up t 5 then _ else _ : Stock B).older := hL
        rw [ite_eq_left hup] at hL
        refine hLC.ge.trans (G.vote_locks hw ⟨L, Or.inl (Or.inl ?_), rfl⟩)
        rw [ite_eq_left (show (r.used (wider k c committee way Φ dom q).ballot w t).time = 4 * t + 5 from rfl)]
        exact hL
  refine ⟨all, fun w hg => thr w (fun i a b => all i a fun i' a' b' => hg i' a' (by omega)) hg, fun u hu s' h1 h2 E ⟨⟨R, hR, hER⟩, hE⟩ => ?_⟩
  have hall : ∀ i, s₀ < i → i ≤ s' + 1 → (Outcome.AllVoteFor (Run.outcome r (wider k c committee way Φ dom q))) i C := fun i a b => all i a fun i' a' b' => by omega
  have hq : ∀ v, ∀ x ∈ q.all v (s' + 1), OneChain C x.block := fun v x hx =>
    let ⟨y, hy, h3⟩ := (G.sound (s' + 1)).voted v x hx
    h.tree _ _ _ (hall (s' + 1) (by omega) le_rfl y hy) h3
  have Th := thr (s' + 1) (fun i a b => hall i a (by omega)) fun i a b => by omega
  rcases h1.lt_or_eq with h1 | rfl
  swap
  · -- slot `m`: the node counts its votes
    exact h.tree _ _ R (output_has h G.counted qr O.last (hall m (by omega) (by omega)) (Th.uncontested le_rfl) hR) hER
  rcases armed u s' hu h1 h2 (Or.inr hq) fun i a b => hall i a (by omega) with low | ⟨⟨L, hL, hLC⟩, hS⟩
  · exact h.tree _ _ R ((low.trans (h.climbs u _ _ (by omega))).trans (output_root qr hR)) hER
  obtain ⟨M, hM, h3, -⟩ := G.late_keep (Th.uncontested le_rfl) hq hS hL hLC
  obtain ⟨i, hi, S⟩ := hS
  have hCX := (G.trim_keeps (Th.uncontested le_rfl) hq h3 ⟨i, hi.le, S⟩).ge
  exact (hE _ ⟨_, Or.inl (Or.inl ⟨M, hM, rfl⟩), rfl⟩).elim (fun h1 => h.tree _ _ _ hCX h1) fun h1 => Or.inl (hCX.trans h1)

theorem outage {m e v s₀ C} (O : (Quick.outcome q (wider k c committee way Φ dom q) r).Outage k k m e) (hs : s₀ + k ≤ m) (hC : r.Confirms (wider k c committee way Φ dom q) v s₀ C) :
    (∀ s' > s₀, (∀ i, e ≤ i → i < s' → (Quick.outcome q (wider k c committee way Φ dom q) r).good i) → (r.outcome (wider k c committee way Φ dom q)).AllVoteFor s' C) ∧ (∀ w, (∀ i, e ≤ i → i + 1 < w → (Quick.outcome q (wider k c committee way Φ dom q) r).good i) → G.Through m e s₀ w C) ∧
      ∀ u, (∀ i, m < i + k → i ≤ m → u ∈ r.awake i) → ∀ s', m ≤ s' → s' < e → ∀ E, r.Confirms (wider k c committee way Φ dom q) u s' E → OneChain C E :=
  G.outage_solid O hs ((G.slot fun i hi => O.before i (by have := O.short; omega)).confirmed hC)

theorem survives : (Quick.outcome q (wider k c committee way Φ dom q) r).Survives k k ∧ q.Survives (Quick.outcome q (wider k c committee way Φ dom q) r) k k := by
  have h := G.chain
  obtain ⟨qr, hq⟩ := G.plain_reads
  constructor
  · intro m e v s C O hs hC
    obtain ⟨all, thr, armed⟩ := G.outage O hs hC
    have h0 := O.short
    refine ⟨fun s' hs' hg => all _ (by omega) fun i h1 h2 => hg i h1 (by omega), fun s' hs' hg w hw => ?_, armed⟩
    · have Th := thr (s' + 1) fun i h1 h2 => hg i h1 (by omega)
      have hu : r.Uncontested (wider k c committee way Φ dom q) (s' + 1) C := Th.uncontested le_rfl
      refine ⟨in_output h G.counted qr (hg s' hs' le_rfl).1.toOnTime (all s' (by omega) fun i h1 h2 => hg i h1 h2.le) (hq ▸ hu) (root_one h qr hu w) hw, fun X hX => ?_⟩
      rcases way_vetoes_from hX with ⟨Y, hY, h1⟩ | ⟨E, hE, h1⟩
      · exact one_down h.tree (Th.fit s' (Nat.lt_succ_self s') w Y hY) le_rfl h1
      · obtain ⟨x, hx, h2⟩ := (G.sound (s' + 1)).voted w E hE
        exact h.tree _ _ _ (all (s' + 1) (by omega) (fun i a b => hg i a (by omega)) x hx) (h1.trans h2)
  · rintro m e v s C O hs hC s' hs' hg w E ⟨L, hL, hEL⟩
    obtain ⟨all, -⟩ := G.outage O hs hC
    obtain ⟨x, hx, h2⟩ := (G.sound s').voted w L hL
    exact h.tree _ _ _ (all s' hs' hg x hx) (hEL.trans h2)
end Given
end

end Consensus.Layers.Optimistic
end

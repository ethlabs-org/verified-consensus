module
public import ConsensusLeanTest.Layers.Check.EpbsShown

public section

/-! # Nodes at any moment: their record, their locks and their head

Not part of the design and not measured. `Optimistic/Moments` says what a run has to say about nodes
at a moment. Here is that this gives what the proofs about the output use of them (`Seen`), if the
heads are `Led`: a head goes at least as far as each live lock that may stay where it is, and
extends what enough votes are for. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Optimistic

open Chain Finality Framed Relation

variable {V B T : Type} [Finite V] [PartialOrder B] [OrderBot B] [Preorder T] {k c : Nat} {committee : Nat → Set V} {way : Way V B} {dom : V → Nat → Set B} {q : Quick V B} {r : Run V B}
  {M : Moments V B T} {f : Record V B} {justified : B → Option (Nat × B)} {K : V → Nat → Known B} {honest : Set V} {head : V → T → B}

namespace Moments

/-! ## What a node has written -/

omit [Finite V] [PartialOrder B] [OrderBot B] [Preorder T] in
theorem take_pre {A : Type} {l : List A} {a b : Nat} (h : a ≤ b) : l.take a <+: l.take b := by
  have e : l.take a = (l.take b).take a := by rw [List.take_take, Nat.min_eq_left h]
  rw [e]
  exact List.take_prefix _ _

omit [Finite V] [Preorder T] in
theorem writes_pre (v : V) (m : T) : M.writes q v m <+: q.all v (M.time m / 4) := by
  unfold writes Quick.all
  dsimp only
  split
  · exact (List.prefix_append_right_inj _).2 (List.take_prefix _ _)
  · exact (List.take_prefix _ _).trans (List.prefix_append _ _)

/-- Its writes in the first 2 delays of a slot. Later they are in the record of the slot. -/
@[expose] noncomputable def now (M : Moments V B T) (q : Quick V B) (v : V) (m : T) : List (Write V B) := if M.time m % 4 < 2 then M.writes q v m else []

/-- By moment `m` node `v` has written `w` in slot `s`. -/
@[expose] def early (M : Moments V B T) (q : Quick V B) (v : V) (m : T) (s : Nat) (w : Write V B) : Prop := w ∈ q.all v s ∧ (4 * s + 2 ≤ M.time m ∨ s = M.time m / 4 ∧ w ∈ M.writes q v m)

omit [Finite V] [Preorder T] in
theorem now_mem (start : ∀ v, q.all v 0 = []) {v : V} {m : T} {w : Write V B} (hw : w ∈ now M q v m) : slotAt (M.time m) + 1 = M.time m / 4 ∧ w ∈ M.writes q v m ∧ w ∈ q.all v (slotAt (M.time m) + 1) := by
  unfold now at hw
  split at hw
  swap; · exact (List.not_mem_nil hw).elim
  have h := (writes_pre v m).subset hw
  have e : slotAt (M.time m) + 1 = M.time m / 4 := by
    rcases Nat.eq_zero_or_pos (M.time m / 4) with h0 | h0
    · rw [h0, start] at h; exact (List.not_mem_nil h).elim
    · unfold slotAt; omega
  exact ⟨e, hw, e ▸ h⟩
omit [Finite V] [Preorder T] in
theorem now_early (start : ∀ v, q.all v 0 = []) {v : V} {m : T} {w : Write V B} (hw : w ∈ now M q v m) : early M q v m (slotAt (M.time m) + 1) w :=
  have ⟨e, h1, h2⟩ := now_mem start hw
  ⟨h2, Or.inr ⟨e, h1⟩⟩
omit [Finite V] [Preorder T] in
theorem now_nil (start : ∀ v, q.all v 0 = []) {v : V} {m : T} (h : M.time m / 4 = 0 ∨ 2 ≤ M.time m % 4) : now M q v m = [] := by
  unfold now
  split
  · have := writes_pre (M := M) (q := q) v m
    rw [h.resolve_right (by omega), start] at this
    exact List.prefix_nil.1 this
  · rfl
omit [Finite V] [Preorder T] in
theorem now_pre (start : ∀ v, q.all v 0 = []) (v : V) (m : T) : now M q v m <+: q.all v (slotAt (M.time m) + 1) := by
  by_cases h : M.time m / 4 = 0 ∨ 2 ≤ M.time m % 4
  · rw [now_nil start h]; exact List.nil_prefix
  · have e : slotAt (M.time m) + 1 = M.time m / 4 := by unfold slotAt; omega
    unfold now
    rw [ite_eq_left (show M.time m % 4 < 2 by omega), e]
    exact writes_pre v m

section
variable (F : M.Fit q r f justified K)
include F

omit [Finite V] in
theorem writes_mono {v : V} {m m' : T} (h : m ≤ m') (e : M.time m / 4 = M.time m' / 4) : M.writes q v m <+: M.writes q v m' := by
  obtain ⟨h1, h2⟩ := F.goes v m m' h e
  unfold writes
  dsimp only
  rw [e]
  by_cases a : M.voted v m
  · rw [ite_eq_left a, ite_eq_left (h1 a)]
    exact (List.prefix_append_right_inj _).2 (take_pre (h2 ⟨fun _ => h1 a, fun _ => a⟩))
  · rw [ite_eq_right a]
    split
    · exact (List.take_prefix _ _).trans (List.prefix_append _ _)
    · next b => exact take_pre (h2 ⟨fun h => absurd h a, fun h => absurd h b⟩)
omit [Finite V] in
theorem now_mono (start : ∀ v, q.all v 0 = []) {v : V} {m m' : T} (h : m ≤ m') (e : slotAt (M.time m) = slotAt (M.time m')) : now M q v m <+: now M q v m' := by
  have ht := F.order h
  by_cases h0 : M.time m / 4 = 0 ∨ 2 ≤ M.time m % 4
  · rw [now_nil start h0]; exact List.nil_prefix
  · have a : M.time m / 4 = M.time m' / 4 ∧ M.time m' % 4 < 2 := by unfold slotAt at e; omega
    unfold now
    rw [ite_eq_left (show M.time m % 4 < 2 by omega), ite_eq_left a.2]
    exact writes_mono F h a.1
omit [Finite V] in
theorem early_mono {v : V} {m m' : T} {s : Nat} {w : Write V B} (h : m ≤ m') (hw : early M q v m s w) : early M q v m' s w := by
  have ht := F.order h
  refine ⟨hw.1, hw.2.elim (fun h => Or.inl (by omega)) fun ⟨h1, h2⟩ => ?_⟩
  by_cases e : M.time m / 4 = M.time m' / 4
  · exact Or.inr ⟨h1.trans e, (writes_mono F h e).subset h2⟩
  · exact Or.inl (by omega)
end

/-! ## Its record -/

section
variable {lo : Nat} (F : M.Fit q r f justified K) (G : Given k c committee way (lim f K) dom q r lo) (N : Notes q r) [works : way.Works k c committee (lim f K) dom q r]

omit [Finite V] in
theorem nothing (G : q.Rule (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) count committee way.ballot r) (v : V) : q.all v 0 = [] := by
  unfold Quick.all
  rw [G.start, G.start]
  rfl

omit [Finite V] [Preorder T] in
theorem record_eq (start : ∀ v, q.all v 0 = []) (v : V) (m : T) : M.record q r (level k c committee way (lim f K) dom q) v m = renews (r.has v (4 * (slotAt (M.time m) + 1) + 2)) (now M q v m) (r.record (level k c committee way (lim f K) dom q) v (slotAt (M.time m)) (q.renews r)) := by
  by_cases h : M.time m / 4 = 0 ∨ 2 ≤ M.time m % 4
  · rw [now_nil start h]
    unfold record
    dsimp only
    split
    · have := writes_pre (M := M) (q := q) v m
      rw [h.resolve_right (by omega), start] at this
      rw [List.prefix_nil.1 this]
      rfl
    · rfl
  · have e : slotAt (M.time m) + 1 = M.time m / 4 := by unfold slotAt; omega
    unfold record now
    dsimp only
    rw [ite_eq_left (show M.time m % 4 < 2 by omega), ite_eq_left (show M.time m % 4 < 2 by omega), e]
    rfl

include G N works

theorem rec_has (v : V) (s : Nat) : (r.record (level k c committee way (lim f K) dom q) v s (q.renews r)) ∈ r.has v (4 * (s + 1) + 2) := G.chain.stores v _ _ (by omega) (rec_mem G N v s)
theorem all_ok {v : V} {s : Nat} {C : B} {ws : List (Write V B)} (hs : ws ⊆ q.all v (s + 1)) (one : ∀ w ∈ ws, OneChain C w.block) : ∀ w ∈ ws, w.limits.root ≤ w.block ∧ OneChain C w.block :=
  fun w hw => ⟨(quick_allowed G.rule w (hs hw)).1, one w hw⟩

include F

theorem root_up {v : V} {m : T} {C : B} {t : Nat} (h : (M.known v m).root ≤ C) (ht : t ≤ M.time m) : (lim f K v t).root ≤ C :=
  ((G.chain.climbs v t _ ht).trans (F.knows v m).climbs.1).trans h

/-- What is in the record after a count stays in it, if nothing that the node confirms from then on is against it. -/
theorem carry {v : V} {m : T} {C : B} {n : Nat} (hn : n ≤ slotAt (M.time m)) (h : C ≤ (r.record (level k c committee way (lim f K) dom q) v n (q.renews r))) (hr : (M.known v m).root ≤ C) (quick : ∀ s w, early M q v m s w → n < s → OneChain C w.block)
    (counts : ∀ s R, n ≤ s → 4 * s + 6 ≤ M.time m → r.Confirms (wider k c committee way (lim f K) dom q) v s R → OneChain C R) : C ≤ M.record q r (level k c committee way (lim f K) dom q) v m := by
  have start := nothing G.rule
  rw [record_eq start]
  refine renews_keeps (rec_has G N v _) (fun w hw => notes_blocks G N w ((now_pre start v m).subset hw)) ?_ (all_ok G N (now_pre start v m).subset fun w hw => quick _ w (now_early start hw) (by omega))
  refine rec_stays G N h _ hn (fun h' => root_up F G N hr (by unfold slotAt at h' ⊢; omega)) fun s a b => ⟨fun R hR => counts s R a (by unfold slotAt at b; omega) hR, fun w hw => quick (s + 1) w ⟨hw, Or.inl (by unfold slotAt at b; omega)⟩ (by omega)⟩

theorem record_keep {v : V} {C : B} {m₀ m : T} (h : m₀ ≤ m) (hC : C ≤ M.record q r (level k c committee way (lim f K) dom q) v m₀) (hr : (M.known v m).root ≤ C) (quick : ∀ s w, early M q v m s w → M.time m₀ ≤ 4 * s + 1 → OneChain C w.block)
    (counts : ∀ s R, M.time m₀ ≤ 4 * s + 6 → 4 * s + 6 ≤ M.time m → r.Confirms (wider k c committee way (lim f K) dom q) v s R → OneChain C R) : C ≤ M.record q r (level k c committee way (lim f K) dom q) v m := by
  have start := nothing G.rule
  have ht := F.order h
  rw [record_eq start] at hC
  have hj : slotAt (M.time m₀) ≤ slotAt (M.time m) := by unfold slotAt; omega
  rcases hj.lt_or_eq with hj | hj
  · obtain ⟨l, hl⟩ := now_pre (M := M) start v m₀
    have hq : ∀ w ∈ q.all v (slotAt (M.time m₀) + 1), OneChain C w.block := fun w hw => quick _ w ⟨hw, Or.inl (by unfold slotAt at hj ⊢; omega)⟩ (by unfold slotAt; omega)
    have h1 : C ≤ q.renews r v (slotAt (M.time m₀) + 1) 2 (r.record (level k c committee way (lim f K) dom q) v (slotAt (M.time m₀)) (q.renews r)) := by
      change C ≤ renews (r.has v (4 * (slotAt (M.time m₀) + 1) + 2)) (q.all v (slotAt (M.time m₀) + 1)) _
      have hsub : ∀ w ∈ l, w ∈ q.all v (slotAt (M.time m₀) + 1) := fun w hw => hl ▸ List.mem_append_right _ hw
      rw [← hl]
      unfold renews
      rw [List.foldl_append]
      exact renews_keeps (ws := l) (renews_mem (rec_has G N v _) fun w hw => notes_blocks G N w ((now_pre start v m₀).subset hw)) (fun w hw => notes_blocks G N w (hsub w hw)) hC (all_ok G N hsub fun w hw => hq w (hsub w hw))
    exact carry F G N hj (rec_next G N h1 (root_up F G N hr (by unfold slotAt at hj ⊢; omega)) fun R hR => counts _ R (by unfold slotAt; omega) (by unfold slotAt at hj ⊢; omega) hR) hr
      (fun s w hw h1 => quick s w hw (by unfold slotAt at h1; omega)) fun s R h1 h2 hR => counts s R (by unfold slotAt at h1; omega) h2 hR
  · obtain ⟨l, hl⟩ := now_mono F start (v := v) h hj
    have hsub : ∀ w ∈ l, w ∈ now M q v m := fun w hw => hl ▸ List.mem_append_right _ hw
    rw [record_eq start, ← hl, ← hj]
    unfold renews
    rw [List.foldl_append]
    exact renews_keeps (ws := l) (renews_mem (rec_has G N v _) fun w hw => notes_blocks G N w ((now_pre start v m₀).subset hw)) (fun w hw => notes_blocks G N w (hj ▸ (now_pre start v m).subset (hsub w hw))) hC
      (all_ok G N (fun w hw => hj ▸ (now_pre start v m).subset (hsub w hw)) fun w hw => quick _ w (now_early start (hsub w hw)) (by unfold slotAt; omega))

theorem record_writes {v : V} {C : B} {m : T} {s : Nat} {w₀ : Write V B} (hw₀ : early M q v m s w₀) (hC : C ≤ w₀.block) (hr : (M.known v m).root ≤ C) (quick : ∀ s' w, early M q v m s' w → s ≤ s' → OneChain C w.block)
    (counts : ∀ s' R, s ≤ s' + 1 → 4 * s' + 6 ≤ M.time m → r.Confirms (wider k c committee way (lim f K) dom q) v s' R → OneChain C R) : C ≤ M.record q r (level k c committee way (lim f K) dom q) v m := by
  have start := nothing G.rule
  obtain ⟨h1, h2⟩ := id hw₀
  obtain ⟨n, rfl⟩ := G.start ⟨v, w₀, h1, hC⟩
  by_cases h3 : 4 * (n + 1) + 2 ≤ M.time m
  · refine carry F G N (n := n + 1) (by unfold slotAt; omega) (rec_next G N ?_ (root_up F G N hr (by omega)) fun R hR => counts n R le_rfl (by omega) hR) hr (fun s w hw h => quick s w hw h.le) fun s R h h4 hR => counts s R (by omega) h4 hR
    exact renews_gets hC (ws := q.all v (n + 1)) (rec_has G N v n) (notes_blocks G N) h1 (all_ok G N (fun _ h => h) fun w hw => quick _ w ⟨hw, Or.inl h3⟩ le_rfl)
  · obtain ⟨e, h2⟩ := h2.resolve_left h3
    have e' : slotAt (M.time m) = n := by unfold slotAt; omega
    have hw : w₀ ∈ now M q v m := by unfold now; rw [ite_eq_left (by omega)]; exact h2
    rw [record_eq start]
    exact renews_gets hC (rec_has G N v _) (fun w hw => notes_blocks G N w ((now_pre start v m).subset hw)) hw (all_ok G N (now_pre start v m).subset fun w hw => quick _ w (now_early start hw) (by omega))

theorem record_counts {v : V} {C : B} {m : T} {s : Nat} (hC : r.Confirms (wider k c committee way (lim f K) dom q) v s C) (hs : 4 * s + 6 ≤ M.time m) (hr : (M.known v m).root ≤ C) (quick : ∀ s' w, early M q v m s' w → s < s' → OneChain C w.block)
    (counts : ∀ s' R, s < s' → 4 * s' + 6 ≤ M.time m → r.Confirms (wider k c committee way (lim f K) dom q) v s' R → OneChain C R) : C ≤ (M.known v m).root ∨ C ≤ M.record q r (level k c committee way (lim f K) dom q) v m := by
  rcases count_rec G N hC with h | h
  · exact Or.inl ((h.trans (G.chain.climbs v _ _ hs)).trans (F.knows v m).climbs.1)
  · exact Or.inr (carry F G N (by unfold slotAt; omega) h hr (fun s' w hw h => quick s' w hw (by omega)) fun s' R h => counts s' R (by omega))

theorem record_source (v : V) (m : T) : M.record q r (level k c committee way (lim f K) dom q) v m = ⊥ ∨ (∃ s, 4 * s + 6 ≤ M.time m ∧ r.Confirms (wider k c committee way (lim f K) dom q) v s (M.record q r (level k c committee way (lim f K) dom q) v m)) ∨ ∃ s w, early M q v m s w ∧ M.record q r (level k c committee way (lim f K) dom q) v m = w.block := by
  have start := nothing G.rule
  rw [record_eq start]
  rcases renews_from (has := r.has v (4 * (slotAt (M.time m) + 1) + 2)) (ws := now M q v m) (E := (r.record (level k c committee way (lim f K) dom q) v (slotAt (M.time m)) (q.renews r))) with e | ⟨w, hw, e⟩
  · rw [e]
    refine (rec_from G N v (slotAt (M.time m))).imp id (Or.imp (fun ⟨j, hj, h⟩ => ⟨j, by unfold slotAt at hj; omega, h⟩) fun ⟨j, hj, w, hw, h⟩ => ⟨j, w, ⟨hw, Or.inl ?_⟩, h⟩)
    obtain ⟨n, rfl⟩ := G.start ⟨v, w, hw, le_rfl⟩
    unfold slotAt at hj; omega
  · exact Or.inr (Or.inr ⟨_, w, now_early start hw, e⟩)

theorem record_mem (v : V) (m : T) : M.record q r (level k c committee way (lim f K) dom q) v m ∈ (M.known v m).chains := by
  have start := nothing G.rule
  rw [record_eq start]
  rcases renews_from (has := r.has v (4 * (slotAt (M.time m) + 1) + 2)) (ws := now M q v m) (E := (r.record (level k c committee way (lim f K) dom q) v (slotAt (M.time m)) (q.renews r))) with e | ⟨w, hw, e⟩ <;> rw [e]
  · refine (F.knows v m).blocks.1 ?_
    rcases Nat.lt_or_ge (M.time m) 2 with h | h
    · rw [show slotAt (M.time m) = 0 by unfold slotAt; omega]
      exact N.genesis v _
    · exact G.chain.stores v _ _ (by unfold slotAt; omega) (rec_mem G N v _)
  · exact F.wrote v m w (now_mem start hw).2.1
end

/-! ## Its live locks -/

section
omit [Finite V] in
theorem addsUp_now {j n : Nat} {H : Set (Lock B)} (hH : ∀ L ∈ H, j ≤ L.last ∧ L.last ≤ n) : j ≤ addsUp k c j H := by
  unfold addsUp
  dsimp only
  refine le_min (by omega) ?_
  split
  · next hE =>
    obtain ⟨e, L, hL, h1, rfl⟩ := id hE
    have := le_csSup (s := {e | ∃ L ∈ H, L.kind = "fast" ∧ e = L.last}) ⟨n, by rintro _ ⟨L, hL, -, rfl⟩; exact (hH L hL).2⟩ ⟨L, hL, h1, rfl⟩
    have := (hH L hL).1
    omega
  · omega

omit [Finite V] in
/-- Through the writes of slot `n` all locks last until this slot. -/
theorem writes_in {b : Bool} {n : Nat} : ∀ {ws : List (Write V B)} {S : Stock B}, (∀ L ∈ S.all, n ≤ L.last ∧ L.last ≤ n + k) → ∀ L ∈ (ws.foldl (Stock.write (Fresh.fast k c b) n) S).all, n ≤ L.last ∧ L.last ≤ n + k
  | [], _, h => h
  | w :: ws, S, h => by
    have st : ∀ L ∈ (S.stored w.limits).all, n ≤ L.last ∧ L.last ≤ n + k := by
      rintro L ((hL | hL) | hL) <;> obtain ⟨M, hM, -, e⟩ := store_from hL <;> rw [e]
      exacts [h M (Or.inl (Or.inl hM)), h M (Or.inl (Or.inr hM)), h M (Or.inr hM)]
    refine writes_in (ws := ws) (S := S.write (Fresh.fast k c b) n w) ?_
    rintro L ((hL | hL) | hL | hL)
    · exact st L (Or.inl (Or.inl hL))
    · exact st L (Or.inl (Or.inr hL))
    · exact st L (Or.inr hL)
    · obtain ⟨_, rfl, -, e⟩ := put_from hL
      rw [e]
      exact ⟨addsUp_now fun L hL => st L (Or.inl hL), FastLocks.addsUpWithin B k c n _⟩

theorem ready_in (v : V) (s : Nat) (ws : List (Write V B)) : ∀ L ∈ (ws.foldl (Stock.write (Fresh.fast k c way.moved) (s + 1)) (Quick.stock (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r v s)).all, s + 1 ≤ L.last ∧ L.last ≤ s + 1 + k := writes_in (stock_last (b := way.ballot) (i := way.moved))

/-- The locks after the vote last until its slot. -/
theorem after_in (v : V) (s : Nat) : ∀ L ∈ (Quick.after (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r v s (Quick.stock (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r v s)).all, s + 1 ≤ L.last ∧ L.last ≤ s + 1 + k := by
  classical
  have h := ready_in (committee := committee) (f := f) (K := K) (r := r) (c := c) (k := k) (way := way) (q := q) v s (q v (s + 1) 1)
  intro L hL
  change L ∈ (if v ∈ r.up s 5 then _ else _ : Stock B).all at hL
  split at hL
  · rcases hL with (hL | hL) | hL
    · obtain ⟨N, hN, rfl⟩ := hL
      exact h N (Or.inl (Or.inl hN))
    · obtain ⟨N, hN, -, e⟩ := store_from hL
      exact e ▸ h N (Or.inl (Or.inr hN))
    · obtain ⟨N, hN, -, e⟩ := store_from hL
      exact e ▸ h N (Or.inr hN)
  · exact h L hL

/-- **Where a live lock comes from**: from what the node held when the slot began whose votes give the head, from an early confirmation of the slot of the moment, or from its last count. -/
theorem live_from {v : V} {m : T} {X : B} (hX : X ∈ M.live q r (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) way.ballot v m) : (4 * slotAt (M.time m) + 4 ≤ M.time m ∧ ∃ L ∈ (Quick.stock (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r v (slotAt (M.time m))).all, X ≤ L.block) ∨ (∃ w ∈ q.all v (slotAt (M.time m) + 1), X ≤ w.block) ∨
    ∃ n, slotAt (M.time m) = n + 1 ∧ ((∃ L ∈ (Quick.after (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r v n (Quick.stock (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r v n)).older, X ≤ L.block) ∨ (∃ L ∈ (Quick.stock (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r v n).recent, X ≤ L.block) ∨ (∃ w ∈ q.all v (n + 1), X ≤ w.block) ∨ ∃ R, r.result v n = some R ∧ X ≤ R) := by
  classical
  obtain ⟨L, ⟨hL, hl⟩, rfl⟩ := hX
  unfold stock at hL
  rcases ht : M.time m / 4 with _ | s
  · rw [ht] at hL
    rcases hL with (hL | hL) | hL <;> exact hL.elim
  rw [ht] at hL hl
  dsimp only at hL
  split at hL
  · -- after the count
    have e : slotAt (M.time m) = s + 1 := by unfold slotAt; omega
    refine Or.inr (Or.inr ⟨s, e, ?_⟩)
    obtain ⟨k1, k2, k3⟩ := kept_from (k := k) (c := c) (committee := committee) (Φ := lim f K) (q := q) (r := r) (v := v) (s := s) (b := way.ballot) (m := way.moved)
    obtain (((hL | hL) | hL) | hL) | hL := hL
    · obtain ⟨N, hN, h1, -⟩ := k1 L hL
      obtain ⟨N', hN', h2, -⟩ := writes_older N hN
      exact Or.inl ⟨N', hN', h1.trans h2⟩
    · obtain ⟨N, hN, h1, -⟩ := k2 L hL
      obtain ⟨N', hN', h2, -⟩ := count_recent N hN
      exact Or.inr (Or.inl ⟨N', hN', h1.trans h2⟩)
    · obtain ⟨_, ⟨⟨N, hN, rfl⟩, -⟩, h1, h2⟩ := put_from hL
      obtain ⟨R, hR, h3⟩ := written_result hN (hl.trans h2.le)
      exact Or.inr (Or.inr (Or.inr ⟨R, hR, (h1.trans (highestUpTo_le _ _)).trans h3⟩))
    · obtain ⟨N, hN, h1, -⟩ := k3 L hL
      obtain ⟨w, hw, h2, -⟩ := count_new N hN
      exact Or.inr (Or.inr (Or.inl ⟨w, hw, h1.trans h2⟩))
    · exact hL.elim
  have e : slotAt (M.time m) = s := by unfold slotAt; omega
  rw [e]
  have t1 : 4 * s + 4 ≤ M.time m := by omega
  split at hL
  · -- after the vote
    rcases hL with (hL | hL) | hL
    · obtain ⟨N, hN, h1, -⟩ := writes_older L hL
      obtain ⟨N', hN', h2, -⟩ := after_older N hN
      exact Or.inl ⟨t1, N', Or.inl (Or.inl hN'), h1.trans h2⟩
    · obtain ⟨N, hN, h1, -⟩ := writes_recent L hL
      obtain ⟨N', hN', h2, -⟩ := after_recent N hN
      exact Or.inl ⟨t1, N', Or.inl (Or.inr hN'), h1.trans h2⟩
    · rcases writes_new L hL with ⟨N, hN, h1, -⟩ | ⟨w, hw, h1, -⟩
      · obtain ⟨w, hw, h2, -⟩ := after_new (stock_new v s) N hN
        exact Or.inr (Or.inl ⟨w, List.mem_append_left _ hw, h1.trans h2⟩)
      · exact Or.inr (Or.inl ⟨w, List.mem_append_right _ (List.mem_of_mem_take hw), h1⟩)
  · -- before it
    rcases hL with (hL | hL) | hL
    · obtain ⟨N, hN, h1, -⟩ := writes_older L hL
      exact Or.inl ⟨t1, N, Or.inl (Or.inl hN), h1⟩
    · obtain ⟨N, hN, h1, -⟩ := writes_recent L hL
      exact Or.inl ⟨t1, N, Or.inl (Or.inr hN), h1⟩
    · rcases writes_new L hL with ⟨N, hN, -⟩ | ⟨w, hw, h1, -⟩
      · rw [stock_new] at hN; exact hN.elim
      · exact Or.inr (Or.inl ⟨w, List.mem_append_left _ (List.mem_of_mem_take hw), h1⟩)

/-- Two writes of a slot meet in a voter: one of the votes of the first is for a block that extends the second. -/
theorem writes_meet {lo : Nat} (G : Given k c committee way (lim f K) dom q r lo) {n : Nat} (hlo : lo ≤ n + 1) {v v' : V} {w w' : Write V B} (hw : w ∈ q.all v (n + 1)) (hw' : w' ∈ q.all v' (n + 1)) : ∃ x ∈ w.votes.resolved, w'.block ≤ x.2 := by
  have h3 := (quick_allowed G.rule w hw).2
  have g := G.rule.genuine v _ w hw
  have h4 := (quick_allowed G.rule w' hw').2
  have g' := G.rule.genuine v' _ w' hw'
  have h5 := quarters_share G.counts h3 h4
  obtain ⟨x, ⟨⟨⟨Y, hY, -⟩, ⟨Z, hZ, h7⟩⟩, -⟩, hn⟩ : ∃ x ∈ backers w.votes w.block ∩ backers w'.votes w'.block ∩ committee (n + 1), x ∉ r.others (n + 1) \ r.voters (n + 1) := by
    by_contra hn
    push Not at hn
    have := G.counts.mono (n + 1) _ (r.others (n + 1) \ r.voters (n + 1)) fun x hx => hn x hx
    have := G.few' (n + 1) hlo
    omega
  have a := g.2 _ _ (g.1 hY)
  have b := g'.2 _ _ (g'.1 hZ)
  have hv : x ∈ r.voters (n + 1) := by_contra fun h => hn ⟨a.1.resolve_left h, h⟩
  exact ⟨(x, Y), hY, h7.trans (((b.2 hv).trans (a.2 hv).symm).le)⟩

/-- **What a node has just confirmed early, it holds a lock on**, if finality rules it out at no moment until the count. -/
theorem live_write {lo : Nat} (_ : M.Fit q r f justified K) (hr : Ruled k c committee way dom r f justified K honest q) (G : Given k c committee way (lim f K) dom q r lo) {v : V} {m : T} {n : Nat} (hlo : lo ≤ n + 1) (e : M.time m / 4 = n + 1) (t1 : M.time m % 4 < 2) {w : Write V B} (hw : w ∈ M.writes q v m)
    (hp : Passes f justified r v n w.block) : w.block ∈ M.live q r (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) way.ballot v m := by
  classical
  have hwa : w ∈ q.all v (n + 1) := e ▸ (writes_pre v m).subset hw
  -- each write of the slot lets the block stay
  have at' : ∀ d, d = 1 ∨ d = 2 → ∀ w' ∈ q v (n + 1) d, w.block ∈ r.has v (4 * (n + 1) + d) ∧ w'.limits.Fits w.block := by
    intro d hd w' hw'
    obtain ⟨N, hN, h1, h2⟩ := hr.moments v (n + 1) d hd w' hw'
    obtain ⟨x, hx, h⟩ := writes_meet G hlo (List.mem_append.2 (hd.imp (by rintro rfl; exact hw') (by rintro rfl; exact hw'))) hwa
    rw [h2] at hx
    have h3 := hN.below _ hx.2.1 _ h
    exact ⟨hN.blocks.2 h3, h1 ▸ hp N ⟨hN.blocks.2.trans (G.chain.stores v _ _ (by omega)), hN.below, hN.root, hN.pair⟩ ((G.chain.stores v _ _ (by omega)).trans hN.blocks.1) h3⟩
  have take : ∀ d, d = 1 ∨ d = 2 → ∀ w' ∈ (q v (n + 1) d).take (M.since v m), w'.limits.Fits w.block := fun d hd w' h => (at' d hd w' (List.mem_of_mem_take h)).2
  suffices h : ∃ L ∈ (M.stock q r (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) way.ballot v m).all, L.block = w.block ∧ n + 1 ≤ L.last from
    let ⟨L, hL, h1, h2⟩ := h; ⟨L, ⟨hL, by rw [e]; exact h2⟩, h1⟩
  unfold writes at hw
  dsimp only at hw
  unfold stock
  rw [e] at hw ⊢
  dsimp only
  rw [ite_eq_right (show ¬ 4 * n + 6 ≤ M.time m by omega)]
  split at hw
  · next hv =>
    rw [ite_eq_left hv]
    have keep : w ∈ q v (n + 1) 1 → ∃ L ∈ (Quick.after (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r v n (Quick.stock (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r v n)).new, L.block = w.block := by
      intro h
      obtain ⟨L, hL, hb⟩ : ∃ L ∈ (q.ready (Fresh.fast k c way.moved) v n (Quick.stock (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r v n)).new, L.block = w.block := writes_new_keep (Or.inr ⟨w, h, rfl⟩) fun w' h' => (at' 1 (Or.inl rfl) w' h').2
      change ∃ L ∈ (if v ∈ r.up n 5 then _ else _ : Stock B).new, _
      split
      · have h1 := (at' 1 (Or.inl rfl) w h).1
        have same := hr.tied.same v (4 * n + 5)
        have h2 : (lim f K v (4 * n + 5)).Fits w.block := hp (K v (4 * n + 5)) ⟨same.le.trans (G.chain.stores v _ _ (by omega)), fun b hb a ha => same ▸ hr.tied.knows.below v _ b (same ▸ hb) a ha, (hr.tied.root v _).imp id fun ⟨b, hb, h⟩ => ⟨b, same ▸ hb, h⟩,
          fun p hp => let ⟨b, hb, h⟩ := hr.tied.pair v _ p hp; ⟨b, same ▸ hb, h⟩⟩ ((G.chain.stores v _ _ (by omega)).trans same.ge) (same ▸ h1)
        obtain ⟨L', hL', h3, -⟩ := store_keeps (l := lim f K v (4 * n + 5)) hL (hb ▸ h2)
        exact ⟨L', hL', h3.trans hb⟩
      · exact ⟨L, hL, hb⟩
    obtain ⟨L, hL, hb⟩ := writes_new_keep (e := (Fresh.fast k c way.moved)) (s := n + 1) (S := (Quick.after (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r v n (Quick.stock (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r v n))) (ws := (q v (n + 1) 2).take (M.since v m)) ((List.mem_append.1 hw).imp keep fun h => ⟨w, h, rfl⟩) (take 2 (Or.inr rfl))
    exact ⟨L, Or.inr hL, hb, (writes_in (after_in v n) L (Or.inr hL)).1⟩
  · next hv =>
    rw [ite_eq_right hv]
    obtain ⟨L, hL, hb⟩ := writes_new_keep (e := (Fresh.fast k c way.moved)) (s := n + 1) (S := (Quick.stock (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r v n)) (Or.inr ⟨w, hw, rfl⟩) (take 1 (Or.inl rfl))
    exact ⟨L, Or.inr hL, hb, (ready_in v n _ L (Or.inr hL)).1⟩
end
end Moments

/-! ## Its head -/

/-- **What is used of the heads.** -/
structure Led (k c : Nat) (committee : Nat → Set V) (way : Way V B) (q : Quick V B) (r : Run V B) (f : Record V B) (K : V → Nat → Known B) (M : Moments V B T) (head : V → T → B) (lo : Nat) : Prop where
  above : ∀ v m, M.asked v m → (M.known v m).root ≤ head v m
  /-- It goes at least as far as each live lock that may stay where it is. -/
  starts : ∀ v m, M.asked v m → ∀ X ∈ M.live q r (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) way.ballot v m, ((M.known v m).limits f).Fits X → X ≤ head v m
  /-- It extends what more than half vote for, or three quarters of the committee, if neither finality nor a live lock is against this. -/
  climbs : ∀ v m, M.asked v m → lo ≤ slotAt (M.time m) → ∀ C, (M.known v m).root ≤ C → ((M.known v m).limits f).Fits C → (∀ X ∈ M.live q r (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) way.ballot v m, OneChain C X) →
    Majority count (slotAt (M.time m)) (M.view v m).resolved (M.view v m).all C ∨ Heavy count committee (slotAt (M.time m)) (M.view v m) C → C ≤ head v m

/-- **At moment `m` nothing is against `C`** for node `v`: no live lock, and finality until the count. The others are few in this slot. -/
@[expose] def Moments.Free (k c : Nat) (committee : Nat → Set V) (way : Way V B) (q : Quick V B) (r : Run V B) (f : Record V B) (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (M : Moments V B T) (lo : Nat) (v : V) (m : T) (C : B) : Prop :=
  lo ≤ slotAt (M.time m) ∧ (∀ X ∈ M.live q r (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) way.ballot v m, OneChain C X) ∧ Passes f justified r v (slotAt (M.time m)) C

section
variable {lo : Nat} (F : M.Fit q r f justified K) (hr : Ruled k c committee way dom r f justified K honest q) (G : Given k c committee way (lim f K) dom q r lo) (H : Led k c committee way q r f K M head lo) [works : way.Works k c committee (lim f K) dom q r]
include F hr G

/-- What a node knows at a moment rules nothing out that is free. -/
theorem free_fits {v : V} {m : T} {C : B} (h2 : 2 ≤ M.time m) (hC : Moments.Free k c committee way q r f justified K M lo v m C) (hk : C ∈ (M.known v m).chains) : ((M.known v m).limits f).Fits C :=
  have hN := F.knows v m
  hC.2.2 _ ⟨hN.blocks.2, hN.below, hN.root, hN.pair⟩ ((G.chain.stores v _ _ (by unfold slotAt; omega)).trans hN.blocks.1) hk

include H

theorem head_votes {v : V} {m : T} {C : B} (hv : M.asked v m) (hon : r.OnTime (wider k c committee way (lim f K) dom q).toCount (slotAt (M.time m))) (hC : (r.outcome (wider k c committee way (lim f K) dom q)).AllVoteFor (slotAt (M.time m)) C) (hroot : (M.known v m).root ≤ C)
    (hf : Moments.Free k c committee way q r f justified K M lo v m C) : C ≤ head v m := by
  obtain ⟨y₀, hy₀⟩ := G.counted.someone _ hon
  by_cases h2 : 2 ≤ M.time m
  swap
  · have e : slotAt (M.time m) = 0 := by unfold slotAt; omega
    rw [e] at hC hy₀
    exact ((hC y₀ hy₀).trans (G.chain.start y₀ hy₀).le).trans bot_le
  set j := slotAt (M.time m) with hj
  have t2 : 4 * j + 2 ≤ M.time m ∧ M.time m ≤ 4 * j + 5 := by unfold slotAt at hj; omega
  have hup := (F.awake v m hv).1
  rw [← hj] at hup
  have hv2 := G.chain.before j 2 (M.time m - 4 * j) (by omega) hup
  have hears := F.hears v m hv
  have genuine := F.genuine v m hv
  rw [← hj] at hears genuine
  -- the votes are there, with their blocks
  have there : ∀ y ∈ r.voters j, r.vote j y ∈ (M.known v m).chains ∧ (y, r.vote j y) ∈ M.votes v m := fun y hy =>
    ⟨(F.knows v m).blocks.1 (G.chain.stores v _ _ t2.1 (hon.blocks y hy v hv2 ((Moments.root_up F G (notes hr G) hroot t2.1).trans (hC y hy)))), hears (G.chain.keeps j _ (by omega) v hup 2 (by omega) (hon.arrive y hy v hv2))⟩
  have hk : C ∈ (M.known v m).chains := (F.knows v m).below _ (there y₀ hy₀).1 C (hC y₀ hy₀)
  refine H.climbs v m hv (hj ▸ hf.1) C hroot (free_fits F hr G h2 hf hk) hf.2.1 (Or.inl ?_)
  rw [← hj]
  have hlt : (r.others j).ncard < (r.voters j).ncard := hon.majority
  have s1 := Set.ncard_le_ncard (s := heard (M.votes v m)) (t := r.voters j ∪ r.others j) (fun y ⟨X, hX⟩ => (genuine y X hX).1) (Set.toFinite _)
  have s2 := Set.ncard_union_le (r.voters j) (r.others j)
  have s3 := Set.ncard_le_ncard (s := r.voters j) (t := support (M.view v m).resolved (M.view v m).all C) (fun y hy =>
    ⟨⟨r.vote j y, ⟨(there y hy).2, (there y hy).1, hroot.trans (hC y hy)⟩, hC y hy⟩, fun X Y hX hY => ((genuine y X hX).2 hy).trans ((genuine y Y hY).2 hy).symm⟩) (Set.toFinite _)
  change (heard (M.votes v m)).ncard < 2 * (support (M.view v m).resolved (M.view v m).all C).ncard
  omega

theorem head_writes {v : V} {m : T} {s : Nat} {w : Write V B} (hv : M.asked v m) (hw : M.early q v m s w) (hs : s = slotAt (M.time m) ∨ s = slotAt (M.time m) + 1) (hroot : (M.known v m).root ≤ w.block)
    (hf : Moments.Free k c committee way q r f justified K M lo v m w.block) : w.block ≤ head v m := by
  obtain ⟨hwa, hw⟩ := hw
  obtain ⟨n, rfl⟩ := G.start ⟨v, w, hwa, le_rfl⟩
  rcases hs with hs | hs
  · -- its votes are among those that the node has
    have t2 : 4 * (n + 1) + 2 ≤ M.time m ∧ M.time m ≤ 4 * (n + 1) + 5 := by unfold slotAt at hs; omega
    have hup := (F.awake v m hv).1
    have hears := F.hears v m hv
    rw [← hs] at hup hears
    have own : w.votes.all ⊆ M.votes v m := by
      refine Set.Subset.trans ?_ hears
      rcases List.mem_append.1 hwa with h | h
      · exact (G.rule.own v (n + 1) 1 (G.chain.before _ 1 _ (by omega) hup) w h).trans (G.chain.keeps _ _ (by omega) v hup 1 (by omega))
      · exact (G.rule.own v (n + 1) 2 (G.chain.before _ 2 _ (by omega) hup) w h).trans (G.chain.keeps _ _ (by omega) v hup 2 (by omega))
    have g := G.rule.genuine v _ w hwa
    have has : ∀ x ∈ w.votes.resolved, x.2 ∈ (M.known v m).chains := fun x hx => (F.knows v m).blocks.1 (G.chain.stores v _ _ t2.1 (G.blocks v n w hwa x hx))
    obtain ⟨x, hx, hle⟩ := write_vote G hwa
    refine H.climbs v m hv hf.1 _ hroot (free_fits F hr G (by omega) hf ((F.knows v m).below _ (has x hx) _ hle)) hf.2.1 (Or.inr ?_)
    rw [← hs]
    have h3 := (quick_allowed G.rule w hwa).2
    have h4 : backers w.votes w.block ∩ committee (n + 1) ⊆ (votedTwice (M.view v m).all ∪ support (M.view v m).resolved (M.view v m).all w.block) ∩ committee (n + 1) := by
      rintro y ⟨⟨X, hX, hLX⟩, hy⟩
      refine ⟨?_, hy⟩
      by_cases h5 : y ∈ votedTwice (M.view v m).all
      · exact Or.inl h5
      · exact Or.inr ⟨⟨X, ⟨own (g.1 hX), has _ hX, hroot.trans hLX⟩, hLX⟩, once_iff.1 h5⟩
    have h5 := Set.ncard_le_ncard h4 (Set.toFinite _)
    unfold ThreeQuarters at h3
    exact h3.trans (Nat.mul_le_mul_left 4 h5)
  · -- its lock is live
    obtain rfl : slotAt (M.time m) = n := by omega
    have t2 : 4 * slotAt (M.time m) + 4 ≤ M.time m ∧ M.time m % 4 < 2 ∧ M.time m / 4 = slotAt (M.time m) + 1 ∧ w ∈ M.writes q v m := by
      rcases hw with h | ⟨h, hw⟩
      · unfold slotAt at h; omega
      · exact ⟨by unfold slotAt at h ⊢; omega, by unfold slotAt at h; omega, h.symm, hw⟩
    exact H.starts v m hv _ (Moments.live_write F hr G (hf.1.trans (Nat.le_succ _)) t2.2.2.1 t2.2.1 t2.2.2.2 hf.2.2) (free_fits F hr G (by omega) hf (F.wrote v m w t2.2.2.2))

/-- **What a run says at moments is what the proofs use.** -/
theorem moments_seen : Seen (wider k c committee way (lim f K) dom q) (lim f K) q r (M.display q r (level k c committee way (lim f K) dom q) head) M.time (M.early q) (Moments.Free k c committee way q r f justified K M lo) where
  slot _ := rfl
  next _ := rfl
  mono _ _ h := F.order h
  climbs v m m' h := (F.grows v m m' h).2
  below v m j h := (F.knows v m).climbs.2.trans (G.chain.climbs v _ _ (by unfold slotAt; omega))
  above v m n _ h := (G.chain.climbs v _ _ h).trans (F.knows v m).climbs.1
  awake v m hv h := (F.awake v m hv).2 h
  mem v m := Moments.record_mem F G (notes hr G) v m
  written v m s w hw := ⟨hw.1, hw.2.elim (fun h => by omega) fun h => h.1.le⟩
  later v m m' s w h hw := Moments.early_mono F h hw
  all v m s w hw h := ⟨hw, Or.inl h⟩
  source v m := Moments.record_source F G (notes hr G) v m
  keep v C m₀ m h hC hroot h1 h2 := Moments.record_keep F G (notes hr G) h hC hroot h1 h2
  counts v s C m hC _ hs hroot h1 h2 := Moments.record_counts F G (notes hr G) hC hs hroot h1 h2
  writes v s w C m hw hC hroot h1 h2 := Moments.record_writes F G (notes hr G) hw hC hroot h1 h2
  above' v m hv := H.above v m hv
  headAll v m C hv hon hC hroot hf := head_votes F hr G H hv hon hC hroot hf
  headOwn v m s w hv hw hs hroot hf := head_writes F hr G H hv hw hs hroot hf
end

/-! ## The two claims -/

/-- **What users see at moments, from a good start.** -/
theorem moments_shown (F : M.Fit q r f justified K) (hr : Ruled k c committee way dom r f justified K honest q) (G : Given k c committee way (lim f K) dom q r) (H : Led k c committee way q r f K M head 0) [works : way.Works k c committee (lim f K) dom q r] :
    let d := M.display q r (level k c committee way (lim f K) dom q) head
    let o := way.led r (q.outcome (wider k c committee way (lim f K) dom q) r)
    d.Guarantees (q.either o) k k (outages := True) ∧ d.AtOnce q o k 0 := by
  refine shown G (notes hr G) (moments_seen F hr G H) fun v m C hv un => ⟨Nat.zero_le _, fun X hX => ?_, hr.passes G.chain.tree G.chain.stores un.holds un.quick⟩
  have down : ∀ {Y}, OneChain C Y → X ≤ Y → OneChain C X := fun h h1 => one_down G.chain.tree h le_rfl h1
  have held : ∀ {s : Nat} {L : Lock B}, s ≤ slotAt (M.time m) → L ∈ (Quick.stock (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r v s).older ∨ L ∈ (Quick.stock (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r v s).recent → X ≤ L.block → OneChain C X := fun hs hL h => down (un.holds v _ hs _ (way_stock_holds hL)) h
  rcases Moments.live_from hX with ⟨-, L, (hL | hL) | hL, h⟩ | ⟨w, hw, h⟩ | ⟨n, e, ⟨L, hL, h⟩ | ⟨L, hL, h⟩ | ⟨w, hw, h⟩ | ⟨R, hR, h⟩⟩
  · exact held le_rfl (Or.inl hL) h
  · exact held le_rfl (Or.inr hL) h
  · rw [stock_new] at hL; exact hL.elim
  · exact down (un.quick v w hw) h
  · obtain ⟨N, hN, h2, -⟩ := after_older L hL
    exact held (by omega) (Or.inl hN) (h.trans h2)
  · exact held (by omega) (Or.inr hL) h
  · exact down (un.holds v (n + 1) e.ge _ (Or.inr ⟨w, hw, rfl⟩)) h
  · exact down (un.last n R e.symm hR) h

/-- **What users see at moments, after a renewal** in slot `a`. -/
theorem moments_again {g H a j : Nat} {N : B} (F : M.Fit q r f justified K) (S : Setting k c g H committee way dom r f justified K honest q) (hN : Setting.Renewal H k committee r f q a j N) (gd : ∀ i, g ≤ i → i ≤ a → (q.outcome (wider k c committee way (lim f K) dom q) r).good i)
    (E : Led k c committee way q r f K M head g) [works : way.Works k c committee (lim f K) dom q r] :
    let d := M.display q r (level k c committee way (lim f K) dom q) head
    let o := way.led r (q.outcome (wider k c committee way (lim f K) dom q) r)
    d.Recovered (q.either o) a ∧ d.AtOnce q o 1 (a + 1) := by
  have R := S.rounds_renewal hN gd
  have G := S.given
  have hga : g ≤ a := (S.age hN.high hN.firm).trans (hN.time.elim (·.le) fun h => h.1.le)
  have D : Viewed k c committee way (lim f K) dom q r (M.display q r (level k c committee way (lim f K) dom q) head) M.time (M.early q) (Moments.Free k c committee way q r f justified K M g) 1 a (a + 1) g := { R with
    seen := moments_seen F S.runs G E
    first := fun v m w X e hs hw hX => S.first_kept hN gd e hs hw hX
    frees := fun v m C hv hh hj hC => ?_ }
  · exact shown_again D (gd a hga le_rfl)
  have hup := (F.awake v m hv).1
  have t2 : 4 * slotAt (M.time m) + 2 ≤ M.time m ∧ M.time m ≤ 4 * slotAt (M.time m) + 5 := by unfold slotAt at hh ⊢; omega
  refine ⟨by omega, fun X hX => ?_, S.passes_settled hN gd hj (G.chain.before _ 2 _ (by omega) hup) hC⟩
  have down : ∀ {Y}, Kn (wider k c committee way (lim f K) dom q) q r (slotAt (M.time m)) Y → X ≤ Y → OneChain C X := fun h h1 => one_down G.chain.tree (R.kn_one hj hj hC h) le_rfl h1
  rcases Moments.live_from hX with ⟨t1, L, hL, h⟩ | ⟨w, hw, h⟩ | ⟨n, e, h⟩
  · exact down (Or.inl (Or.inl (R.stock v _ hh hj (G.chain.before _ 4 _ (by omega) hup) L hL))) h
  · exact down (Or.inr ⟨v, w, hw, le_rfl⟩) h
  · have hvn : v ∈ r.awake n := by have := (F.awake v m hv).2 (by omega); rwa [e, Nat.add_sub_cancel] at this
    obtain ⟨c1, c2, c3⟩ := R.counted v n (by omega) (e ▸ hj) hvn
    rw [← e] at c1 c2 c3
    rcases h with ⟨L, hL, h⟩ | ⟨L, hL, h⟩ | ⟨w, hw, h⟩ | ⟨X', hX', h⟩
    · exact down (Or.inl (Or.inl (c1 L hL))) h
    · exact down (Or.inl (Or.inl (c2 L hL))) h
    · exact down (Or.inl (Or.inl (Or.inr ⟨v, w, e ▸ hw, le_rfl⟩))) h
    · exact down (Or.inl (Or.inl (c3 X' hX'))) h

end Consensus.Layers.Optimistic
end

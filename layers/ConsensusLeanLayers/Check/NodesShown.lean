module
public import ConsensusLeanLayers.Check.NodesRecord

public section

/-! # A proof of what users see of nodes that confirm early

Not part of the design and not measured. As `Check/QuickOutput` on paper, read at every moment. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Optimistic.Link

open Chain Finality Framed Node TodayCalls

variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V} {x : Text V B}
  {r : TodayCalls.Run (nodes k c committee x)}

/-- The record that counts at a moment. -/
noncomputable abbrev kept (r : TodayCalls.Run (nodes k c committee x)) (v : V) (t i : Nat) : B :=
  orRoot (r.within v t i).known.chains (r.within v t i).known.root (memo r v t i)

/-- **Where a block comes from** that a node shows in slot `j`. -/
@[expose] def Source (r : TodayCalls.Run (nodes k c committee x)) (v : V) (t i j : Nat) (C : B) : Prop :=
  C ≤ (r.within v t i).known.root ∨ (Oc r).AllVoteFor j C ∨ ∃ t₀ i₀ w, confirmed r v t₀ i₀ = some w ∧ (t₀ < t ∨ t = t₀ ∧ i₀ + 1 ≤ i) ∧ j ≤ t₀ / 4 ∧ C ≤ w.block

namespace Sure
variable {life g h lo : Nat} (D : Sure r life g h lo)
include D

theorem count_known {v n C} (hn : (Oc r).Settled life g n) (hC : r.outcome.confirms v n C) : Car r n C ∨ r.paper.Found n C :=
  (D.rounds.round n hn).confirmed ((confirms_iff D.follows D.two.1 D.two.2 D.tree).1 hC)

theorem kept_of {v t i C} (h1 : C ≤ (r.within v t i).known.root ∨ (r.within v t i).known.root ≤ C ∧ C ≤ memo r v t i) : C ≤ kept r v t i := by
  rcases h1 with h1 | ⟨h1, h2⟩
  · exact h1.trans (root_le_orRoot _ _ _)
  · unfold kept orRoot
    rw [ite_eq_left ⟨D.rec_mem v t i, h1.trans h2⟩]
    exact h2
omit D in
theorem of_kept {v t i C} (h1 : C ≤ kept r v t i) : C ≤ (r.within v t i).known.root ∨ C ≤ memo r v t i ∧ kept r v t i = memo r v t i := by
  rcases orRoot_cases (r.within v t i).known.chains (r.within v t i).known.root (memo r v t i) with ⟨-, e⟩ | ⟨-, e⟩
  · exact Or.inr ⟨h1.trans e.le, e⟩
  · exact Or.inl (h1.trans e.le)

/-- What a node knows between two calls is on one chain with what is known in the slot. -/
theorem root_one {v t i j C} (hj : (Oc r).Settled life g j) (ht : t ≤ 4 * j + 5) {n} (hn : (Oc r).Settled life g n) (hC : Knows' r n C) : OneChain C (r.within v t i).known.root :=
  one_down D.rounds.given.chain.tree (D.rounds.kn_one hn hj hC (D.rounds.root_kn hj le_rfl)) le_rfl (D.at_count ht).2

/-- **What is known in slot `n` stays in the record** from any moment of the slot or later, until the count of a settled slot. -/
theorem stay {v C n j t₀ i₀ t i} (hn : (Oc r).Settled life g n) (hj : (Oc r).Settled life g j) (hC : Knows' r n C) (h4 : 4 * n ≤ t₀) (h0 : C ≤ memo r v t₀ i₀) (h1 : t₀ < t ∨ t = t₀ ∧ i₀ ≤ i) (h2 : t ≤ 4 * j + 5)
    (veto : ∀ s R, s + 1 = n → t₀ < 4 * s + 6 → 4 * s + 6 ≤ t → r.outcome.confirms v s R → OneChain C R) : C ≤ kept r v t i := by
  refine D.kept_of ?_
  rcases D.root_one hj h2 hn hC with h3 | h3
  · exact Or.inl h3
  refine Or.inr ⟨h3, D.rec_keep h0 t i h1 h3 (fun t' i' w hw h5 h6 => ?_) fun s R h5 h6 hR => ?_⟩
  · have h7 := confirmed_time hw
    have q := quick D hw
    rcases Nat.lt_or_ge n (t' / 4) with h8 | h8
    · obtain ⟨m, e⟩ : ∃ m, t' / 4 = m + 1 := ⟨t' / 4 - 1, by omega⟩
      rw [e] at q
      exact D.rounds.kn_one hn (D.rounds.between hn hj (by omega) (by omega)) hC (Or.inr q)
    · obtain e : t' / 4 = n := by omega
      rw [e] at q
      exact D.rounds.kn_one hn hn hC (Or.inl (Or.inl (Or.inr q)))
  · rcases Nat.lt_or_ge s n with h7 | h7
    · exact veto s R (by omega) h5 h6 hR
    · have hs := D.rounds.between hn hj h7 (by omega)
      exact D.rounds.kn_one hn hs hC (Or.inl (D.count_known hs hR))

/-- A reader shows what it confirmed in its last count, and what all voted for there. -/
theorem shows_all {v t i n H C} (R : Reader r v t i (n + 1)) (hH : Leads r v t i (n + 1) H) (hj : (Oc r).Settled life g (n + 1)) (hn : (Oc r).Settled life g n)
    (hA : (Oc r).AllVoteFor n C ∨ r.outcome.confirms v n C) : C ≤ kept r v t i ∧ C ≤ H := by
  obtain ⟨t1, t2⟩ := R.slot
  have T := D.rounds.round n hn
  have hc : r.outcome.confirms v n C := hA.elim (fun h => (confirms_iff D.follows D.two.1 D.two.2 D.tree).2 (T.confirms h (Or.inl (R.last (Nat.succ_pos n))))) id
  have kn := D.count_known hn hc
  refine ⟨?_, D.head_all hj (by have := D.rounds.near; have := hn.2.1; omega) R hH (T.next kn)⟩
  have hle : 4 * n + 6 < t ∨ t = 4 * n + 6 ∧ 0 ≤ i := by omega
  rcases D.count_rec hc with h1 | h1
  · exact D.kept_of (Or.inl (h1.trans (later_moment (r := r) (v := v) (t := 4 * n + 6) (i := 0) hle).2))
  · exact D.stay hn hj (Or.inl kn) (t₀ := 4 * n + 6) (i₀ := 0) (by omega) h1 hle t2 fun s R h3 h4 _ _ => by omega

/-- **What a node confirms early, it shows at once.** -/
theorem at_once {v t₀ i₀ w t i j H} (hw : confirmed r v t₀ i₀ = some w) (h1 : t₀ < t ∨ t = t₀ ∧ i₀ + 1 ≤ i) (R : Reader r v t i j) (hH : Leads r v t i j H) (hs : (Oc r).Settled life g j) (hj : h ≤ j) (hg : g ≤ t₀ / 4) :
    w.block ≤ kept r v t i ∧ w.block ≤ H := by
  obtain ⟨t1, t2⟩ := R.slot
  have h0 := confirmed_time hw
  have q := quick D hw
  have hmem : w.block ≤ memo r v t₀ (i₀ + 1) := by
    rcases recordIn_succ (r := r) v t₀ (record r v t₀) i₀ with ⟨e, -⟩ | ⟨w', e, e'⟩
    · rw [hw] at e; cases e
    · obtain rfl := Option.some.inj (hw.symm.trans e)
      exact renewed_gets.trans e'.ge
  rcases Nat.lt_or_ge j (t₀ / 4) with h2 | h2
  · -- before the slot gives the head
    have e : j + 1 = t₀ / 4 := by omega
    exact ⟨D.stay hs hs (Or.inr (by rw [e]; exact q)) (by omega) hmem h1 t2 fun s R h3 h4 h5 _ => by omega, D.head_own hs hj R hH hw h1 (Or.inr e)⟩
  · have hs' : (Oc r).Settled life g (t₀ / 4) := by
      have := D.rounds.soon
      have := hs.2.2
      exact ⟨fun n a b => hs.1 n a (by omega), hg, by omega⟩
    refine ⟨D.stay hs' hs (Or.inl (Or.inl (Or.inr q))) (by omega) hmem h1 t2 fun s R h3 h4 h5 hR => ?_, ?_⟩
    · -- its own lock stops a count against it
      have fits : ∀ t' i', (t₀ < t' ∨ t' = t₀ ∧ i₀ + 1 ≤ i') → t' ≤ 4 * (t₀ / 4) + 5 → (r.within v t' i').limits.Fits w.block := fun t' i' a b => D.confirmed_fits hw hs' (Or.inl rfl) a b
      obtain ⟨L, hL, e, hl, -⟩ := own_lock D.follows D.two.1 D.two.2 hw (4 * s + 6) 0 (by omega) (by omega) fun t' i' a b => fits t' i' a (by omega)
      rcases hR.2 with ⟨R', -, h6, h7⟩ | ⟨-, h6⟩
      · exact (e ▸ (h7 L.block ⟨_, L, hL, by omega, rfl⟩)).symm
      · exact one_down D.rounds.given.chain.tree (D.root_one (v := v) (t := 4 * s + 6) (i := 0) hs' (by omega) hs' (Or.inl (Or.inl (Or.inr q)))) le_rfl h6
    · rcases h2.lt_or_eq with h3 | h3
      · exact D.head_all hs hj R hH (D.rounds.solid_all hs' hs h3 (Or.inl (Or.inr q)))
      · exact D.head_own hs hj R hH hw h1 (Or.inl h3.symm)

theorem source_known {v t i j C} (hj : (Oc r).Settled life g j) (ht : t ≤ 4 * j + 5) (hC : Source r v t i j C) : Knows' r j C := by
  rcases hC with hC | hC | ⟨t₀, i₀, w, hw, h1, h2, hC⟩
  · exact Or.inl (Or.inl ((D.rounds.round j hj).down (hC.trans (D.at_count ht).2) ((D.rounds.round j hj).root v _ le_rfl)))
  · exact Or.inl (Or.inl (Or.inl hC))
  · have h3 := confirmed_time hw
    have q := quickly_down hC (quick D hw)
    rcases h2.lt_or_eq with h2 | h2
    · exact Or.inr (by rwa [show j + 1 = t₀ / 4 by omega])
    · exact Or.inl (Or.inl (Or.inr (h2 ▸ q)))

/-- A part of what counts has such a source, if the record is from settled slots. -/
theorem source_of {v t i j C} (hj : (Oc r).Settled life g j) (ht : t ≤ 4 * j + 5) (hC : C ≤ kept r v t i)
    (old : kept r v t i = memo r v t i → ∀ s ≤ j, r.outcome.confirms v s (memo r v t i) ∨ (∃ w ∈ (writes r).all v s, memo r v t i = w.block) → (Oc r).Settled life g s) : Source r v t i j C := by
  rcases of_kept hC with h1 | ⟨h1, e⟩
  · exact Or.inl h1
  have old := old e
  rcases D.rec_from v t i with h2 | ⟨s, h2, h3⟩ | ⟨t₀, i₀, w, hw, h2, h3⟩
  · exact Or.inl ((h1.trans h2.le).trans bot_le)
  · have hs := old s (by omega) (Or.inl h3)
    exact Or.inr (Or.inl (D.rounds.solid_all hs hj (by omega) (D.count_known hs ⟨h3.1, by
      rcases h3.2 with ⟨R, h4, h5, h6⟩ | ⟨h4, h5⟩
      · exact Or.inl ⟨R, h4, h1.trans h5, fun X hX => one_down D.rounds.given.chain.tree (h6 X hX) h1 le_rfl⟩
      · exact Or.inr ⟨h4, h1.trans h5⟩⟩)))
  · rcases Nat.lt_or_ge (t₀ / 4) j with h4 | h4
    · have hs := old _ h4.le (Or.inr ⟨w, confirmed_mem hw, h3⟩)
      exact Or.inr (Or.inl (D.rounds.solid_all hs hj h4 (Or.inl (Or.inr (quickly_down (h1.trans h3.le) (quick D hw))))))
    · exact Or.inr (Or.inr ⟨t₀, i₀, w, hw, h2, h4, h1.trans h3.le⟩)

/-! ## Reads one by one -/

/-- **What a reader shows, it shows later.** -/
theorem grows {v t i j t' i' j' H C} (hf : h ≤ j) (hj : (Oc r).Settled life g j) (R : Reader r v t i j) (hC : C ≤ kept r v t i) (src : Source r v t i j C)
    (h5 : t < t' ∨ t' = t ∧ i ≤ i') (hj' : (Oc r).Settled life g j') (R' : Reader r v t' i' j') (lead : Leads r v t' i' j' H) : C ≤ kept r v t' i' ∧ C ≤ H := by
  have t2 := R.slot
  have t3 := R'.slot
  have kn := D.source_known hj t2.2 src
  have hle : j ≤ j' := by omega
  refine ⟨?_, ?_⟩
  · rcases of_kept hC with h8 | ⟨h8, -⟩
    · exact D.kept_of (Or.inl (h8.trans (later_moment (r := r) (v := v) h5).2))
    · exact D.stay hj hj' kn (by omega) h8 h5 t3.2 fun s R a b _ _ => by omega
  · have all := fun hA => D.head_all hj' (hf.trans hle) R' lead (C := C) hA
    rcases src with hs | hs | ⟨t₀, i₀, w, hw, h8, h9, hs⟩
    · exact (hs.trans (later_moment (r := r) (v := v) h5).2).trans lead.root
    · exact all (hle.lt_or_eq.elim (fun h => D.rounds.solid_all hj hj' h (Or.inl (Or.inl hs))) fun h => h ▸ hs)
    · have h0 := confirmed_time hw
      rcases Nat.lt_or_ge (t₀ / 4) j' with h10 | h10
      · exact all (D.rounds.solid_all (D.rounds.between hj hj' h9 h10.le) hj' h10 (Or.inl (Or.inr (quickly_down hs (quick D hw)))))
      · exact hs.trans (D.head_own hj' (hf.trans hle) R' lead hw (by omega) (by omega))

/-- **And so does everybody**, once the slot after the one from which it can come is counted. -/
theorem spreads {u v t i j t' i' j' H C} (hj : (Oc r).Settled life g j) (R : Reader r u t i j) (src : Source r u t i j C)
    (h5 : t / 4 + 1 < j') (hj' : (Oc r).Settled life g j') (R' : Reader r v t' i' j') (lead : Leads r v t' i' j' H) : C ≤ kept r v t' i' ∧ C ≤ H := by
  have t2 := R.slot
  obtain ⟨n, rfl⟩ : ∃ n, j' = n + 1 := ⟨j' - 1, by omega⟩
  have hn : (Oc r).Settled life g n := D.rounds.between hj hj' (by omega) (by omega)
  refine D.shows_all R' lead hj' hn (Or.inl ?_)
  rcases src with hs | hs | ⟨t₀, i₀, w, hw, h8, h9, hs⟩
  · exact D.rounds.solid_all hj hn (by omega) (Or.inl ((D.rounds.round _ hj).down (hs.trans (D.at_count t2.2).2) ((D.rounds.round _ hj).root u _ le_rfl)))
  · exact D.rounds.solid_all hj hn (by omega) (Or.inl (Or.inl hs))
  · have h0 := confirmed_time hw
    exact D.rounds.solid_all (D.rounds.between hj hn h9 (by omega)) hn (by omega) (Or.inl (Or.inr (quickly_down hs (quick D hw))))

/-- **A reader shows the block of a sole leader** once it has counted the slot after it. -/
theorem shows_led {v t i j H s p Q} (hs : (Oc r).Settled life g s) (hl : (Oc r).onlyLeader s p Q) (h1 : s + 1 < j) (hj : (Oc r).Settled life g j) (R : Reader r v t i j)
    (lead : Leads r v t i j H) : Q.block ≤ kept r v t i ∧ Q.block ≤ H := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  have hn : (Oc r).Settled life g n := D.rounds.between hs hj (by omega) (by omega)
  refine D.shows_all R lead hj hn (Or.inr ((confirms_iff D.follows D.two.1 D.two.2 D.tree).2 ?_))
  exact (round_claims D.rounds.round).2.2 s p Q hs hl trivial n (by omega) (fun i a b => hn.1 i (by have := hs.2.1; omega) b) v (Or.inl (R.last (Nat.succ_pos n)))

/-- **The block of a sole leader is shown from 2 delays into its slot on**, if three quarters of the committee vote in this slot. The reader was up in the slot before and in these 2 delays. -/
theorem shows_early (rule : (writes r).Rule (Today.locks (fun _ A => A.ncard) committee k c) (TodayCalls.lim r) (Fresh.fast k c) (fun _ A => A.ncard) committee twoProposals r.paper) {v t i j H s p Q} (hs : (Oc r).Settled life g s) (hh : h ≤ s) (hl : (Oc r).onlyLeader s p Q) (hq : 3 * (committee (s + 1)).ncard ≤ 4 * (r.voters (s + 1) ∩ committee (s + 1)).ncard) (hv : v ∈ r.paper.awake s) (hv2 : v ∈ r.paper.up (s + 1) 2)
    (ht : 4 * (s + 1) + 2 ≤ t) (hj : (Oc r).Settled life g j) (R : Reader r v t i j) (lead : Leads r v t i j H) : Q.block ≤ kept r v t i ∧ Q.block ≤ H := by
  have t2 := R.slot
  have G := D.rounds.given
  obtain ⟨w, hw, hQ⟩ := (D.rounds.round s hs).fast rule hl (hj.1 (s + 1) (by have := hs.2.1; omega) (by omega)).1.toOnTime hq hv hv2 (D.rounds.stock v s hh hs (G.chain.before s 4 6 (by omega) hv))
  obtain ⟨t₀, i₀, h4, -, h6⟩ := all_from hw
  obtain ⟨a, b⟩ := D.at_once h6 (Or.inl (by omega)) R lead hj (by omega) (by have := hs.2.1; omega)
  exact ⟨hQ.trans a, hQ.trans b⟩

/-! ## The claims -/

variable {head : V → Moment → B} (hH : LeadsAll r head)
include hH

/-- **The output is safe**, if what is shown comes from settled slots. -/
theorem safe {first : Nat} (hf : h ≤ first) (src : ∀ v m C, first ≤ slotAt (ofLex m).1 → (display r head).reads v m → (Oc r).Settled life g (slotAt (ofLex m).1) → (display r head).Shows v m C → Source r v (ofLex m).1 (ofLex m).2 (slotAt (ofLex m).1) C) :
    (display r head).Safe ((writes r).either (outcome r)) life g first := by
  intro u m C h1 h2 h3 h4
  have h3 : (Oc r).Settled life g (slotAt (ofLex m).1) := h3
  have h1 : first ≤ slotAt (ofLex m).1 := h1
  have hs := src u m C h1 h2 h3 h4
  have h2 : Reader r u (ofLex m).1 (ofLex m).2 (slotAt (ofLex m).1) := h2
  have t2 := h2.slot
  have kn := D.source_known h3 t2.2 hs
  refine ⟨fun v m' C' h5 h6 h7 h8 => D.rounds.kn_one h3 h7 kn (D.source_known h7 (Reader.slot h6).2 (src v m' C' h5 h6 h7 h8)), fun m' h5 h6 h7 => ?_, fun v m' h5 h6 h7 => ?_⟩
  · exact D.grows (hf.trans h1) h3 h2 h4.1 hs ((Prod.Lex.le_iff.1 h5).imp id fun h => ⟨h.1.symm, h.2⟩) h7 h6 (hH u m' h6)
  · exact D.spreads h3 h2 hs h5 h7 h6 (hH v m' h6)

/-- **The output has all that was confirmed**, at a count or early. -/
theorem hasAll : (display r head).HasAll ((writes r).either (outcome r)) life g := by
  intro s u C hs hC v m h1 hv hj h2
  have hs : (Oc r).Settled life g s := hs
  have hj : (Oc r).Settled life g (slotAt (ofLex m).1) := hj
  change s < slotAt (ofLex m).1 at h1
  change s + 1 < slotAt (ofLex m).1 ∨ _ at h2
  have lead := hH v m hv
  have hv : Reader r v (ofLex m).1 (ofLex m).2 (slotAt (ofLex m).1) := hv
  have kn : Car r s C ∨ r.paper.Found s C := hC.elim (D.count_known hs) fun ⟨w, hw, h⟩ => Or.inl (Or.inr ⟨u, w, hw, h⟩)
  obtain ⟨n, e⟩ : ∃ n, slotAt (ofLex m).1 = n + 1 := ⟨slotAt (ofLex m).1 - 1, by omega⟩
  have hn : (Oc r).Settled life g n := D.rounds.between hs hj (by omega) (by omega)
  change _ ≤ kept r v _ _ ∧ _
  rw [e] at lead hv hj
  rcases Nat.lt_or_ge s n with h3 | h3
  · exact D.shows_all hv lead hj hn (Or.inl (D.rounds.solid_all hs hn h3 kn))
  obtain rfl : s = n := by omega
  rcases h2.resolve_left (by omega) with h2 | ⟨w, hw, h2⟩
  · exact D.shows_all hv lead hj hs (Or.inr h2)
  · obtain ⟨t₀, i₀, h4, h5, h6⟩ := all_from hw
    have h7 := hv.slot
    have h8 : t₀ / 4 = s := by omega
    obtain ⟨a, b⟩ := D.at_once h6 (Or.inl (by omega)) hv lead hj (by have := D.rounds.near; have := hs.2.1; omega) (h8 ▸ hs.2.1)
    exact ⟨h2.trans a, h2.trans b⟩

/-- **The output is live.** -/
theorem live : (display r head).Live ((writes r).either (outcome r)) life g :=
  fun _ _ _ hs hl _ v m h1 hv hj => D.shows_led hs hl h1 hj hv (hH v m hv)

/-- **What a node confirms early, it shows at once.** -/
theorem atOnce (h0 : h ≤ g) : ShowsAtOnce r head life g := by
  intro v t₀ i₀ w hw hg m hm hv hj
  have h1 : t₀ < (ofLex m).1 ∨ (ofLex m).1 = t₀ ∧ i₀ + 1 ≤ (ofLex m).2 := (Prod.Lex.le_iff.1 hm).imp id fun h => ⟨h.1.symm, h.2⟩
  exact D.at_once hw h1 hv (hH v m hv) hj (h0.trans hj.2.1) hg

end Sure

/-! ## Through an outage -/

section
variable {finals : V → Nat → Set (Nat × B)} {m e s₀ : Nat} {C : B} {enough : B → Set V → Prop} (hx : x.Valid enough) (h : r.Follows) (hk : 2 ≤ k) (hc : 2 ≤ c)
  (runs : Runs k c committee x.rank r.paper (x.record.byAll x.justified enough) x.justified r.knows Set.univ (writes r))
  (G : Given k c committee x.rank (TodayCalls.lim r) r.paper.domain (writes r) r.paper)
include hx h hk hc runs G

omit hx h hk hc runs in
/-- No root is against a block that no lock is against. -/
theorem outage_root {w : Nat} (Th : G.Through m e s₀ w C) {v j} (hj : j < w) {Y : B} (hY : Y ≤ (r.at v (4 * (j + 1) + 2)).known.root) : OneChain C Y := by
  rcases G.law.root v (j + 1) with h0 | ⟨u, i, hi, X, hX, h3⟩
  · exact Or.inr ((hY.trans h0.le).trans bot_le)
  · exact one_down G.chain.tree (Th.fit i (by omega) u X hX) le_rfl (hY.trans h3)

/-- **After an outage a reader shows** what all voted for early enough, once a good slot was counted. -/
theorem outage_shows {v t i j H} (Th : G.Through m e s₀ (j + 1) C) (good : ∀ i, e ≤ i → i ≤ j → (Oc r).good i) (hj : e < j) (hs : s₀ + 2 ≤ j) (hA : ∀ i, s₀ < i → i ≤ j + 1 → (Oc r).AllVoteFor i C)
    (R : Reader r v t i j) (hH : Leads r v t i j H) (keep : C ≤ memo r v t i ∨ C ≤ (r.within v t i).known.root) (mem : memo r v t i ∈ (r.within v t i).known.chains) : C ≤ kept r v t i ∧ C ≤ H := by
  obtain ⟨t1, t2⟩ := R.slot
  have hg := grows_count (r := r) (v := v) (t := t) (i := i) (j := j) t2
  have root : OneChain C (r.within v t i).known.root := outage_root G Th (Nat.lt_succ_self j) hg.2
  have quick : ∀ {u} {w : Write V B}, w ∈ (writes r).all u (j + 1) → OneChain C w.block := fun {u w} hw =>
    let ⟨y, hy, h3⟩ := (G.sound (j + 1)).voted u w hw
    G.chain.tree _ _ _ (hA _ (by omega) le_rfl y hy) h3
  constructor
  · rcases root with h1 | h1
    · exact h1.trans (root_le_orRoot _ _ _)
    · unfold kept orRoot
      rcases keep with h2 | h2
      · rw [ite_eq_left ⟨mem, h1.trans h2⟩]; exact h2
      · exact h2.trans (root_le_orRoot _ _ _)
  have fits : Fits r v t i C := by
    refine ⟨root, fun hC => ?_, fun L hL => ?_⟩
    · refine fits_under hx runs (T := 4 * j + 6) ((fine (r := r) v t).2 i).sane hg.1 hC root (fun u t' ht Y hY => ?_) fun u t' ht => ?_
      · have early : ∀ {n} {y : Write V B}, n ≤ j + 1 → y ∈ (writes r).all u n → Y ≤ y.block → OneChain C Y := fun {n y} h2 hy h3 => by
          rcases h2.lt_or_eq with h4 | rfl
          · exact Th.quick h4 ⟨u, y, hy, h3⟩
          · exact one_down G.chain.tree (quick hy) le_rfl h3
        rcases hY with (⟨h2, X, hX, h3⟩ | ⟨h2, y, hy, h3⟩) | ⟨h2, y, hy, h3⟩
        · exact one_down G.chain.tree (Th.fit ((t' - 2) / 4) (by omega) u X (Or.inl hX)) le_rfl h3
        · exact early (by omega) hy h3
        · exact early (by omega) hy h3
      · exact outage_root G Th (v := u) (Nat.lt_succ_self j) (at_later h u (by omega)).2.2
    · have old : ∀ {n} {M : Lock B}, n ≤ j → M ∈ (stk r v n).older ∨ M ∈ (stk r v n).recent → OneChain C M.block := fun hn hM => Th.fit _ (by omega) v _ (stock_holds hM)
      rcases Sure.lock_source h hk hc R L hL with ⟨-, M, hM, h1⟩ | ⟨-, w, hw, h1⟩ | ⟨p, rfl, ⟨M, hM, h1⟩ | ⟨M, hM, h1⟩ | ⟨w, hw, h1⟩ | ⟨R', hR, h1⟩⟩
      · refine one_down G.chain.tree ?_ le_rfl h1
        obtain hM | hM := hM
        · exact old le_rfl hM
        · rw [stock_new] at hM; exact hM.elim
      · exact one_down G.chain.tree (quick hw) le_rfl h1
      · obtain ⟨N, hN, h2, -⟩ := after_older M hM
        exact one_down G.chain.tree (old (Nat.le_succ p) (Or.inl hN)) le_rfl (h1.trans h2)
      · exact one_down G.chain.tree (old (Nat.le_succ p) (Or.inr hM)) le_rfl h1
      · exact one_down G.chain.tree (Th.quick (by omega) ⟨v, w, hw, le_rfl⟩) le_rfl h1
      · obtain ⟨qr, hq⟩ := uncontestedReads G.counts G.domain G.knows G.finite G.chain G.law
        have gp := (good p (by omega) (by omega)).1
        exact G.chain.tree _ _ _ (result_has G.chain G.counted qr gp.toOnTime (hA p (by omega) (by omega)) (Th.uncontested (by omega)) hR) h1
  rcases root with h1 | h1
  · exact h1.trans hH.root
  obtain ⟨h2, h3⟩ := R.majority h (good j hj.le le_rfl).1.toOnTime (hA j (by omega) (by omega)) h1
  exact hH.passes C h2 fits (Or.inl h3)
end

namespace Sure
variable {enough : B → Set V → Prop} (D : Sure r k 0 0) {head : V → Moment → B} (hH : LeadsAll r head)
  (runs : Runs k c committee x.rank r.paper (x.record.byAll x.justified enough) x.justified r.knows Set.univ (writes r))
include D runs

/-- **What a node confirmed or saw early enough before an outage**: where it was solid. -/
theorem solid_before {m : Nat} (st : ∀ i < m, (Oc r).Settled k 0 i) {u t₀ i₀ C} (h1 : t₀ / 4 + 1 + k ≤ m) (h2 : C ≤ kept r u t₀ i₀) :
    ∃ s₀ ≤ t₀ / 4, Car r s₀ C ∨ r.paper.Found s₀ C := by
  have hj : slotAt t₀ ≤ t₀ / 4 := by unfold slotAt; omega
  have hs := st (slotAt t₀) (by omega)
  have ht : t₀ ≤ 4 * slotAt t₀ + 5 := by unfold slotAt; omega
  rcases D.source_of hs ht h2 fun _ i hi _ => st i (by omega) with h3 | h3 | ⟨t₁, i₁, w, hw, h4, h5, h3⟩
  · exact ⟨_, hj, Or.inl ((D.rounds.round _ hs).down (h3.trans (D.at_count ht).2) ((D.rounds.round _ hs).root u _ le_rfl))⟩
  · exact ⟨_, hj, Or.inl (Or.inl h3)⟩
  · exact ⟨t₁ / 4, by omega, Or.inl (Or.inr (quickly_down h3 (quick D hw)))⟩

/-- **What a reader showed early enough before an outage, every reader shows** once a good slot after it was counted. -/
theorem after_outage (hx : x.Valid enough) {m e : Nat} (O : (Oc r).Outage k k m e) {u t₀ i₀ C} (h1 : t₀ / 4 + 1 + k ≤ m) (h2 : C ≤ kept r u t₀ i₀) {v t i j H} (h5 : e < j)
    (good : ∀ i, e ≤ i → i ≤ j → (Oc r).good i) (h7 : Reader r v t i j) (lead : Leads r v t i j H) : C ≤ kept r v t i ∧ C ≤ H := by
  have G := D.rounds.given
  have ht := G.chain.tree
  have short := O.short
  have settled : ∀ i < m, (Oc r).Settled k 0 i := fun i hi => ⟨fun j _ b => O.before j (by omega), Nat.zero_le i, Or.inl rfl⟩
  obtain ⟨s₀, hs, hC⟩ := D.solid_before runs settled h1 h2
  obtain ⟨all, thr, armed⟩ := G.outage_solid O (by omega : s₀ + k + 1 ≤ m) hC
  have k2 := D.two.1
  obtain ⟨p, rfl⟩ : ∃ p, j = p + 1 := ⟨j - 1, by omega⟩
  have Th := thr (p + 1 + 1) fun i a b => good i a (by omega)
  have hA : ∀ i, s₀ < i → i ≤ p + 1 + 1 → (Oc r).AllVoteFor i C := fun i a b => all i a fun j c d => good j c (by omega)
  have t1 := h7.slot
  have hv : v ∈ r.upTo p 6 := h7.last (Nat.succ_pos p)
  have quick : ∀ {w : Write V B}, w ∈ (writes r).all v (p + 1 + 1) → OneChain C w.block := fun {w} hw =>
    let ⟨x, hx, h3⟩ := (G.sound (p + 1 + 1)).voted v w hw
    ht _ _ _ (hA _ (by omega) le_rfl x hx) h3
  -- the last count confirmed it
  have conf : r.paper.Confirms (Wd r) v p C := by
    obtain ⟨qr, hq⟩ := uncontestedReads G.counts G.domain G.knows G.finite G.chain G.law
    have hgp := (good p (by omega) (by omega)).1
    have hu : r.paper.Uncontested (Wd r) (p + 1) C := Th.uncontested (by omega)
    refine ⟨in_output G.chain G.counted qr hgp.toOnTime (hA p (by omega) (by omega)) (hq ▸ hu) (Chain.root_one G.chain qr hu v) (Or.inl hv), fun X hX => ?_⟩
    rcases vetoes_from hX with ⟨Y, hY, h3⟩ | ⟨E, hE, h3⟩
    · exact one_down ht (Th.fit p (by omega) v Y hY) le_rfl h3
    · obtain ⟨x, hx, h4⟩ := (G.sound (p + 1)).voted v E hE
      exact ht _ _ _ (hA (p + 1) (by omega) (by omega) x hx) (h3.trans h4)
  have hle : 4 * p + 6 < t ∨ t = 4 * p + 6 ∧ 0 ≤ i := by omega
  have grow := later_moment (r := r) (v := v) (t := 4 * p + 6) (i := 0) hle
  have root : OneChain C (r.within v t i).known.root := outage_root G Th (v := v) (Nat.lt_succ_self (p + 1)) (D.at_count t1.2).2
  refine outage_shows hx D.follows D.two.1 D.two.2 runs G Th good h5 (by omega) hA h7 lead ?_ (D.rec_mem v _ _)
  rcases D.count_rec ((confirms_iff D.follows D.two.1 D.two.2 D.tree).2 conf) with h3 | h3
  · exact Or.inr (h3.trans grow.2)
  rcases root with h4 | h4
  · exact Or.inr h4
  refine Or.inl (D.rec_keep (t₀ := 4 * p + 6) (i₀ := 0) h3 _ _ hle h4 (fun t' i' w hw a b => ?_) fun s R a b _ => by omega)
  have h8 := confirmed_time hw
  have := confirmed_mem hw
  rw [show t' / 4 = p + 1 + 1 by omega] at this
  exact quick this

/-- **In an outage all vote for what a reader showed early enough before it.** Slot `e` is the last that the outage reaches. -/
theorem votes_in_outage {m e : Nat} (O : (Oc r).Outage k k m e) {u t₀ i₀ C} (h1 : t₀ / 4 + 1 + k ≤ m) (h2 : C ≤ kept r u t₀ i₀) : (Oc r).AllVoteFor e C := by
  have short := O.short
  obtain ⟨s₀, hs, hC⟩ := D.solid_before runs (fun i hi => ⟨fun j _ b => O.before j (by omega), Nat.zero_le i, Or.inl rfl⟩) h1 h2
  exact (D.rounds.given.outage_solid O (by omega : s₀ + k + 1 ≤ m) hC).1 e (by omega) fun i a b => by omega

include hH in
/-- **The output survives an outage.** -/
theorem survives (hx : x.Valid enough) : (display r head).Survives ((writes r).either (outcome r)) k k := by
  intro m e u m₀ C O h1 h2
  have O : (Oc r).Outage k k m e := ⟨O.before, O.last, O.short, O.binds, by
    have := O.stayed
    exact fun s h3 h4 v hv i h5 h6 h7 => Or.inl (this s h3 h4 v hv i h5 h6 h7)⟩
  have G := D.rounds.given
  have ht := G.chain.tree
  have short := O.short
  have settled : ∀ i < m, (Oc r).Settled k 0 i := fun i hi => ⟨fun j _ b => O.before j (by omega), Nat.zero_le i, Or.inl rfl⟩
  have h1 : (ofLex m₀).1 / 4 + 1 + k ≤ m := h1
  obtain ⟨s₀, hs, hC⟩ := D.solid_before runs settled h1 h2.1
  obtain ⟨all, thr, armed⟩ := G.outage_solid O (by omega : s₀ + k + 1 ≤ m) hC
  have k2 := D.two.1
  constructor
  · -- after the first good slot
    exact fun v m' h5 h6 h7 => D.after_outage runs hx O h1 h2.1 h5 (fun i a b => h6 i a b) h7 (hH v m' h7)
  · -- during the outage
    intro v ha m' h5 h6 h7 E hE
    have h5 : m < slotAt (ofLex m').1 := h5
    have h6 : slotAt (ofLex m').1 ≤ e := h6
    have h7 : (ofLex m').1 / 4 + 1 ≤ e + 1 := h7
    have t2 : (ofLex m').1 ≤ 4 * slotAt (ofLex m').1 + 5 := by unfold slotAt; omega
    have Th := thr (e + 1) fun i a b => by omega
    have hE : E ≤ kept r v (ofLex m').1 (ofLex m').2 := hE.1
    rcases of_kept hE with h3 | ⟨h3, -⟩
    · exact outage_root G Th (v := v) (by omega) (h3.trans (D.at_count t2).2)
    rcases D.rec_from v (ofLex m').1 (ofLex m').2 with h4 | ⟨i, hi, h4⟩ | ⟨t₁, i₁, w, hw, h8, h4⟩
    · exact Or.inr ((h3.trans h4.le).trans bot_le)
    · refine one_down ht ?_ le_rfl h3
      have hP := (confirms_iff D.follows D.two.1 D.two.2 D.tree).1 h4
      rcases Nat.lt_or_ge i m with h8 | h8
      · exact D.rounds.kn_one (settled s₀ (by omega)) (settled i h8) (Or.inl hC) (Or.inl (D.count_known (settled i h8) h4))
      · obtain ⟨qr, hq⟩ := uncontestedReads G.counts G.domain G.knows G.finite G.chain G.law
        obtain ⟨⟨R, hR, hRR⟩, hv⟩ := hP
        rcases armed v (fun i a b => Or.inl (ha i a b)) i h8 (by unfold slotAt at h6; omega) with low | ⟨X, hX, hCX⟩
        · exact ht _ _ R ((low.trans (G.chain.climbs v _ _ (by omega))).trans (output_root qr hR)) hRR
        · exact (hv X hX).elim (fun h1 => ht _ _ X hCX h1) fun h1 => Or.inl (hCX.trans h1)
    · exact one_down ht (Th.quick (by omega) (quick D hw)) le_rfl (h3.trans h4.le)

end Sure

end Consensus.Layers.Optimistic.Link

namespace Consensus.Layers.Optimistic

open Chain Finality Framed Node TodayCalls Link

section
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V} {x : Text V B} {r : TodayCalls.Run (nodes k c committee x)} {finals : V → Nat → Set (Nat × B)}
  {honest : Nat → Set V} {enough : B → Set V → Prop}

/-- **What users see of nodes that confirm early**, from a good start. -/
theorem show_of (hk : 2 ≤ k) (hc : 2 ≤ c) (hx : x.Valid enough) (h : r.Follows) (ha : Assumed r committee finals enough) (hq : NodesBacked r committee honest enough)
    (few : Chain.FewOthers (fun _ A => A.ncard) committee r.others) {head : V → Moment → B} (hH : LeadsAll r head) :
    (display r head).Guarantees ((writes r).either (outcome r)) k k (outages := True) ∧ ShowsAtOnce r head k 0 := by
  have D := sure_start hk hc hx h ha hq few
  have := ha.someone
  have runs := (quickNodesRun V B k c committee x r finals _ _ hk hc hx h ha hq).1.toRuns
  have st : ∀ {j s}, (Oc r).Settled k 0 j → s ≤ j → (Oc r).Settled k 0 s := fun hj hs => ⟨fun i a b => hj.1 i a (by omega), Nat.zero_le _, Or.inl rfl⟩
  exact ⟨⟨D.safe hH le_rfl fun v m C _ hv hj hC => D.source_of hj (Reader.slot hv).2 hC.1 fun _ s hs _ => st hj hs, D.hasAll hH, D.live hH, fun _ => D.survives hH runs hx⟩, D.atOnce hH le_rfl⟩

/-- **And once the chain is renewed.** -/
theorem showAgain_of (hk : 2 ≤ k) (hc : 2 ≤ c) (hx : x.Valid enough) (h : r.Follows) (ha : Assumed r committee finals enough) (hq : NodesBacked r committee honest enough) {g H a : Nat}
    (few : Chain.FewOthers (fun _ A => A.ncard) committee r.others g) (hfew : x.record.Sole x.justified enough) (hren : NodesRenewed r g H a) {head : V → Moment → B} (hH : LeadsAll r head) :
    (display r head).Recovered ((writes r).either (outcome r)) a ∧ ShowsAtOnce r head 1 (a + 1) := by
  obtain ⟨D, ga⟩ := sure_renewed hk hc hx h ha hq few hfew hren
  refine ⟨⟨D.hasAll hH, D.live hH, fun p X hX => D.safe hH (by have := hX.1.2.1; omega) fun v m C h1 hv hj hC => ?_⟩, fun v t₀ i₀ w hw hg m hm hv hj => ?_⟩
  · obtain ⟨hp, hall, hnew⟩ := hX
    have hp : (Oc r).Settled 1 a p := hp
    obtain ⟨n, e⟩ : ∃ n, slotAt (ofLex m).1 = n + 1 := ⟨slotAt (ofLex m).1 - 1, by omega⟩
    have hn : (Oc r).Settled 1 a n := D.rounds.between hp hj (by omega) (by omega)
    have lead := hH v m hv
    have hv : Reader r v (ofLex m).1 (ofLex m).2 (slotAt (ofLex m).1) := hv
    have hj' := hj
    have hv' := hv
    rw [e] at lead hv' hj'
    -- the last count, or an early confirmation, gave the node the new block
    have hXk : X ≤ Link.kept r v (ofLex m).1 (ofLex m).2 := by
      rcases hall n (by omega) (fun i a b => hn.1 i (by have := hp.2.1; omega) b) v (hv'.last (Nat.succ_pos n)) with h1 | ⟨w, hw, h1⟩
      · exact (D.shows_all hv' lead hj' hn (Or.inr h1)).1
      · obtain ⟨t₀, i₀, h4, h5, h6⟩ := all_from hw
        have := hv'.slot
        exact h1.trans (D.at_once h6 (Or.inl (by omega)) hv' lead hj' (by have := hn.2.1; omega) (by have := hn.2.1; omega)).1
    refine D.source_of hj hv.slot.2 hC.1 fun e' i hi ho => D.rounds.between hp hj (hnew v i ?_) hi
    have hXk : X ≤ memo r v (ofLex m).1 (ofLex m).2 := e' ▸ hXk
    refine ho.imp (fun h => ⟨h.1, ?_⟩) fun ⟨w, hw, h⟩ => ⟨w, hw, hXk.trans h.le⟩
    rcases h.2 with ⟨R, h4, h5, h6⟩ | ⟨h4, h5⟩
    · exact Or.inl ⟨R, h4, hXk.trans h5, fun Y hY => one_down D.rounds.given.chain.tree (h6 Y hY) hXk le_rfl⟩
    · exact Or.inr ⟨h4, hXk.trans h5⟩
  · have h1 : t₀ < (ofLex m).1 ∨ (ofLex m).1 = t₀ ∧ i₀ + 1 ≤ (ofLex m).2 := (Prod.Lex.le_iff.1 hm).imp id fun h => ⟨h.1.symm, h.2⟩
    have hj : (Oc r).Settled 1 (a + 1) (slotAt (ofLex m).1) := hj
    have hge := hj.2.1
    exact D.at_once hw h1 hv (hH v m hv) ⟨fun i b1 b2 => (Nat.lt_or_ge a i).elim (fun h => hj.1 i h b2) fun h => by rwa [show i = a by omega], by omega, by omega⟩ hge (by omega)

/-- For a fixed set both follow. -/
theorem nodesShow : NodesShow V B k c := fun _ _ _ _ _ hk hc hx h ha hq few hH => show_of hk hc hx h ha (ha.backed hx h hq) few hH
theorem nodesShowAgain : NodesShowAgain V B k c := fun _ _ _ _ _ _ _ _ hk hc hx h ha hq few hfew hren hH =>
  showAgain_of hk hc hx h ha (ha.backed hx h hq) few (hx.rules.sole hfew) hren hH
end

end Consensus.Layers.Optimistic

set_option linter.style.whitespace false

/-- info: 'Consensus.Layers.Optimistic.nodesShow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Optimistic.nodesShow

/-- info: 'Consensus.Layers.Optimistic.nodesShowAgain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Optimistic.nodesShowAgain
end

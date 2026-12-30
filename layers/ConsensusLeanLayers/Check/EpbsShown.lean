module
public import ConsensusLeanLayers.Check.QuickRecord
public import ConsensusLeanLayers.Optimistic.Moments

public section

/-! # What users see of nodes that confirm early, for any way to find a head

Not part of the design and not measured. `Check/NodesShown` proves this for the nodes of today's
Goldilocks. Here nodes can be asked at moments of any ordered type, and `step` says in which delay a
moment lies. `Seen` says what is used of the nodes: how their record moves, and which blocks their
head cannot miss. `Viewed` adds what is used of the run: each settled slot is a round, as it is from
a good start and after a renewal (`Check/QuickRecord`). -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Optimistic

open Chain Finality Framed Relation

variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V} {way : Way V B} {Φ : V → Nat → Limits B} {dom : V → Nat → Set B} {q : Quick V B} {r : Run V B}
  {T : Type} [Preorder T] {d : Display V B T} {step : T → Nat} {early : V → T → Nat → Write V B → Prop} {free : V → T → B → Prop}

/-- **Nothing that matters for node `v` in slot `j` is against `C`**: no lock that somebody held in this slot or before, nothing that somebody confirmed early in the next slot, and not the last result of the node. -/
structure Unhindered (P : Parts V B) (q : Quick V B) (r : Run V B) (v : V) (j : Nat) (C : B) : Prop where
  holds : ∀ u, ∀ t ≤ j, ∀ X ∈ P.holds r u t, OneChain C X
  quick : ∀ u, ∀ w ∈ q.all u (j + 1), OneChain C w.block
  last : ∀ m R, m + 1 = j → r.result v m = some R → OneChain C R

/-- **What is used of the nodes.** `early v i s w` says that node `v` has written `w` in slot `s` by moment `i`, and `free v i C` that at moment `i` neither a live lock of node `v` nor finality is against `C`. -/
structure Seen (P : Parts V B) (Φ : V → Nat → Limits B) (q : Quick V B) (r : Run V B) (d : Display V B T) (step : T → Nat) (early : V → T → Nat → Write V B → Prop) (free : V → T → B → Prop) : Prop where
  slot : ∀ i, d.slot i = slotAt (step i)
  next : ∀ i, d.next i = step i / 4 + 1
  mono : ∀ i i', i ≤ i' → step i ≤ step i'
  climbs : ∀ v i i', i ≤ i' → d.root v i ≤ d.root v i'
  below : ∀ v i j, step i ≤ 4 * j + 5 → d.root v i ≤ (Φ v (4 * j + 6)).root
  above : ∀ v i m, d.reads v i → 4 * m + 6 ≤ step i → (Φ v (4 * m + 6)).root ≤ d.root v i
  awake : ∀ v i, d.reads v i → 0 < slotAt (step i) → v ∈ r.awake (slotAt (step i) - 1)
  mem : ∀ v i, d.record v i ∈ d.has v i
  written : ∀ v i s w, early v i s w → w ∈ q.all v s ∧ s ≤ step i / 4
  later : ∀ v i i' s w, i ≤ i' → early v i s w → early v i' s w
  all : ∀ v i s, ∀ w ∈ q.all v s, 4 * s + 2 ≤ step i → early v i s w
  source : ∀ v i, d.record v i = ⊥ ∨ (∃ s, 4 * s + 6 ≤ step i ∧ r.Confirms P v s (d.record v i)) ∨ ∃ s w, early v i s w ∧ d.record v i = w.block
  /-- A part of the record stays, if nothing that the node confirms from then on is against it. -/
  keep : ∀ v C i₀ i, i₀ ≤ i → C ≤ d.record v i₀ → d.root v i ≤ C → (∀ s w, early v i s w → step i₀ ≤ 4 * s + 1 → OneChain C w.block) →
    (∀ s R, step i₀ ≤ 4 * s + 6 → 4 * s + 6 ≤ step i → r.Confirms P v s R → OneChain C R) → C ≤ d.record v i
  /-- What a count confirms gets into the record, unless it is part of the root already. -/
  counts : ∀ v s C i, r.Confirms P v s C → d.reads v i → 4 * s + 6 ≤ step i → d.root v i ≤ C → (∀ s' w, early v i s' w → s < s' → OneChain C w.block) →
    (∀ s' R, s < s' → 4 * s' + 6 ≤ step i → r.Confirms P v s' R → OneChain C R) → C ≤ d.root v i ∨ C ≤ d.record v i
  /-- So does what is confirmed early. -/
  writes : ∀ v s w C i, early v i s w → C ≤ w.block → d.root v i ≤ C → (∀ s' w', early v i s' w' → s ≤ s' → OneChain C w'.block) →
    (∀ s' R, s ≤ s' + 1 → 4 * s' + 6 ≤ step i → r.Confirms P v s' R → OneChain C R) → C ≤ d.record v i
  above' : ∀ v i, d.reads v i → d.root v i ≤ d.head v i
  /-- The head has what all voted for in its slot. -/
  headAll : ∀ v i C, d.reads v i → r.OnTime P.toCount (slotAt (step i)) → (r.outcome P).AllVoteFor (slotAt (step i)) C → d.root v i ≤ C → free v i C → C ≤ d.head v i
  /-- And what the node confirmed early in this slot or the next one. -/
  headOwn : ∀ v i s w, d.reads v i → early v i s w → s = slotAt (step i) ∨ s = slotAt (step i) + 1 → d.root v i ≤ w.block → free v i w.block → w.block ≤ d.head v i

/-- **What is used of a run**, for its settled slots. -/
structure Viewed (k c : Nat) (committee : Nat → Set V) (way : Way V B) (Φ : V → Nat → Limits B) (dom : V → Nat → Set B) (q : Quick V B) (r : Run V B) (d : Display V B T) (step : T → Nat) (early : V → T → Nat → Write V B → Prop) (free : V → T → B → Prop) (life g h : Nat) (lo : Nat := 0) : Prop extends
    Rounds k c committee way Φ dom q r life g h lo where
  seen : Seen (wider k c committee way Φ dom q) Φ q r d step early free
  /-- Nothing is against what is known. -/
  frees : ∀ v i C, d.reads v i → h ≤ slotAt (step i) → (q.outcome (wider k c committee way Φ dom q) r).Settled life g (slotAt (step i)) → Kn (wider k c committee way Φ dom q) q r (slotAt (step i)) C → free v i C
  /-- The count before the first settled slot confirms nothing against what the node confirmed early in this slot. -/
  first : ∀ v m w R, g = m + 1 → (q.outcome (wider k c committee way Φ dom q) r).Settled life g g → w ∈ q.all v g → r.Confirms (wider k c committee way Φ dom q) v m R → OneChain w.block R

namespace Viewed

theorem step_le (i : T) : step i ≤ 4 * slotAt (step i) + 5 := by unfold slotAt; omega

omit [Finite V] in
theorem of_kept {v : V} {i : T} {C : B} (h1 : C ≤ d.kept v i) : C ≤ d.root v i ∨ C ≤ d.record v i := by
  rcases orRoot_cases (d.has v i) (d.root v i) (d.record v i) with ⟨-, e⟩ | ⟨-, e⟩
  · exact Or.inr (h1.trans e.le)
  · exact Or.inl (h1.trans e.le)

variable {life g h lo : Nat} (D : Viewed k c committee way Φ dom q r d step early free life g h lo) [works : way.Works k c committee Φ dom q r]
include D

theorem kept_of {v : V} {i : T} {C : B} (h1 : C ≤ d.root v i ∨ d.root v i ≤ C ∧ C ≤ d.record v i) : C ≤ d.kept v i := by
  rcases h1 with h1 | ⟨h1, h2⟩
  · exact h1.trans (root_le_orRoot _ _ _)
  · unfold Display.kept orRoot
    rw [ite_eq_left ⟨D.seen.mem v i, h1.trans h2⟩]
    exact h2
theorem root_known {v : V} {i : T} {j : Nat} (hj : (q.outcome (wider k c committee way Φ dom q) r).Settled life g j) (hi : step i ≤ 4 * j + 5) : Kn (wider k c committee way Φ dom q) q r j (d.root v i) :=
  Or.inl (Or.inl ((D.round j hj).down (D.seen.below v i j hi) ((D.round j hj).root v (4 * j + 6) (by omega))))

/-- What is known is on one chain with whatever a node writes or confirms in settled slots. -/
theorem one_quick {n j s : Nat} {C : B} (hn : (q.outcome (wider k c committee way Φ dom q) r).Settled life g n) (hj : (q.outcome (wider k c committee way Φ dom q) r).Settled life g j) (hC : Kn (wider k c committee way Φ dom q) q r n C) (h1 : g ≤ s) (hs : s ≤ j + 1) {v : V} {w : Write V B} (hw : w ∈ q.all v s) : OneChain C w.block := by
  rcases hs.lt_or_eq with h | rfl
  · exact D.kn_one hn (D.ok hj h1 (by omega)) hC (Or.inl (Or.inl (Or.inr ⟨v, w, hw, le_rfl⟩)))
  · exact D.kn_one hn hj hC (Or.inr ⟨v, w, hw, le_rfl⟩)
theorem one_count {n j s : Nat} {C R : B} (hn : (q.outcome (wider k c committee way Φ dom q) r).Settled life g n) (hj : (q.outcome (wider k c committee way Φ dom q) r).Settled life g j) (hC : Kn (wider k c committee way Φ dom q) q r n C) (h1 : g ≤ s) (hs : s ≤ j) {v : V} (hR : r.Confirms (wider k c committee way Φ dom q) v s R) : OneChain C R :=
  have hs := D.ok hj h1 hs
  D.kn_one hn hs hC (Or.inl ((D.round s hs).confirmed hR))

/-- **What is known and in the record stays**, if the record is from a settled slot. -/
theorem stays {v : V} {C : B} {n j : Nat} {i₀ i : T} (hn : (q.outcome (wider k c committee way Φ dom q) r).Settled life g n) (hj : (q.outcome (wider k c committee way Φ dom q) r).Settled life g j) (hi : step i ≤ 4 * j + 5) (hC : Kn (wider k c committee way Φ dom q) q r n C) (h0 : C ≤ d.record v i₀) (h1 : i₀ ≤ i) (hg : ∀ s, step i₀ ≤ 4 * s + 6 → g ≤ s) : C ≤ d.kept v i := by
  refine D.kept_of ?_
  rcases D.kn_one hn hj hC (D.root_known (v := v) hj hi) with h3 | h3
  · exact Or.inl h3
  · refine Or.inr ⟨h3, D.seen.keep v C i₀ i h1 h0 h3 (fun s w hw h4 => ?_) fun s R h4 h5 hR => D.one_count hn hj hC (hg s h4) (by omega) hR⟩
    obtain ⟨h5, h6⟩ := D.seen.written v i s w hw
    exact D.one_quick hn hj hC (hg s (by omega)) (by omega) h5
theorem keeps_count {v : V} {C : B} {m j : Nat} {i : T} (h0 : (q.outcome (wider k c committee way Φ dom q) r).Settled life g m) (hj : (q.outcome (wider k c committee way Φ dom q) r).Settled life g j) (hi : step i ≤ 4 * j + 5) (hm : 4 * m + 6 ≤ step i) (hv : d.reads v i) (hC : r.Confirms (wider k c committee way Φ dom q) v m C) : C ≤ d.kept v i := by
  have kn : Kn (wider k c committee way Φ dom q) q r m C := Or.inl ((D.round m h0).confirmed hC)
  have := h0.2.1
  refine D.kept_of ?_
  rcases D.kn_one h0 hj kn (D.root_known (v := v) hj hi) with h3 | h3
  · exact Or.inl h3
  · refine (D.seen.counts v m C i hC hv hm h3 (fun s w hw _ => ?_) fun s R _ h5 hR => D.one_count h0 hj kn (by omega) (by omega) hR).imp id fun h => ⟨h3, h⟩
    obtain ⟨h4, h5⟩ := D.seen.written v i s w hw
    exact D.one_quick h0 hj kn (by omega) (by omega) h4
/-- A block that a node wrote is known. -/
theorem write_known {v : V} {C : B} {s j : Nat} {w : Write V B} (hj : (q.outcome (wider k c committee way Φ dom q) r).Settled life g j) (h1 : g ≤ s) (h2 : s ≤ j + 1) (hw : w ∈ q.all v s) (hC : C ≤ w.block) : ∃ n ≤ j, (q.outcome (wider k c committee way Φ dom q) r).Settled life g n ∧ Kn (wider k c committee way Φ dom q) q r n C := by
  rcases h2.lt_or_eq with h | rfl
  · exact ⟨s, by omega, D.ok hj h1 (by omega), Or.inl (Or.inl (Or.inr ⟨v, w, hw, hC⟩))⟩
  · exact ⟨j, le_rfl, hj, Or.inr ⟨v, w, hw, hC⟩⟩
theorem keeps_early {v : V} {C : B} {s j : Nat} {w : Write V B} {i : T} (hj : (q.outcome (wider k c committee way Φ dom q) r).Settled life g j) (hs : g ≤ s) (hi : step i ≤ 4 * j + 5) (hw : early v i s w) (hC : C ≤ w.block) : C ≤ d.kept v i := by
  obtain ⟨h4, h5⟩ := D.seen.written v i s w hw
  obtain ⟨n, -, hn, kn⟩ := D.write_known hj hs (by omega) h4 hC
  refine D.kept_of ?_
  rcases D.kn_one hn hj kn (D.root_known (v := v) hj hi) with h3 | h3
  · exact Or.inl h3
  · refine Or.inr ⟨h3, D.seen.writes v s w C i hw hC h3 (fun s' w' hw' _ => ?_) fun s' R h6 h7 hR => ?_⟩
    · obtain ⟨h4, h5⟩ := D.seen.written v i s' w' hw'
      exact D.one_quick hn hj kn (by omega) (by omega) h4
    · rcases Nat.lt_or_ge s' g with h8 | h8
      · obtain rfl : s = g := by omega
        exact one_down D.given.chain.tree (D.first v s' w R (by omega) (D.ok hj le_rfl hj.2.1) h4 hR) hC le_rfl
      · exact D.one_count hn hj kn h8 (by omega) hR

theorem head_all {v : V} {i : T} {C : B} (hj : (q.outcome (wider k c committee way Φ dom q) r).Settled life g (slotAt (step i))) (hh : h ≤ slotAt (step i)) (hv : d.reads v i) (hC : (r.outcome (wider k c committee way Φ dom q)).AllVoteFor (slotAt (step i)) C) : C ≤ d.head v i := by
  have kn : Kn (wider k c committee way Φ dom q) q r (slotAt (step i)) C := Or.inl (Or.inl (Or.inl hC))
  rcases D.kn_one hj hj kn (D.root_known (v := v) hj (step_le i)) with h3 | h3
  · exact h3.trans (D.seen.above' v i hv)
  · exact D.seen.headAll v i C hv (D.round _ hj).good.toOnTime hC h3 (D.frees v i C hv hh hj kn)
theorem head_own {v : V} {i : T} {s : Nat} {w : Write V B} (hj : (q.outcome (wider k c committee way Φ dom q) r).Settled life g (slotAt (step i))) (hh : h ≤ slotAt (step i)) (hv : d.reads v i) (hw : early v i s w) (hs : s = slotAt (step i) ∨ s = slotAt (step i) + 1) : w.block ≤ d.head v i := by
  have h4 := (D.seen.written v i s w hw).1
  have kn : Kn (wider k c committee way Φ dom q) q r (slotAt (step i)) w.block := by
    rcases hs with rfl | rfl
    · exact Or.inl (Or.inl (Or.inr ⟨v, w, h4, le_rfl⟩))
    · exact Or.inr ⟨v, w, h4, le_rfl⟩
  rcases D.kn_one hj hj kn (D.root_known (v := v) hj (step_le i)) with h3 | h3
  · exact h3.trans (D.seen.above' v i hv)
  · exact D.seen.headOwn v i s w hv hw hs h3 (D.frees v i _ hv hh hj kn)

/-- A reader shows what it confirmed in its last count, and what all voted for there. -/
theorem shows_all {v : V} {i : T} {n : Nat} {C : B} (e : slotAt (step i) = n + 1) (hn : (q.outcome (wider k c committee way Φ dom q) r).Settled life g n) (hj : (q.outcome (wider k c committee way Φ dom q) r).Settled life g (slotAt (step i))) (hv : d.reads v i)
    (hA : (r.outcome (wider k c committee way Φ dom q)).AllVoteFor n C ∨ r.Confirms (wider k c committee way Φ dom q) v n C) : d.Shows v i C := by
  have t2 : 4 * n + 6 ≤ step i := by unfold slotAt at e; omega
  have hw := D.seen.awake v i hv (by omega)
  rw [e, Nat.add_sub_cancel] at hw
  have hc : r.Confirms (wider k c committee way Φ dom q) v n C := hA.elim (fun h => (D.round n hn).confirms h hw) id
  have := hn.2.1
  have := D.near
  exact ⟨D.keeps_count hn hj (step_le i) t2 hv hc, D.head_all hj (by omega) hv (D.solid_all hn hj (by omega) ((D.round n hn).confirmed hc))⟩

/-- **Where a block comes from** that a node shows. -/
@[expose] def Source (P : Parts V B) (r : Run V B) (d : Display V B T) (step : T → Nat) (early : V → T → Nat → Write V B → Prop) (v : V) (i : T) (C : B) : Prop :=
  C ≤ d.root v i ∨ (r.outcome P).AllVoteFor (slotAt (step i)) C ∨ ∃ s w, early v i s w ∧ slotAt (step i) ≤ s ∧ C ≤ w.block

theorem source_known {v : V} {i : T} {C : B} (hj : (q.outcome (wider k c committee way Φ dom q) r).Settled life g (slotAt (step i))) (hC : Source (wider k c committee way Φ dom q) r d step early v i C) : Kn (wider k c committee way Φ dom q) q r (slotAt (step i)) C := by
  rcases hC with hC | hC | ⟨s, w, hw, h1, hC⟩
  · exact Or.inl (Or.inl ((D.round _ hj).down (hC.trans (D.seen.below v i _ (step_le i))) ((D.round _ hj).root v (4 * slotAt (step i) + 6) (by omega))))
  · exact Or.inl (Or.inl (Or.inl hC))
  · obtain ⟨h4, h5⟩ := D.seen.written v i s w hw
    rcases h1.lt_or_eq with h1 | h1
    · obtain rfl : s = slotAt (step i) + 1 := by unfold slotAt at *; omega
      exact Or.inr ⟨v, w, h4, hC⟩
    · exact Or.inl (Or.inl (Or.inr ⟨v, w, h1 ▸ h4, hC⟩))
/-- Each part of what counts comes from there, if the record is from settled slots. -/
theorem source_of {v : V} {i : T} {C : B} (hj : (q.outcome (wider k c committee way Φ dom q) r).Settled life g (slotAt (step i))) (hC : C ≤ d.kept v i)
    (old : d.kept v i = d.record v i → ∀ s, (4 * s + 6 ≤ step i ∧ r.Confirms (wider k c committee way Φ dom q) v s (d.record v i) ∨ ∃ w, early v i s w ∧ d.record v i = w.block) → g ≤ s) : Source (wider k c committee way Φ dom q) r d step early v i C := by
  have hi := step_le (step := step) i
  rcases orRoot_cases (d.has v i) (d.root v i) (d.record v i) with ⟨-, e⟩ | ⟨-, e⟩
  swap
  · exact Or.inl (hC.trans e.le)
  have h1 := hC.trans e.le
  have old := old e
  rcases D.seen.source v i with h2 | ⟨s, h2, h3⟩ | ⟨s, w, hw, h3⟩
  · exact Or.inl ((h1.trans h2.le).trans bot_le)
  · have hs := D.ok hj (old s (Or.inl ⟨h2, h3⟩)) (by omega)
    exact Or.inr (Or.inl (D.solid_all hs hj (by omega) ((D.round s hs).confirmed (Run.closed D.given.chain _ _ _ _ h3 h1))))
  · rcases Nat.lt_or_ge s (slotAt (step i)) with h4 | h4
    · exact Or.inr (Or.inl (D.solid_all (D.ok hj (old s (Or.inr ⟨w, hw, h3⟩)) h4.le) hj h4 (Or.inl (Or.inr ⟨v, w, (D.seen.written v i s w hw).1, h1.trans h3.le⟩))))
    · exact Or.inr (Or.inr ⟨s, w, hw, h4, h1.trans h3.le⟩)

/-- **The output is safe**, if what is shown comes from settled slots. -/
theorem safe {first : Nat} (hf : h ≤ first) (hg : g = 0 ∨ g < first) (src : ∀ u i C, first ≤ slotAt (step i) → d.reads u i → (q.outcome (wider k c committee way Φ dom q) r).Settled life g (slotAt (step i)) → d.Shows u i C → Source (wider k c committee way Φ dom q) r d step early u i C) :
    d.Safe (q.either (way.led r (q.outcome (wider k c committee way Φ dom q) r))) life g first := by
  intro u i C h1 h2 h3 h4
  rw [D.seen.slot] at h1
  have hj : (q.outcome (wider k c committee way Φ dom q) r).Settled life g (slotAt (step i)) := D.seen.slot i ▸ h3
  have hs := src u i C h1 h2 hj h4
  have kn := D.source_known hj hs
  refine ⟨fun v i' C' h5 h6 h7 h8 => ?_, fun i' h5 h6 h7 => ?_, fun v i' h5 h6 h7 => ?_⟩ <;>
    have hj' : (q.outcome (wider k c committee way Φ dom q) r).Settled life g (slotAt (step i')) := D.seen.slot i' ▸ h7
  · exact D.kn_one hj hj' kn (D.source_known hj' (src v i' C' (D.seen.slot i' ▸ h5) h6 hj' h8))
  · have hm := D.seen.mono i i' h5
    have hle : slotAt (step i) ≤ slotAt (step i') := by unfold slotAt; omega
    constructor
    · rcases of_kept h4.1 with h8 | h8
      · exact D.kept_of (Or.inl (h8.trans (D.seen.climbs u i i' h5)))
      · exact D.stays hj hj' (step_le i') kn h8 h5 fun s hs => by unfold slotAt at h1; omega
    · have all := fun hA => D.head_all (C := C) hj' (by omega) h6 hA
      rcases hs with hs | hs | ⟨s, w, hw, h9, hs⟩
      · exact (hs.trans (D.seen.climbs u i i' h5)).trans (D.seen.above' u i' h6)
      · exact all (hle.lt_or_eq.elim (fun h => D.solid_all hj hj' h (Or.inl (Or.inl hs))) fun h => h ▸ hs)
      · obtain ⟨h10, h11⟩ := D.seen.written u i s w hw
        rcases Nat.lt_or_ge s (slotAt (step i')) with h12 | h12
        · exact all (D.solid_all (D.ok hj' (hj.2.1.trans h9) h12.le) hj' h12 (Or.inl (Or.inr ⟨u, w, h10, hs⟩)))
        · exact hs.trans (D.head_own hj' (by omega) h6 (D.seen.later u i i' s w h5 hw) (by unfold slotAt at *; omega))
  · rw [D.seen.next, D.seen.slot] at h5
    obtain ⟨n, e⟩ : ∃ n, slotAt (step i') = n + 1 := ⟨slotAt (step i') - 1, by omega⟩
    have h13 : slotAt (step i) < n := by unfold slotAt at *; omega
    have hn : (q.outcome (wider k c committee way Φ dom q) r).Settled life g n := D.between hj hj' h13.le (by omega)
    refine D.shows_all e hn hj' h6 (Or.inl ?_)
    rcases hs with hs | hs | ⟨s, w, hw, h9, hs⟩
    · exact D.solid_all hj hn h13 (Or.inl ((D.round _ hj).down (hs.trans (D.seen.below u i _ (step_le i))) ((D.round _ hj).root u (4 * slotAt (step i) + 6) (by omega))))
    · exact D.solid_all hj hn h13 (Or.inl (Or.inl hs))
    · obtain ⟨h10, h11⟩ := D.seen.written u i s w hw
      exact D.solid_all (D.ok hn (hj.2.1.trans h9) (by omega)) hn (by omega) (Or.inl (Or.inr ⟨u, w, h10, hs⟩))

/-- **What a node confirms early, it shows at once.** -/
theorem atOnce {v : V} {s : Nat} {C : B} (hs : (q.outcome (wider k c committee way Φ dom q) r).Settled life g s) (hh : h ≤ s) (hC : q.Shows v s C) {i : T} (h1 : s ≤ slotAt (step i)) (hv : d.reads v i) (hj : (q.outcome (wider k c committee way Φ dom q) r).Settled life g (slotAt (step i))) : d.Shows v i C := by
  obtain ⟨w, hw, hC⟩ := hC
  obtain ⟨m, rfl⟩ := D.given.start ⟨v, w, hw, hC⟩
  have he := D.seen.all v i (m + 1) w hw (by unfold slotAt at h1; omega)
  refine ⟨D.keeps_early hj hs.2.1 (step_le i) he hC, ?_⟩
  rcases h1.lt_or_eq with h3 | h3
  · exact D.head_all hj (hh.trans h1) hv (D.solid_all hs hj h3 (Or.inl (Or.inr ⟨v, w, hw, hC⟩)))
  · exact hC.trans (D.head_own hj (hh.trans h1) hv he (Or.inl h3))

/-- **What a node writes is part of what it shows from that moment on**, also before the votes of this slot give the head. -/
theorem atWrite {v : V} {i : T} {s : Nat} {w : Write V B} {C : B} (hj : (q.outcome (wider k c committee way Φ dom q) r).Settled life g (slotAt (step i))) (hh : h ≤ slotAt (step i)) (hv : d.reads v i) (hw : early v i s w) (hs : s = slotAt (step i) ∨ s = slotAt (step i) + 1) (hC : C ≤ w.block) : d.Shows v i C := by
  have := hj.2.1
  exact ⟨D.keeps_early hj (by omega) (step_le i) hw hC, hC.trans (D.head_own hj hh hv hw hs)⟩

/-- **What all voted for in a slot, every reader shows** once it has counted the slot. -/
theorem shows_voted {v : V} {i : T} {n : Nat} {C : B} (hn : (q.outcome (wider k c committee way Φ dom q) r).Settled life g n) (hA : (r.outcome (wider k c committee way Φ dom q)).AllVoteFor n C) (h1 : n < slotAt (step i)) (hv : d.reads v i)
    (hj : (q.outcome (wider k c committee way Φ dom q) r).Settled life g (slotAt (step i))) : d.Shows v i C := by
  obtain ⟨m, e⟩ : ∃ m, slotAt (step i) = m + 1 := ⟨slotAt (step i) - 1, by omega⟩
  have hm := D.between hn hj (show n ≤ m by omega) (by omega)
  refine D.shows_all e hm hj hv (Or.inl ?_)
  rcases (show n ≤ m by omega).lt_or_eq with h2 | rfl
  · exact D.solid_all hn hm h2 (Or.inl (Or.inl hA))
  · exact hA

/-- **The output has all that was confirmed**, at a count or early. -/
theorem hasAll : d.HasAll (q.either (way.led r (q.outcome (wider k c committee way Φ dom q) r))) life g := by
  intro s u C hs hC v i h1 hv h2 h3
  have hs : (q.outcome (wider k c committee way Φ dom q) r).Settled life g s := hs
  have hj : (q.outcome (wider k c committee way Φ dom q) r).Settled life g (slotAt (step i)) := D.seen.slot i ▸ h2
  rw [D.seen.slot] at h1 h3
  obtain ⟨n, e⟩ : ∃ n, slotAt (step i) = n + 1 := ⟨slotAt (step i) - 1, by omega⟩
  have hn : (q.outcome (wider k c committee way Φ dom q) r).Settled life g n := D.between hs hj (by omega) (by omega)
  have kn : Carried (wider k c committee way Φ dom q) q r s C ∨ r.Found s C := hC.elim (fun h => (D.round s hs).confirmed h) fun ⟨w, hw, h⟩ => Or.inl (Or.inr ⟨u, w, hw, h⟩)
  rcases Nat.lt_or_ge s n with h4 | h4
  · exact D.shows_all e hn hj hv (Or.inl (D.solid_all hs hn h4 kn))
  obtain rfl : s = n := by omega
  rcases h3.resolve_left (by omega) with h3 | ⟨w, hw, h⟩
  · exact D.shows_all e hn hj hv (Or.inr h3)
  · have := D.near
    have := hs.2.1
    obtain ⟨m, rfl⟩ := D.given.start ⟨v, w, hw, h⟩
    exact ⟨D.keeps_early hj hs.2.1 (step_le i) (D.seen.all v i _ w hw (by unfold slotAt at h1; omega)) h, D.head_all hj (by omega) hv (D.solid_all hs hj h1 kn)⟩

/-- **The output is live.** -/
theorem live : d.Live (q.either (way.led r (q.outcome (wider k c committee way Φ dom q) r))) life g := by
  intro s p Q h1 h2 _ v i h4 hv h5
  have h1 : (q.outcome (wider k c committee way Φ dom q) r).Settled life g s := h1
  have hj : (q.outcome (wider k c committee way Φ dom q) r).Settled life g (slotAt (step i)) := D.seen.slot i ▸ h5
  rw [D.seen.slot] at h4
  obtain ⟨n, e⟩ : ∃ n, slotAt (step i) = n + 1 := ⟨slotAt (step i) - 1, by omega⟩
  have hw := D.seen.awake v i hv (by omega)
  rw [e, Nat.add_sub_cancel] at hw
  exact D.shows_all e (D.between h1 hj (by omega) (by omega)) hj hv (Or.inr ((round_claims D.round).2.2 s p Q h1 h2 trivial n (by omega) (fun j a b => hj.1 j (by have := h1.2.1; omega) (by omega)) v hw))
end Viewed

/-! ## Through an outage -/

namespace Viewed
section
variable (D : Viewed k c committee way Φ dom q r d step early free k 0 0) [works : way.Works k c committee Φ dom q r]
include D

/-- No root is against a block that no lock is against. -/
theorem outage_root {m e s₀ w : Nat} {C : B} (Th : D.given.Through m e s₀ w C) {v : V} {i : T} {j : Nat} (hj : j < w) (hi : step i ≤ 4 * j + 5) : OneChain C (d.root v i) := by
  have G := D.given
  have h1 := D.seen.below v i j hi
  rcases G.law.root v (j + 1) with h0 | ⟨u, t, ht, X, hX, h3⟩
  · exact Or.inr ((h1.trans h0.le).trans bot_le)
  · exact one_down G.chain.tree (Th.fit t (by omega) u X hX) le_rfl (h1.trans h3)

/-- **What a node showed early enough before an outage**: where it was solid. -/
theorem solid_before {m : Nat} (st : ∀ i < m, (q.outcome (wider k c committee way Φ dom q) r).good i) {u : V} {i : T} {C : B} (h1 : step i / 4 + k ≤ m) (h2 : C ≤ d.kept u i) :
    ∃ s₀ ≤ step i / 4, Carried (wider k c committee way Φ dom q) q r s₀ C ∨ r.Found s₀ C := by
  -- The current slot need not be settled when k = 0. Trace each source to its own slot.
  have genesis : C ≤ (⊥ : B) → (r.outcome (wider k c committee way Φ dom q)).AllVoteFor 0 C :=
    fun h _ _ => h.trans bot_le
  rcases of_kept h2 with hr | hr
  · have hb := hr.trans (D.seen.below u i (step i / 4) (by omega))
    rcases D.given.law.root u (step i / 4 + 1) with h | ⟨v, t, ht, X, hX, h⟩
    · exact ⟨0, Nat.zero_le _, Or.inl (Or.inl (genesis (hb.trans h.le)))⟩
    have hCX := hb.trans h
    rcases way_holds_fixed hX with ⟨j, hj, hF⟩ | hQ | ⟨hc, -⟩
    · rcases hF with ⟨x, R, hR, hXR⟩ | ⟨x, w, hw, hXw⟩
      · exact ⟨j, by omega, Or.inr ⟨x, R, hR, hCX.trans hXR⟩⟩
      · exact ⟨j, by omega, Or.inl (Or.inr ⟨x, w, hw, hCX.trans hXw⟩)⟩
    · obtain ⟨x, w, hw, hXw⟩ := hQ
      exact ⟨t, by omega, Or.inl (Or.inr ⟨x, w, hw, hCX.trans hXw⟩)⟩
    · exact absurd (D.given.few (t + 1) (Nat.zero_le _)) (not_lt.2 hc)
  rcases D.seen.source u i with h | ⟨s, hs, h⟩ | ⟨s, w, hw, h⟩
  · exact ⟨0, Nat.zero_le _, Or.inl (Or.inl (genesis (hr.trans h.le)))⟩
  · have settled : (q.outcome (wider k c committee way Φ dom q) r).Settled k 0 s :=
      ⟨fun j _ hj => st j (by omega), Nat.zero_le _, Or.inl rfl⟩
    exact ⟨s, by omega, (D.round s settled).confirmed (Run.closed D.given.chain _ _ _ _ h hr)⟩
  · obtain ⟨h5, h6⟩ := D.seen.written u i s w hw
    exact ⟨s, h6, Or.inl (Or.inr ⟨u, w, h5, hr.trans h.le⟩)⟩

/-- **The output survives an outage.** -/
theorem survives (un : ∀ v i C, d.reads v i → Unhindered (wider k c committee way Φ dom q) q r v (slotAt (step i)) C → free v i C) :
    d.Survives (q.either (way.led r (q.outcome (wider k c committee way Φ dom q) r))) k k := by
  intro m e u i₀ C O h1 h2
  have O : (q.outcome (wider k c committee way Φ dom q) r).Outage k k m e := ⟨O.before, O.last, O.short, O.binds, O.stayed⟩
  have G := D.given
  have h := G.chain
  have ht := h.tree
  have short := O.short
  rw [D.seen.next] at h1
  obtain ⟨s₀, hs, hC⟩ := D.solid_before O.before (by omega) h2.1
  obtain ⟨hall, thr, armed⟩ := G.outage_solid O (by omega : s₀ + k ≤ m) hC
  have k2 := O.binds
  constructor
  · -- after the first good slot
    intro v i h3 good hv
    have h5 : e < slotAt (step i) := by rwa [D.seen.slot] at h3
    have good : ∀ j, e ≤ j → j ≤ slotAt (step i) → (q.outcome (wider k c committee way Φ dom q) r).good j := fun j a b => good j a (b.trans (D.seen.slot i).ge)
    obtain ⟨p, hp⟩ : ∃ p, slotAt (step i) = p + 1 := ⟨slotAt (step i) - 1, by omega⟩
    have t2 : 4 * p + 6 ≤ step i ∧ step i ≤ 4 * (p + 1) + 5 := by unfold slotAt at hp; omega
    have hw := D.seen.awake v i hv (by omega)
    rw [hp, Nat.add_sub_cancel] at hw
    have Th := thr (p + 1 + 1) fun j a b => good j a (by omega)
    have hA : ∀ j, s₀ < j → j ≤ p + 1 + 1 → (r.outcome (wider k c committee way Φ dom q)).AllVoteFor j C := fun j a b => hall j a fun j' c' d' => good j' c' (by omega)
    have quick : ∀ {u : V} {w : Write V B}, w ∈ q.all u (p + 1 + 1) → OneChain C w.block := fun {u w} hw =>
      let ⟨x, hx, h3⟩ := (G.sound (p + 1 + 1)).voted u w hw
      ht _ _ _ (hA _ (by omega) le_rfl x hx) h3
    obtain ⟨qr, hq⟩ := G.plain_reads
    have hgp := (good p (by omega) (by omega)).1
    -- the last count confirmed it
    have hu' : r.Uncontested (wider k c committee way Φ dom q) (p + 1) C := Th.uncontested (by omega)
    have conf : r.Confirms (wider k c committee way Φ dom q) v p C := by
      refine ⟨in_output h G.counted qr hgp.toOnTime (hA p (by omega) (by omega)) (hq ▸ hu') (Chain.root_one h qr hu' v) hw, fun X hX => ?_⟩
      rcases way_vetoes_from hX with ⟨Y, hY, h3⟩ | ⟨E, hE, h3⟩
      · exact one_down ht (Th.fit p (by omega) v Y hY) le_rfl h3
      · exact one_down ht (Th.quick (by omega) ⟨v, E, hE, le_rfl⟩) le_rfl h3
    have un' : Unhindered (wider k c committee way Φ dom q) q r v (p + 1) C := ⟨fun u t a X hX => Th.fit t (by omega) u X hX, fun u w hw => quick hw, fun m' R e' hR => by
      obtain rfl : m' = p := by omega
      exact Or.inl (result_has h G.counted qr hgp.toOnTime (hA m' (by omega) (by omega)) hu' hR)⟩
    rcases D.outage_root Th (v := v) (Nat.lt_succ_self (p + 1)) t2.2 with h4 | h4
    · exact ⟨h4.trans (root_le_orRoot _ _ _), h4.trans (D.seen.above' v i hv)⟩
    refine ⟨D.kept_of ((D.seen.counts v p C i conf hv t2.1 h4 (fun s' w hw a => ?_) fun s' R a b _ => by omega).imp id fun h => ⟨h4, h⟩), ?_⟩
    · obtain ⟨h5, h6⟩ := D.seen.written v i s' w hw
      rcases (show p + 1 ≤ s' from a).lt_or_eq with h7 | rfl
      · obtain rfl : s' = p + 1 + 1 := by omega
        exact quick h5
      · exact Th.quick (by omega) ⟨v, w, h5, le_rfl⟩
    · refine D.seen.headAll v i C hv ?_ ?_ h4 (un v i C hv ?_) <;> rw [hp]
      · exact (good (p + 1) (by omega) hp.ge).1.toOnTime
      · exact hA (p + 1) (by omega) (by omega)
      · exact un'
  · -- during the outage
    intro v ha i h5 h6 h7 E hE
    rw [D.seen.slot] at h5 h6
    rw [D.seen.next] at h7
    have t2 : step i ≤ 4 * slotAt (step i) + 5 := by unfold slotAt; omega
    have Th := thr (e + 1) fun j a b => by omega
    rcases of_kept hE.1 with h3 | h3
    · exact one_down ht (D.outage_root Th (v := v) (by omega) t2) le_rfl h3
    rcases D.seen.source v i with h4 | ⟨s, h8, ⟨⟨R, hR, hRR⟩, hX⟩⟩ | ⟨s, w, hw, h4⟩
    · exact Or.inr ((h3.trans h4.le).trans bot_le)
    · rcases Nat.lt_or_ge s m with h9 | h9
      · have fine : ∀ n < m, (q.outcome (wider k c committee way Φ dom q) r).Settled k 0 n := fun n hn => ⟨fun j _ hj => O.before j (by omega), Nat.zero_le n, Or.inl rfl⟩
        exact D.kn_one (fine s₀ (by omega)) (fine s h9) (Or.inl hC) (Or.inl ((D.round s (fine s h9)).confirmed ⟨⟨R, hR, h3.trans hRR⟩, fun X h => one_down ht (hX X h) h3 le_rfl⟩))
      · exact one_down ht (armed v ha s h9 (by unfold slotAt at h6; omega) _ ⟨⟨R, hR, hRR⟩, hX⟩) le_rfl h3
    · obtain ⟨h5, h6⟩ := D.seen.written v i s w hw
      exact one_down ht (Th.quick (by omega) ⟨v, w, h5, le_rfl⟩) le_rfl (h3.trans h4.le)
end
end Viewed

/-- Nothing that is known in a settled slot is hindered there, from a good start. -/
theorem unhindered (G : Given k c committee way Φ dom q r) [works : way.Works k c committee Φ dom q r] (R : Rounds k c committee way Φ dom q r k 0 0) {v : V} {j : Nat} {C : B} (hj : (q.outcome (wider k c committee way Φ dom q) r).Settled k 0 j) (hC : Kn (wider k c committee way Φ dom q) q r j C) : Unhindered (wider k c committee way Φ dom q) q r v j C where
  holds u t ht X hX := R.kn_one hj hj hC (Or.inl (Or.inl ((G.slot fun i hi => hj.1 i (Nat.zero_le i) hi).holds_carried ht hX)))
  quick u w hw := R.kn_one hj hj hC (Or.inr ⟨u, w, hw, le_rfl⟩)
  last m X hm hX := R.kn_one hj (R.ok hj (Nat.zero_le m) (by omega)) hC (Or.inl (Or.inr ⟨v, X, hX, le_rfl⟩))

/-- **What users see, from a good start.** -/
theorem shown (G : Given k c committee way Φ dom q r) (N : Notes q r) [works : way.Works k c committee Φ dom q r] (S : Seen (wider k c committee way Φ dom q) Φ q r d step early free)
    (un : ∀ v i C, d.reads v i → Unhindered (wider k c committee way Φ dom q) q r v (slotAt (step i)) C → free v i C) :
    d.Guarantees (q.either (way.led r (q.outcome (wider k c committee way Φ dom q) r))) k k (outages := True) ∧ d.AtOnce q (way.led r (q.outcome (wider k c committee way Φ dom q) r)) k 0 := by
  have R := rounds_start G N
  have D : Viewed k c committee way Φ dom q r d step early free k 0 0 := { R with
    seen := S
    frees := fun v i C hv _ hj hC => un v i C hv (unhindered G R hj hC)
    first := fun v m w X e => absurd e (by omega) }
  exact ⟨⟨D.safe le_rfl (Or.inl rfl) fun u i C _ _ hj h => D.source_of hj h.1 fun _ _ _ => Nat.zero_le _, D.hasAll, D.live, fun _ => D.survives un⟩,
    fun v s C hs hC i h1 hv h2 => D.atOnce hs (Nat.zero_le s) hC (S.slot i ▸ h1) hv (S.slot i ▸ h2)⟩

/-- **What users see after a renewal** in slot `a`. -/
theorem shown_again {a lo : Nat} [works : way.Works k c committee Φ dom q r] (D : Viewed k c committee way Φ dom q r d step early free 1 a (a + 1) lo) (good : (q.outcome (wider k c committee way Φ dom q) r).good a) :
    d.Recovered (q.either (way.led r (q.outcome (wider k c committee way Φ dom q) r))) a ∧ d.AtOnce q (way.led r (q.outcome (wider k c committee way Φ dom q) r)) 1 (a + 1) := by
  refine ⟨⟨D.hasAll, D.live, fun p X hX => ?_⟩, fun v s C hs hC i h1 hv h2 => ?_⟩
  · obtain ⟨hp, hall, hnew⟩ := hX
    have hp : (q.outcome (wider k c committee way Φ dom q) r).Settled 1 a p := hp
    have := hp.2.1
    refine D.safe (by omega) (Or.inr (by omega)) fun u i C h1 h2 h3 h4 => D.source_of h3 h4.1 fun e' s hs => ?_
    obtain ⟨m, e⟩ : ∃ m, slotAt (step i) = m + 1 := ⟨slotAt (step i) - 1, by omega⟩
    have hm := D.between hp h3 (show p ≤ m by omega) (by omega)
    have hv := D.seen.awake u i h2 (by omega)
    rw [e, Nat.add_sub_cancel] at hv
    -- the last count, or a write, gave the node the new block
    have hXk : X ≤ d.kept u i := by
      rcases hall m (by omega) (fun i a b => hm.1 i (by omega) b) u hv with h | ⟨w, hw, h⟩
      · exact D.keeps_count hm h3 (Viewed.step_le i) (by unfold slotAt at e; omega) h2 h
      · obtain ⟨n, rfl⟩ := D.given.start ⟨u, w, hw, h⟩
        exact D.keeps_early h3 (by omega) (Viewed.step_le i) (D.seen.all u i _ w hw (by unfold slotAt at e; omega)) h
    rw [e'] at hXk
    exact hp.2.1.trans (hnew u s (hs.imp (fun h => Run.closed D.given.chain _ _ _ _ h.2 hXk) fun ⟨w, hw, h⟩ => ⟨w, (D.seen.written u i s w hw).1, hXk.trans h.le⟩))
  · have st : ∀ {n}, (q.outcome (wider k c committee way Φ dom q) r).Settled 1 (a + 1) n → (q.outcome (wider k c committee way Φ dom q) r).Settled 1 a n := fun {n} hs => ⟨fun i h1 h2 => (Nat.lt_or_ge i (a + 1)).elim (fun h => (show i = a by omega) ▸ good) fun h => hs.1 i h h2, by have := hs.2.1; omega, by have := hs.2.1; omega⟩
    exact D.atOnce (st hs) hs.2.1 hC (D.seen.slot i ▸ h1) hv (st (D.seen.slot i ▸ h2))

/-- info: 'Consensus.Layers.Optimistic.shown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms shown
end Consensus.Layers.Optimistic
end

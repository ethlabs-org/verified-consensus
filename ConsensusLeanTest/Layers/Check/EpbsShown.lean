module
public import ConsensusLeanTest.Layers.Check.QuickOutage
public import ConsensusLeanTest.Layers.Optimistic.Output

public section

/-! # What users see of nodes that confirm early, for any way to find a head

Not part of the design and not measured. `Check/NodesShown` proves this for the nodes of today's
Goldilocks. Here nodes can be asked at the moments of a run, which are numbered through, and `step`
says in which delay a moment lies. `Seen` says what is used of the nodes: how their record moves,
and which blocks their head cannot miss. All this is for a run from a good start. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Optimistic

open Chain Finality Framed Relation

variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V} {way : Way V B} {Φ : V → Nat → Limits B} {dom : V → Nat → Set B} {q : Quick V B} {r : Run V B}
  {d : Display V B} {step : Nat → Nat} {early : V → Nat → Nat → Write V B → Prop}

/-- **Nothing that matters for node `v` in slot `j` is against `C`**: no lock that somebody held in this slot or before, nothing that somebody confirmed early in the next slot, and not the last result of the node. -/
structure Unhindered (P : Parts V B) (q : Quick V B) (r : Run V B) (v : V) (j : Nat) (C : B) : Prop where
  holds : ∀ u, ∀ t ≤ j, ∀ X ∈ P.holds r u t, OneChain C X
  quick : ∀ u, ∀ w ∈ q.all u (j + 1), OneChain C w.block
  last : ∀ m R, m + 1 = j → r.result v m = some R → OneChain C R

/-- **What is used of the nodes.** `early v i s w` says that node `v` has written `w` in slot `s` by moment `i`. -/
structure Seen (P : Parts V B) (Φ : V → Nat → Limits B) (q : Quick V B) (r : Run V B) (d : Display V B) (step : Nat → Nat) (early : V → Nat → Nat → Write V B → Prop) : Prop where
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
  /-- What a count confirms gets into the record. -/
  counts : ∀ v s C i, r.Confirms P v s C → d.reads v i → 4 * s + 6 ≤ step i → d.root v i ≤ C → (∀ s' w, early v i s' w → s < s' → OneChain C w.block) →
    (∀ s' R, s < s' → 4 * s' + 6 ≤ step i → r.Confirms P v s' R → OneChain C R) → C ≤ d.record v i
  /-- So does what is confirmed early. -/
  writes : ∀ v s w C i, early v i s w → C ≤ w.block → d.root v i ≤ C → (∀ s' w', early v i s' w' → s ≤ s' → OneChain C w'.block) →
    (∀ s' R, s ≤ s' + 1 → 4 * s' + 6 ≤ step i → r.Confirms P v s' R → OneChain C R) → C ≤ d.record v i
  above' : ∀ v i, d.reads v i → d.root v i ≤ d.head v i
  /-- The head has what all voted for in its slot. -/
  headAll : ∀ v i C, d.reads v i → r.OnTime P.toCount (slotAt (step i)) → (r.outcome P).AllVoteFor (slotAt (step i)) C → d.root v i ≤ C → Unhindered P q r v (slotAt (step i)) C → C ≤ d.head v i
  /-- And what the node confirmed early in this slot or the next one. -/
  headOwn : ∀ v i s w, d.reads v i → early v i s w → s = slotAt (step i) ∨ s = slotAt (step i) + 1 → d.root v i ≤ w.block → Unhindered P q r v (slotAt (step i)) w.block → w.block ≤ d.head v i

namespace Seen

/-- What is known of a block in slot `n`: all voted for it, or somebody found it, or somebody confirmed it early in this slot or the next one. -/
@[expose] def Known' (P : Parts V B) (q : Quick V B) (r : Run V B) (n : Nat) (C : B) : Prop := (Carried P q r n C ∨ r.Found n C) ∨ Quickly q (n + 1) C

/-- The slots up to this one are good. -/
@[expose] def Fine (P : Parts V B) (q : Quick V B) (r : Run V B) (n : Nat) : Prop := ∀ i ≤ n, (q.outcome P r).good i

variable (G : Given k c committee way Φ dom q r) [works : way.Works k c committee Φ dom q r]

section
include G works

theorem all_later {n m : Nat} {C : B} (hm : Fine (wider k c committee way Φ dom q) q r m) (h : n < m) (hC : Carried (wider k c committee way Φ dom q) q r n C ∨ r.Found n C) : (r.outcome (wider k c committee way Φ dom q)).AllVoteFor m C := by
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
  exact G.later (s := n) (fun j hj => hm j (by omega)) hC i (by omega) fun j hj => hm j (by omega)
theorem carried_later {n m : Nat} {C : B} (hm : Fine (wider k c committee way Φ dom q) q r m) (h : n < m) (hC : Known' (wider k c committee way Φ dom q) q r n C) : Carried (wider k c committee way Φ dom q) q r m C := by
  rcases hC with hC | hC
  · exact Or.inl (all_later G hm h hC)
  · rcases (show n + 1 ≤ m from h).lt_or_eq with h' | rfl
    · exact Or.inl (all_later G hm h' (Or.inl (Or.inr hC)))
    · exact Or.inr hC
/-- **Two such blocks are on one chain.** -/
theorem one {n m : Nat} {C E : B} (hn : Fine (wider k c committee way Φ dom q) q r n) (hm : Fine (wider k c committee way Φ dom q) q r m) (hC : Known' (wider k c committee way Φ dom q) q r n C) (hE : Known' (wider k c committee way Φ dom q) q r m E) : OneChain C E := by
  have ht := G.chain.tree
  have key : ∀ {n m : Nat} {C E : B}, Fine (wider k c committee way Φ dom q) q r m → n ≤ m → Known' (wider k c committee way Φ dom q) q r n C → Known' (wider k c committee way Φ dom q) q r m E → OneChain C E := by
    intro n m C E hm hnm hC hE
    have T := G.slot hm
    have mix : ∀ {X Y : B}, Carried (wider k c committee way Φ dom q) q r m X ∨ r.Found m X → Quickly q (m + 1) Y → OneChain X Y := fun hX ⟨v, w, hw, h⟩ =>
      let ⟨x, hx, h1⟩ := (G.sound (m + 1)).voted v w hw
      ht _ _ _ (T.next hX x hx) (h.trans h1)
    have both : ∀ {X Y : B}, Quickly q (m + 1) X → Quickly q (m + 1) Y → OneChain X Y := fun ⟨v, w, hw, h⟩ ⟨v', w', hw', h'⟩ => one_down ht ((G.sound (m + 1)).one v v' w hw w' hw') h h'
    rcases hnm.lt_or_eq with h | rfl
    · have hC := carried_later G hm h hC
      exact hE.elim (T.solid_one (Or.inl hC)) (mix (Or.inl hC))
    · exact hC.elim (fun hC => hE.elim (T.solid_one hC) (mix hC)) fun hC => hE.elim (fun hE => (mix hE hC).symm) (both hC)
  rcases le_total n m with h | h
  · exact key hm h hC hE
  · exact (key hn h hE hC).symm
theorem known_quick {j s : Nat} {C : B} (hs : s ≤ j + 1) (hC : Quickly q s C) : ∃ n ≤ j, Known' (wider k c committee way Φ dom q) q r n C := by
  rcases hs.lt_or_eq with h | rfl
  · exact ⟨s, by omega, Or.inl (Or.inl (Or.inr hC))⟩
  · exact ⟨j, le_rfl, Or.inr hC⟩
/-- What is known in good slots is on one chain with whatever a node confirms or writes in them. -/
theorem one_quick {n j s : Nat} {C : B} (hj : Fine (wider k c committee way Φ dom q) q r j) (hn : n ≤ j) (hC : Known' (wider k c committee way Φ dom q) q r n C) (hs : s ≤ j + 1) {v : V} {w : Write V B} (hw : w ∈ q.all v s) : OneChain C w.block := by
  obtain ⟨m, hm, h⟩ := known_quick G hs ⟨v, w, hw, le_rfl⟩
  exact one G (fun i hi => hj i (by omega)) (fun i hi => hj i (by omega)) hC h
theorem one_count {n j s : Nat} {C R : B} (hj : Fine (wider k c committee way Φ dom q) q r j) (hn : n ≤ j) (hC : Known' (wider k c committee way Φ dom q) q r n C) (hs : s ≤ j) {v : V} (hR : r.Confirms (wider k c committee way Φ dom q) v s R) : OneChain C R :=
  one G (fun i hi => hj i (by omega)) (fun i hi => hj i (by omega)) hC (Or.inl ((G.slot fun i hi => hj i (by omega)).confirmed hR))
theorem free {n j : Nat} {C : B} {v : V} (hj : Fine (wider k c committee way Φ dom q) q r j) (hn : n ≤ j) (hC : Known' (wider k c committee way Φ dom q) q r n C) : Unhindered (wider k c committee way Φ dom q) q r v j C where
  holds u t ht X hX := one G (fun i hi => hj i (by omega)) hj hC (Or.inl (Or.inl ((G.slot hj).holds_carried ht hX)))
  quick u w hw := one_quick G hj hn hC le_rfl hw
  last m R hm hR := one G (fun i hi => hj i (by omega)) (fun i hi => hj i (by omega)) hC (Or.inl (Or.inr (⟨v, R, hR, le_rfl⟩ : r.Found m R)))
end

variable (D : Seen (wider k c committee way Φ dom q) Φ q r d step early)
include G D

omit works in
theorem kept_of {v : V} {i : Nat} {C : B} (h1 : C ≤ d.root v i ∨ d.root v i ≤ C ∧ C ≤ d.record v i) : C ≤ d.kept v i := by
  rcases h1 with h1 | ⟨h1, h2⟩
  · exact h1.trans (root_le_orRoot _ _ _)
  · unfold Display.kept orRoot
    rw [ite_eq_left ⟨D.mem v i, h1.trans h2⟩]
    exact h2
omit G D works in
theorem of_kept {v : V} {i : Nat} {C : B} (h1 : C ≤ d.kept v i) : C ≤ d.root v i ∨ C ≤ d.record v i := by
  rcases orRoot_cases (d.has v i) (d.root v i) (d.record v i) with ⟨-, e⟩ | ⟨-, e⟩
  · exact Or.inr (h1.trans e.le)
  · exact Or.inl (h1.trans e.le)

theorem known_root {v : V} {i j : Nat} (hj : Fine (wider k c committee way Φ dom q) q r j) (hi : step i ≤ 4 * j + 5) : Known' (wider k c committee way Φ dom q) q r j (d.root v i) :=
  Or.inl (Or.inl ((G.slot hj).down (D.below v i j hi) ((G.slot hj).root_carried (v := v) (t := 4 * j + 6) (by omega))))

/-- **What is known and in the record stays.** -/
theorem stays {v : V} {C : B} {n j i₀ i : Nat} (hj : Fine (wider k c committee way Φ dom q) q r j) (hi : step i ≤ 4 * j + 5) (hn : n ≤ j) (hC : Known' (wider k c committee way Φ dom q) q r n C) (h0 : C ≤ d.record v i₀) (h1 : i₀ ≤ i) : C ≤ d.kept v i := by
  refine kept_of G D ?_
  rcases one G (fun i hi => hj i (by omega)) hj hC (known_root G D (v := v) hj hi) with h3 | h3
  · exact Or.inl h3
  · refine Or.inr ⟨h3, D.keep v C i₀ i h1 h0 h3 (fun s w hw _ => ?_) fun s R _ h5 hR => one_count G hj hn hC (by omega) hR⟩
    obtain ⟨h4, h5⟩ := D.written v i s w hw
    exact one_quick G hj hn hC (by omega) h4
theorem keeps_count {v : V} {C : B} {m j i : Nat} (hj : Fine (wider k c committee way Φ dom q) q r j) (hi : step i ≤ 4 * j + 5) (hm : 4 * m + 6 ≤ step i) (hv : d.reads v i) (hC : r.Confirms (wider k c committee way Φ dom q) v m C) : C ≤ d.kept v i := by
  have kn : Known' (wider k c committee way Φ dom q) q r m C := Or.inl ((G.slot fun i hi => hj i (by omega)).confirmed hC)
  refine kept_of G D ?_
  rcases one G (fun i hi => hj i (by omega)) hj kn (known_root G D (v := v) hj hi) with h3 | h3
  · exact Or.inl h3
  · refine Or.inr ⟨h3, D.counts v m C i hC hv hm h3 (fun s w hw _ => ?_) fun s R _ h5 hR => one_count G hj (by omega) kn (by omega) hR⟩
    obtain ⟨h4, h5⟩ := D.written v i s w hw
    exact one_quick G hj (by omega) kn (by omega) h4
theorem keeps_early {v : V} {C : B} {s w j i} (hj : Fine (wider k c committee way Φ dom q) q r j) (hi : step i ≤ 4 * j + 5) (hw : early v i s w) (hC : C ≤ w.block) : C ≤ d.kept v i := by
  obtain ⟨h4, h5⟩ := D.written v i s w hw
  obtain ⟨n, hn, kn⟩ := known_quick G (j := j) (by omega) ⟨v, w, h4, hC⟩
  refine kept_of G D ?_
  rcases one G (fun i hi => hj i (by omega)) hj kn (known_root G D (v := v) hj hi) with h3 | h3
  · exact Or.inl h3
  · refine Or.inr ⟨h3, D.writes v s w C i hw hC h3 (fun s' w' hw' _ => ?_) fun s' R _ h5 hR => one_count G hj hn kn (by omega) hR⟩
    obtain ⟨h4, h5⟩ := D.written v i s' w' hw'
    exact one_quick G hj hn kn (by omega) h4

theorem head_all {v : V} {i : Nat} {C : B} (hj : Fine (wider k c committee way Φ dom q) q r (slotAt (step i))) (hi : step i ≤ 4 * slotAt (step i) + 5) (hv : d.reads v i) (hC : (r.outcome (wider k c committee way Φ dom q)).AllVoteFor (slotAt (step i)) C) : C ≤ d.head v i := by
  have kn : Known' (wider k c committee way Φ dom q) q r (slotAt (step i)) C := Or.inl (Or.inl (Or.inl hC))
  rcases one G hj hj kn (known_root G D (v := v) hj hi) with h3 | h3
  · exact h3.trans (D.above' v i hv)
  · exact D.headAll v i C hv (hj _ le_rfl).1.toOnTime hC h3 (free G hj le_rfl kn)
theorem head_own {v : V} {i s : Nat} {w} (hj : Fine (wider k c committee way Φ dom q) q r (slotAt (step i))) (hi : step i ≤ 4 * slotAt (step i) + 5) (hv : d.reads v i) (hw : early v i s w) (hs : s = slotAt (step i) ∨ s = slotAt (step i) + 1) : w.block ≤ d.head v i := by
  obtain ⟨n, hn, kn⟩ := known_quick G (j := slotAt (step i)) (by omega) ⟨v, w, (D.written v i s w hw).1, le_rfl⟩
  rcases one G (fun i hi => hj i (by omega)) hj kn (known_root G D (v := v) hj hi) with h3 | h3
  · exact h3.trans (D.above' v i hv)
  · exact D.headOwn v i s w hv hw hs h3 (free G hj hn kn)

/-- A reader shows what it confirmed in its last count, and what all voted for there. -/
theorem shows_all {v : V} {i n : Nat} {C : B} (e : slotAt (step i) = n + 1) (hj : Fine (wider k c committee way Φ dom q) q r (slotAt (step i))) (hv : d.reads v i)
    (hA : (r.outcome (wider k c committee way Φ dom q)).AllVoteFor n C ∨ r.Confirms (wider k c committee way Φ dom q) v n C) : d.Shows v i C := by
  have t2 : 4 * n + 6 ≤ step i ∧ step i ≤ 4 * slotAt (step i) + 5 := by unfold slotAt at e ⊢; omega
  have T := G.slot (s := n) fun i hi => hj i (by omega)
  have hw := D.awake v i hv (by omega)
  rw [e, Nat.add_sub_cancel] at hw
  have hc : r.Confirms (wider k c committee way Φ dom q) v n C := hA.elim (fun h => T.confirms h hw) id
  exact ⟨keeps_count G D hj t2.2 t2.1 hv hc, head_all G D hj t2.2 hv (all_later G hj (by omega) (T.confirmed hc))⟩

/-- **Where a block comes from** that a node shows. -/
@[expose] def Source (P : Parts V B) (r : Run V B) (d : Display V B) (step : Nat → Nat) (early : V → Nat → Nat → Write V B → Prop) (v : V) (i : Nat) (C : B) : Prop :=
  C ≤ d.root v i ∨ (r.outcome P).AllVoteFor (slotAt (step i)) C ∨ ∃ s w, early v i s w ∧ slotAt (step i) ≤ s ∧ C ≤ w.block

theorem source_known {v : V} {i : Nat} {C : B} (hj : Fine (wider k c committee way Φ dom q) q r (slotAt (step i))) (hC : Source (wider k c committee way Φ dom q) r d step early v i C) : Known' (wider k c committee way Φ dom q) q r (slotAt (step i)) C := by
  have hi : step i ≤ 4 * slotAt (step i) + 5 := by unfold slotAt; omega
  rcases hC with hC | hC | ⟨s, w, hw, h1, hC⟩
  · exact Or.inl (Or.inl ((G.slot hj).down (hC.trans (D.below v i _ hi)) ((G.slot hj).root_carried (v := v) (t := 4 * slotAt (step i) + 6) (by omega))))
  · exact Or.inl (Or.inl (Or.inl hC))
  · obtain ⟨h4, h5⟩ := D.written v i s w hw
    have q : Quickly q s C := ⟨v, w, h4, hC⟩
    rcases h1.lt_or_eq with h1 | h1
    · exact Or.inr (by rwa [show slotAt (step i) + 1 = s by omega])
    · exact Or.inl (Or.inl (Or.inr (h1 ▸ q)))
theorem source_of {v : V} {i : Nat} {C : B} (hj : Fine (wider k c committee way Φ dom q) q r (slotAt (step i))) (hC : C ≤ d.kept v i) : Source (wider k c committee way Φ dom q) r d step early v i C := by
  have hi : step i ≤ 4 * slotAt (step i) + 5 := by unfold slotAt; omega
  rcases of_kept hC with h1 | h1
  · exact Or.inl h1
  rcases D.source v i with h2 | ⟨s, h2, ⟨R, hR, h3⟩, h4⟩ | ⟨s, w, hw, h3⟩
  · exact Or.inl ((h1.trans h2.le).trans bot_le)
  · have hC : r.Confirms (wider k c committee way Φ dom q) v s C := ⟨⟨R, hR, h1.trans h3⟩, fun X hX => one_down G.chain.tree (h4 X hX) h1 le_rfl⟩
    exact Or.inr (Or.inl (all_later G hj (by omega) ((G.slot fun i hi => hj i (by omega)).confirmed hC)))
  · rcases Nat.lt_or_ge s (slotAt (step i)) with h4 | h4
    · exact Or.inr (Or.inl (all_later G hj h4 (Or.inl (Or.inr ⟨v, w, (D.written v i s w hw).1, h1.trans h3.le⟩))))
    · exact Or.inr (Or.inr ⟨s, w, hw, h4, h1.trans h3.le⟩)

omit G D works in
theorem settled {o : Outcome V B} {n s : Nat} (h : o.Settled n 0 s) : ∀ i ≤ s, o.good i := fun i hi => h.1 i (Nat.zero_le i) hi

/-- **The output is safe.** -/
theorem safe : d.Safe (q.either (way.led r (q.outcome (wider k c committee way Φ dom q) r))) k 0 0 := by
  intro u i C _ h2 h3 h4
  have hj : Fine (wider k c committee way Φ dom q) q r (slotAt (step i)) := fun j hj => settled h3 j (hj.trans (D.slot i).ge)
  have hs := source_of G D hj h4.1
  have kn := source_known G D hj hs
  have hi : step i ≤ 4 * slotAt (step i) + 5 := by unfold slotAt; omega
  refine ⟨fun v i' C' _ h6 h7 h8 => ?_, fun i' h5 h6 h7 => ?_, fun v i' h5 h6 h7 => ?_⟩ <;>
    have hj' : Fine (wider k c committee way Φ dom q) q r (slotAt (step i')) := fun j hj => settled h7 j (hj.trans (D.slot i').ge)
  · exact one G hj hj' kn (source_known G D hj' (source_of G D hj' h8.1))
  · have hi' : step i' ≤ 4 * slotAt (step i') + 5 := by unfold slotAt; omega
    have hm := D.mono i i' h5
    have hle : slotAt (step i) ≤ slotAt (step i') := by unfold slotAt; omega
    constructor
    · rcases of_kept h4.1 with h8 | h8
      · exact kept_of G D (Or.inl (h8.trans (D.climbs u i i' h5)))
      · exact stays G D hj' hi' hle kn h8 h5
    · have all := fun hA => head_all G D (C := C) hj' hi' h6 hA
      rcases hs with hs | hs | ⟨s, w, hw, h9, hs⟩
      · exact (hs.trans (D.climbs u i i' h5)).trans (D.above' u i' h6)
      · exact all (hle.lt_or_eq.elim (fun h => all_later G hj' h (Or.inl (Or.inl hs))) fun h => h ▸ hs)
      · obtain ⟨h10, h11⟩ := D.written u i s w hw
        rcases Nat.lt_or_ge s (slotAt (step i')) with h12 | h12
        · exact all (all_later G hj' h12 (Or.inl (Or.inr ⟨u, w, h10, hs⟩)))
        · exact hs.trans (head_own G D hj' hi' h6 (D.later u i i' s w h5 hw) (by omega))
  · rw [D.next, D.slot] at h5
    obtain ⟨n, e⟩ : ∃ n, slotAt (step i') = n + 1 := ⟨slotAt (step i') - 1, by omega⟩
    have hn : Fine (wider k c committee way Φ dom q) q r n := fun j h => hj' j (by omega)
    refine shows_all G D e hj' h6 (Or.inl ?_)
    have h13 : slotAt (step i) < n := by unfold slotAt at *; omega
    rcases hs with hs | hs | ⟨s, w, hw, h9, hs⟩
    · exact all_later G hn h13 (Or.inl ((G.slot hj).down (hs.trans (D.below u i _ hi)) ((G.slot hj).root_carried (v := u) (t := 4 * slotAt (step i) + 6) (by omega))))
    · exact all_later G hn h13 (Or.inl (Or.inl hs))
    · obtain ⟨h10, h11⟩ := D.written u i s w hw
      exact all_later G hn (by omega) (Or.inl (Or.inr ⟨u, w, h10, hs⟩))

/-- **What a node confirms early, it shows at once.** -/
theorem atOnce {v : V} {s : Nat} {C : B} (hC : q.Shows v s C) {i : Nat} (h1 : s ≤ slotAt (step i)) (h1' : 0 < s) (hv : d.reads v i) (hj : Fine (wider k c committee way Φ dom q) q r (slotAt (step i))) : d.Shows v i C := by
  obtain ⟨w, hw, hC⟩ := hC
  have hi : step i ≤ 4 * slotAt (step i) + 5 := by unfold slotAt; omega
  have he := D.all v i s w hw (by unfold slotAt at h1; omega)
  refine ⟨keeps_early G D hj hi he hC, ?_⟩
  rcases h1.lt_or_eq with h3 | h3
  · exact head_all G D hj hi hv (all_later G hj h3 (Or.inl (Or.inr ⟨v, w, hw, hC⟩)))
  · exact hC.trans (head_own G D hj hi hv he (Or.inl h3))

/-- **The output has all that was confirmed**, at a count or early. -/
theorem hasAll : d.HasAll (q.either (way.led r (q.outcome (wider k c committee way Φ dom q) r))) k 0 := by
  intro s u C _ hC v i h1 hv h2 h3
  have hj : Fine (wider k c committee way Φ dom q) q r (slotAt (step i)) := fun j hj => settled h2 j (hj.trans (D.slot i).ge)
  rw [D.slot] at h1 h3
  obtain ⟨n, e⟩ : ∃ n, slotAt (step i) = n + 1 := ⟨slotAt (step i) - 1, by omega⟩
  have T := G.slot (s := s) fun j h => hj j (by omega)
  have kn : Carried (wider k c committee way Φ dom q) q r s C ∨ r.Found s C := hC.elim (fun h => T.confirmed h) fun ⟨w, hw, h⟩ => Or.inl (Or.inr ⟨u, w, hw, h⟩)
  rcases Nat.lt_or_ge s n with h4 | h4
  · exact shows_all G D e hj hv (Or.inl (all_later G (fun j h => hj j (by omega)) h4 kn))
  obtain rfl : s = n := by omega
  rcases h3.resolve_left (by omega) with h3 | h3
  · exact shows_all G D e hj hv (Or.inr h3)
  · obtain ⟨m, hm⟩ := G.start (s := s) (X := C) (let ⟨w, hw, h⟩ := h3; ⟨v, w, hw, h⟩)
    exact atOnce G D h3 h1.le (by omega) hv hj

/-- **The output is live.** -/
theorem live : d.Live (q.either (way.led r (q.outcome (wider k c committee way Φ dom q) r))) k 0 := by
  intro s p Q h1 h2 _ v i h4 hv h5
  have hj : Fine (wider k c committee way Φ dom q) q r (slotAt (step i)) := fun j hj => settled h5 j (hj.trans (D.slot i).ge)
  rw [D.slot] at h4
  obtain ⟨n, e⟩ : ∃ n, slotAt (step i) = n + 1 := ⟨slotAt (step i) - 1, by omega⟩
  have hw := D.awake v i hv (by omega)
  rw [e, Nat.add_sub_cancel] at hw
  exact shows_all G D e hj hv (Or.inr (G.live s p Q h1 h2 trivial n (by omega) (fun j _ h => hj j (by omega)) v hw))

/-! ## Through an outage -/

/-- No root is against a block that no lock is against. -/
theorem outage_root {m e s₀ w : Nat} {C : B} (Th : G.Through m e s₀ w C) {v : V} {i j : Nat} (hj : j < w) (hi : step i ≤ 4 * j + 5) : OneChain C (d.root v i) := by
  have h1 := D.below v i j hi
  rcases G.law.root v (j + 1) with h0 | ⟨u, t, ht, X, hX, h3⟩
  · exact Or.inr ((h1.trans h0.le).trans bot_le)
  · exact one_down G.chain.tree (Th.fit t (by omega) u X hX) le_rfl (h1.trans h3)

/-- **What a node showed early enough before an outage**: where it was solid. -/
theorem solid_before {m : Nat} (st : ∀ i < m, (q.outcome (wider k c committee way Φ dom q) r).good i) {u : V} {i : Nat} {C : B} (h1 : step i / 4 + 1 + k ≤ m) (h2 : C ≤ d.kept u i) :
    ∃ s₀ ≤ step i / 4, Carried (wider k c committee way Φ dom q) q r s₀ C ∨ r.Found s₀ C := by
  have hle : slotAt (step i) ≤ step i / 4 := by unfold slotAt; omega
  have hj : Fine (wider k c committee way Φ dom q) q r (slotAt (step i)) := fun j hj => st j (by omega)
  rcases source_known G D hj (source_of G D hj h2) with h | h
  · exact ⟨_, hle, h⟩
  rcases source_of G D hj h2 with h3 | h3 | ⟨s, w, hw, h4, h3⟩
  · exact ⟨_, hle, Or.inl ((G.slot hj).down (h3.trans (D.below u i _ (by unfold slotAt; omega))) ((G.slot hj).root_carried (v := u) (t := 4 * slotAt (step i) + 6) (by omega)))⟩
  · exact ⟨_, hle, Or.inl (Or.inl h3)⟩
  · obtain ⟨h5, h6⟩ := D.written u i s w hw
    exact ⟨s, h6, Or.inl (Or.inr ⟨u, w, h5, h3⟩)⟩

/-- **The output survives an outage.** -/
theorem survives :
    d.Survives (q.either (way.led r (q.outcome (wider k c committee way Φ dom q) r))) k k := by
  intro m e u i₀ C O h1 h2
  have O : (q.outcome (wider k c committee way Φ dom q) r).Outage k k m e := ⟨O.before, O.last, O.short, O.binds, O.stayed⟩
  have h := G.chain
  have ht := h.tree
  have short := O.short
  rw [D.next] at h1
  obtain ⟨s₀, hs, hC⟩ := solid_before G D O.before h1 h2.1
  obtain ⟨hall, thr, armed⟩ := G.outage_solid O (by omega : s₀ + k + 1 ≤ m) hC
  have k2 := O.binds
  constructor
  · -- after the first good slot
    intro v i h3 good hv
    have h5 : e < slotAt (step i) := by rwa [D.slot] at h3
    have good : ∀ j, e ≤ j → j ≤ slotAt (step i) → (q.outcome (wider k c committee way Φ dom q) r).good j := fun j a b => good j a (b.trans (D.slot i).ge)
    obtain ⟨p, hp⟩ : ∃ p, slotAt (step i) = p + 1 := ⟨slotAt (step i) - 1, by omega⟩
    have t2 : 4 * p + 6 ≤ step i ∧ step i ≤ 4 * (p + 1) + 5 := by unfold slotAt at hp; omega
    have hw := D.awake v i hv (by omega)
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
    have un : Unhindered (wider k c committee way Φ dom q) q r v (p + 1) C := ⟨fun u t a X hX => Th.fit t (by omega) u X hX, fun u w hw => quick hw, fun m' R e' hR => by
      obtain rfl : m' = p := by omega
      exact Or.inl (result_has h G.counted qr hgp.toOnTime (hA m' (by omega) (by omega)) hu' hR)⟩
    rcases outage_root G D Th (v := v) (Nat.lt_succ_self (p + 1)) t2.2 with h4 | h4
    · exact ⟨h4.trans (root_le_orRoot _ _ _), h4.trans (D.above' v i hv)⟩
    refine ⟨kept_of G D (Or.inr ⟨h4, D.counts v p C i conf hv t2.1 h4 (fun s' w hw a => ?_) fun s' R a b _ => by omega⟩), ?_⟩
    · obtain ⟨h5, h6⟩ := D.written v i s' w hw
      rcases (show p + 1 ≤ s' from a).lt_or_eq with h7 | rfl
      · obtain rfl : s' = p + 1 + 1 := by omega
        exact quick h5
      · exact Th.quick (by omega) ⟨v, w, h5, le_rfl⟩
    · refine D.headAll v i C hv ?_ ?_ h4 ?_ <;> rw [hp]
      · exact (good (p + 1) (by omega) hp.ge).1.toOnTime
      · exact hA (p + 1) (by omega) (by omega)
      · exact un
  · -- during the outage
    intro v ha i h5 h6 h7 E hE
    rw [D.slot] at h5 h6
    rw [D.next] at h7
    have t2 : step i ≤ 4 * slotAt (step i) + 5 := by unfold slotAt; omega
    have Th := thr (e + 1) fun j a b => by omega
    rcases of_kept hE.1 with h3 | h3
    · exact one_down ht (outage_root G D Th (v := v) (by omega) t2) le_rfl h3
    rcases D.source v i with h4 | ⟨s, h8, ⟨⟨R, hR, hRR⟩, hX⟩⟩ | ⟨s, w, hw, h4⟩
    · exact Or.inr ((h3.trans h4.le).trans bot_le)
    · rcases Nat.lt_or_ge s m with h9 | h9
      · have fine : ∀ n < m, Fine (wider k c committee way Φ dom q) q r n := fun n hn j hj => O.before j (by omega)
        exact one G (fine s₀ (by omega)) (fine s h9) (Or.inl hC) (Or.inl ((G.slot (fine s h9)).confirmed ⟨⟨R, hR, h3.trans hRR⟩, fun X h => one_down ht (hX X h) h3 le_rfl⟩))
      · obtain ⟨qr, hq⟩ := G.plain_reads
        rcases armed v (fun j a b => ha j a b) s h9 (by unfold slotAt at h6; omega) with low | ⟨X, h1, hCX⟩
        · exact ht _ _ R ((low.trans (h.climbs v _ _ (by omega))).trans (output_root qr hR)) (h3.trans hRR)
        · exact one_down ht ((hX X h1).elim (fun h => ht _ _ X hCX h) fun h => Or.inl (hCX.trans h)) le_rfl h3
    · obtain ⟨h5, h6⟩ := D.written v i s w hw
      exact one_down ht (Th.quick (by omega) ⟨v, w, h5, le_rfl⟩) le_rfl (h3.trans h4.le)
end Seen

/-- **What users see, from a good start.** -/
theorem shown (G : Given k c committee way Φ dom q r) [works : way.Works k c committee Φ dom q r] (D : Seen (wider k c committee way Φ dom q) Φ q r d step early) :
    d.Guarantees (q.either (way.led r (q.outcome (wider k c committee way Φ dom q) r))) k k (outages := True) ∧
      ∀ v s C, (way.led r (q.outcome (wider k c committee way Φ dom q) r)).Settled k 0 s → q.Shows v s C → ∀ i, s ≤ d.slot i → d.reads v i → (way.led r (q.outcome (wider k c committee way Φ dom q) r)).Settled k 0 (d.slot i) → d.Shows v i C :=
  ⟨⟨Seen.safe G D, Seen.hasAll G D, Seen.live G D, fun _ => Seen.survives G D⟩, fun v s C _ hC i h1 hv h2 =>
    let ⟨m, hm⟩ := G.start (s := s) (X := C) (let ⟨w, hw, h⟩ := hC; ⟨v, w, hw, h⟩)
    Seen.atOnce G D hC (h1.trans (D.slot i).le) (by omega) hv fun j hj => Seen.settled h2 j (hj.trans (D.slot i).ge)⟩

/-- info: 'Consensus.Layers.Optimistic.shown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms shown
end Consensus.Layers.Optimistic
end

module
public import ConsensusLeanLayers.Chain.Glue
public import ConsensusLeanLayers.Chain.Output

public section

/-! # The claims about the output follow from those about the chain

What is used of the chain are its claims (`Outcome.Safe`, `Live`, `Survives`) and the facts about
records and heads that `Chain/Output` names. -/

namespace Consensus.Layers.Chain

variable {V B : Type} [PartialOrder B] [OrderBot B] {d : Display V B} {o : Outcome V B}
  {k life g p : Nat}

omit [OrderBot B] in
theorem orRoot_cases (has : Set B) (root E : B) :
    InTree has root E ∧ orRoot has root E = E ∨ ¬ InTree has root E ∧ orRoot has root E = root := by
  unfold orRoot
  split
  · exact Or.inl ⟨‹_›, rfl⟩
  · exact Or.inr ⟨‹_›, rfl⟩

omit [OrderBot B] in
theorem root_le_orRoot (has : Set B) (root E : B) : root ≤ orRoot has root E := by
  rcases orRoot_cases has root E with ⟨h, e⟩ | ⟨-, e⟩ <;> rw [e]
  exact h.2

namespace Display.Rules

variable (h : d.Rules o)
include h

/-- Until the next count, a part of the record stays, if the root does not turn against it. -/
theorem stays {v : V} {t t' : Nat} {C : B} (hC : C ≤ d.kept v t) (ht : t ≤ t')
    (hs : slotAt t = slotAt t') (hr : OneChain C (d.root v t')) : C ≤ d.kept v t' := by
  have hroot : d.root v t' ≤ d.kept v t' := root_le_orRoot _ _ _
  rcases orRoot_cases (d.has v t) (d.root v t) (d.record v t) with ⟨h1, e⟩ | ⟨-, e⟩ <;>
    rw [kept, e] at hC
  · rcases orRoot_cases (d.has v t') (d.root v t') (d.record v t') with ⟨-, e'⟩ | ⟨h2, -⟩
    · rw [kept, e', ← h.same v t t' hs]
      exact hC
    · refine (hr.resolve_right fun h3 => h2 ⟨h.grows v t t' ht ?_, ?_⟩).trans hroot
      · rw [← h.same v t t' hs]; exact h1.1
      · rw [← h.same v t t' hs]; exact h3.trans hC
  · exact (hC.trans (h.climbs v t t' ht)).trans hroot

/-- What a node confirmed in its last count is in the record that counts. -/
theorem counted {v : V} {t s : Nat} {C : B} (hs : slotAt t = s + 1) (hC : o.confirms v s C)
    (hr : OneChain C (d.root v t)) : C ≤ d.kept v t := by
  unfold slotAt at hs
  exact h.stays (h.gets v s C hC) (by omega) (by unfold slotAt; omega) hr

theorem one {s : Nat} (hs : o.good s) {C D : B} (hC : o.AllVoteFor s C) (hD : o.AllVoteFor s D) :
    OneChain C D :=
  let ⟨x, hx⟩ := h.someone s hs
  h.tree _ _ _ (hC x hx) (hD x hx)

/-- **What is finalized at a node is always shown**, on any run. -/
theorem shows_root {v : V} {t : Nat} (hv : d.reads v t) : d.Shows v t (d.root v t) :=
  ⟨root_le_orRoot _ _ _, h.above v t hv⟩

/-- **The output has all that was confirmed**: from safety, and the facts about heads. -/
theorem hasAll (hh : d.Heads o life g) (hs : o.Safe life g) : d.HasAll o life g := by
  unfold HasAll
  simp only [h.slot]
  intro s u C h1 h2 v t h3 h4 h5 h6
  obtain ⟨n, hn⟩ : ∃ n, slotAt t = n + 1 := ⟨slotAt t - 1, by omega⟩
  have hv : v ∈ o.awake n := by simpa [hn] using h.reader v t h4 (by omega)
  have hg := h5.1 _ h5.2.1 le_rfl
  have s1 := h1.2
  have before : ∀ i, s ≤ i → i ≤ n → o.Settled life g i := fun i a b =>
    ⟨fun j c e => h5.1 j c (by omega), by omega, by omega⟩
  have all : o.AllVoteFor (slotAt t) C := by
    rw [hn]
    exact (hs s u C h1 h2).1 n (by omega) (before n (by omega) le_rfl)
  have conf : o.confirms v n C := by
    rcases Nat.lt_or_ge s n with a | a
    · exact (hs s u C h1 h2).2.1 n a (before n a.le le_rfl) v hv
    · obtain rfl : s = n := by omega
      exact h6.resolve_left (by omega)
  exact ⟨h.counted hn conf (h.one hg all (hh.roots v t h5)), hh.voted v t C h4 h5 all⟩

/-- **The output is live.** -/
theorem live (hh : d.Heads o life g) (hs : o.Safe life g) {progress : Nat → Prop}
    (hl : o.Live life g progress) :
    d.Live o life g progress := by
  unfold Live
  simp only [h.slot]
  intro s p Q h1 h2 h3 v t h4 h5 h6
  obtain ⟨n, hn⟩ : ∃ n, slotAt t = n + 1 := ⟨slotAt t - 1, by omega⟩
  have hv : v ∈ o.awake n := by simpa [hn] using h.reader v t h5 (by omega)
  have s1 := h1.2
  have conf := hl s p Q h1 h2 h3 n (by omega) (fun i a b => h6.1 i (by omega) (by omega)) v hv
  have := h.hasAll hh hs n v Q.block ⟨fun i a b => h6.1 i a (by omega), by omega, by omega⟩ conf v t
  rw [h.slot] at this
  exact this (by omega) h5 h6 (Or.inr conf)

/-- **What makes an output safe**: whatever is in a record is part of the root too, or all votes
extend it from then on. -/
theorem safe_of (hh : d.Heads o life g) {first : Nat}
    (source : ∀ u t, first ≤ slotAt t → d.reads u t → o.Settled life g (slotAt t) →
      ∀ C ≤ d.kept u t, C ≤ d.root u t ∨
        ∀ n ≥ slotAt t, o.Settled life g n → o.AllVoteFor n C) : d.Safe o life g first := by
  unfold Safe
  simp only [h.slot]
  -- everybody votes for it from then on
  have all : ∀ u t C, first ≤ slotAt t → d.reads u t → o.Settled life g (slotAt t) →
      d.Shows u t C → ∀ n ≥ slotAt t, o.Settled life g n → o.AllVoteFor n C := by
    intro u t C h1 h2 h3 h4 n h5 h6
    rcases source u t h1 h2 h3 C h4.1 with h7 | h7
    · -- the root only climbs, so it is voted for in slot `n` too
      obtain ⟨t', ht, e⟩ : ∃ t' ≥ t, slotAt t' = n := by
        rcases h5.lt_or_eq with a | a
        · refine ⟨4 * n + 2, ?_, by unfold slotAt; omega⟩
          unfold slotAt at a; omega
        · exact ⟨t, le_rfl, a⟩
      subst e
      exact fun x hx => (h7.trans (h.climbs u t t' ht)).trans (hh.roots u t' h6 x hx)
    · exact h7 n h5 h6
  have later : ∀ u t C, first ≤ slotAt t → d.reads u t → o.Settled life g (slotAt t) →
      d.Shows u t C → ∀ v t', slotAt t < slotAt t' → d.reads v t' →
        o.Settled life g (slotAt t') → d.Shows v t' C := by
    intro u t C h1 h2 h3 h4 v t' h5 h6 h7
    have ha := all u t C h1 h2 h3 h4 _ h5.le h7
    refine ⟨?_, hh.voted v t' C h6 h7 ha⟩
    obtain ⟨n, hn⟩ : ∃ n, slotAt t' = n + 1 := ⟨slotAt t' - 1, by omega⟩
    have hv : v ∈ o.awake n := by simpa [hn] using h.reader v t' h6 (by omega)
    have := h3.2
    have hset : o.Settled life g n := ⟨fun i a b => h7.1 i a (by omega), by omega, by omega⟩
    exact h.counted hn (hh.counts n C hset (all u t C h1 h2 h3 h4 n (by omega) hset) v hv)
      (h.one (h7.1 _ h7.2.1 le_rfl) ha (hh.roots v t' h7))
  refine fun u t C h1 h2 h3 h4 => ⟨fun v t' C' h5 h6 h7 h8 => ?_, fun t' h5 h6 h7 => ?_,
    fun v t' h5 => later u t C h1 h2 h3 h4 v t' (h.next ▸ h5)⟩
  · rcases le_total (slotAt t) (slotAt t') with a | a
    · exact h.one (h7.1 _ h7.2.1 le_rfl) (all u t C h1 h2 h3 h4 _ a h7)
        (all v t' C' h5 h6 h7 h8 _ le_rfl h7)
    · exact h.one (h3.1 _ h3.2.1 le_rfl) (all u t C h1 h2 h3 h4 _ le_rfl h3)
        (all v t' C' h5 h6 h7 h8 _ a h3)
  · have hle : slotAt t ≤ slotAt t' := by unfold slotAt; omega
    rcases hle.lt_or_eq with a | a
    · exact later u t C h1 h2 h3 h4 u t' a h6 h7
    · have ha := all u t C h1 h2 h3 h4 _ hle h7
      exact ⟨h.stays h4.1 h5 a (h.one (h7.1 _ h7.2.1 le_rfl) ha (hh.roots u t' h7)),
        hh.voted u t' C h6 h7 ha⟩

omit [OrderBot B] h in
/-- What was confirmed in a settled slot is such a block. -/
theorem follows (hs : o.Safe life g) {u : V} {j m : Nat} {C : B} (hj : j < m)
    (hset : o.Settled life g j) (hC : o.confirms u j C) :
    ∀ n ≥ m, o.Settled life g n → o.AllVoteFor n C := by
  intro n hn hsn
  obtain ⟨n, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
  have := hset.2
  exact (hs j u C hset hC).1 n (by omega)
    ⟨fun i a b => hsn.1 i a (by omega), by omega, by omega⟩

/-- **From a good start the output is safe at all times.** -/
theorem safe_start (hh : d.Heads o life 0) (hs : o.Safe life 0) : d.Safe o life 0 0 := by
  refine h.safe_of hh fun u t _ _ h3 C hC => ?_
  rcases orRoot_cases (d.has u t) (d.root u t) (d.record u t) with ⟨-, e⟩ | ⟨-, e⟩ <;>
    rw [kept, e] at hC
  · rcases h.stored u t with e | ⟨j, hj, hc⟩
    · exact Or.inl (hC.trans (e.le.trans bot_le))
    · exact Or.inr (follows hs hj ⟨fun i a b => h3.1 i a (by omega), Nat.zero_le j, Or.inl rfl⟩
        (h.closed _ _ _ _ hc hC))
  · exact Or.inl hC

/-- **After a disturbance the output is safe once all nodes have a new record.** -/
theorem safe_fresh (hh : d.Heads o life g) (hs : o.Safe life g) {X : B}
    (hX : o.Fresh life g p X) : d.Safe o life g (p + 1) := by
  obtain ⟨hp, hall, hnew⟩ := hX
  refine h.safe_of hh fun u t h1 h2 h3 C hC => ?_
  obtain ⟨n, hn⟩ : ∃ n, slotAt t = n + 1 := ⟨slotAt t - 1, by omega⟩
  have hu : u ∈ o.awake n := by simpa [hn] using h.reader u t h2 (by omega)
  have p1 := hp.2
  have set : ∀ j, p ≤ j → j ≤ n → o.Settled life g j := fun j a b =>
    ⟨fun i c e => h3.1 i c (by omega), by omega, by omega⟩
  -- the last count gave the node the new block
  have conf := hall n (by omega) (fun i a b => h3.1 i (by omega) (by omega)) u hu
  have hv : o.AllVoteFor (slotAt t) X := by
    rw [hn]
    refine (hs n u X (set n (by omega) le_rfl) conf).1 n le_rfl (set n (by omega) le_rfl)
  have got := h.counted hn conf (h.one (h3.1 _ h3.2.1 le_rfl) hv (hh.roots u t h3))
  rcases orRoot_cases (d.has u t) (d.root u t) (d.record u t) with ⟨-, e⟩ | ⟨-, e⟩ <;>
    rw [kept, e] at hC got
  · rcases h.stored u t with e | ⟨j, hj, hc⟩
    · exact Or.inl (hC.trans (e.le.trans bot_le))
    · -- so its record was confirmed after the disturbance
      exact Or.inr (follows hs hj (set j (hnew u j (h.closed _ _ _ _ hc got)) (by omega))
        (h.closed _ _ _ _ hc hC))
  · exact Or.inl hC

omit [PartialOrder B] [OrderBot B] h in
/-- **The block of a sole honest proposer is such a new block**, if nobody confirmed it before it
was proposed. -/
theorem fresh_of_leader {progress : Nat → Prop} (hl : o.Live life g progress) {s : Nat}
    {q : V} {Q : Proposal V B} (hs : o.Settled life g s) (hg : o.good (s + 1))
    (ho : o.onlyLeader s q Q) (hp : progress (s + 1))
    (hnew : ∀ v j, o.confirms v j Q.block → s + 1 ≤ j) : o.Fresh life g (s + 1) Q.block := by
  have := hs.2
  exact ⟨⟨fun i a b => (Nat.lt_or_ge s i).elim (fun c => (by omega : i = s + 1) ▸ hg)
    fun c => hs.1 i a c, by omega, by omega⟩, fun s' h1 h2 => hl s q Q hs ho hp s' h1 h2, hnew⟩

/-- **The output survives an outage.** -/
theorem survives (ht : d.Through o k life) (hs : o.Safe life 0) (hv : o.Survives k life) :
    d.Survives o k life := by
  unfold Survives
  simp only [h.slot]
  intro m e u t₀ C O h1 h2
  rw [h.next] at h1
  have short := O.short
  -- the block was confirmed early enough
  obtain h3 | ⟨w, s, h3, h4⟩ : C = ⊥ ∨ ∃ w s, s + k ≤ m ∧ o.confirms w s C := by
    rcases orRoot_cases (d.has u t₀) (d.root u t₀) (d.record u t₀) with ⟨-, a⟩ | ⟨-, a⟩ <;>
      have h2 := h2.1 <;> rw [kept, a] at h2
    · rcases h.stored u t₀ with b | ⟨j, hj, hc⟩
      · exact Or.inl (le_bot_iff.1 (b ▸ h2))
      · exact Or.inr ⟨u, j, by omega, h.closed _ _ _ _ hc h2⟩
    · rcases ht.roots u t₀ with b | ⟨w, j, hj, hc⟩
      · exact Or.inl (le_bot_iff.1 (b ▸ h2))
      · exact Or.inr ⟨w, j, by omega, h.closed _ _ _ _ hc h2⟩
  · subst h3
    exact ⟨fun v t _ _ _ => ⟨bot_le, bot_le⟩, fun v _ t _ _ _ D _ => Or.inl bot_le⟩
  obtain ⟨-, s2, s3⟩ := hv m e w s C O h3 h4
  refine ⟨fun v t h5 h6 h7 => ⟨?_, ht.voted m e w s C O h3 h4 v t h5 h6 h7⟩,
    fun v ha t h5 h6 _ D hD => ?_⟩
  · obtain ⟨n, hn⟩ : ∃ n, slotAt t = n + 1 := ⟨slotAt t - 1, by omega⟩
    have hv : v ∈ o.awake n := by simpa [hn] using h.reader v t h7 (by omega)
    exact h.counted hn (s2 n (by omega) (fun i a b => h6 i a (by omega)) v hv)
      (ht.one m e w s C O h3 h4 v t fun i a b => h6 i a b.le)
  · have hr := ht.one m e w s C O h3 h4 v t
    have hD := hD.1
    have before : ∀ i < m, o.Settled life 0 i := fun i hi =>
      ⟨fun j _ b => O.before j (by omega), Nat.zero_le i, Or.inl rfl⟩
    have part : ∀ {E}, OneChain C E → D ≤ E → OneChain C D := fun hc hD =>
      hc.elim (fun a => h.tree _ _ _ a hD) fun a => Or.inr (hD.trans a)
    rcases orRoot_cases (d.has v t) (d.root v t) (d.record v t) with ⟨-, a⟩ | ⟨-, a⟩ <;>
      rw [kept, a] at hD
    · rcases h.stored v t with b | ⟨j, hj, hc⟩
      · exact Or.inr ((hD.trans b.le).trans bot_le)
      · rcases Nat.lt_or_ge j m with c | c
        · rcases Nat.lt_or_ge s m with hsm | hsm
          · exact part ((hs s w C (before s hsm) h4).2.2 j v _ (before j c) hc) hD
          -- If k = 0 and s = m, protect the earlier record instead. The awake window is empty.
          have earlier := (hv m e v j _ O (by omega) hc).2.2
          have one := earlier w (fun i a b => by omega) s hsm (by omega) C h4
          exact part (one.elim Or.inr Or.inl) hD
        · exact part (s3 v ha j c (by omega) _ hc) hD
    · exact part (hr fun i a b => by omega) hD

end Display.Rules

/-! ## The facts about records hold in every run -/

/-- **A record is a block that the node confirmed.** -/
theorem Run.record_confirmed (r : Run V B) (P : Parts V B) (v : V) : ∀ s,
    r.record P v s = ⊥ ∨ ∃ j < s, (r.outcome P).confirms v j (r.record P v s) := by
  intro s
  induction s with
  | zero => exact Or.inl rfl
  | succ s ih =>
    have old : r.record P v s = ⊥ ∨ ∃ j < s + 1, (r.outcome P).confirms v j (r.record P v s) :=
      ih.imp id fun ⟨j, hj, h⟩ => ⟨j, by omega, h⟩
    rw [Run.record]
    split
    · exact old
    · rename_i R hR
      split
      · exact old
      · rename_i hn
        push Not at hn
        exact Or.inr ⟨s, Nat.lt_succ_self s, ⟨R, Or.inl hR, le_rfl⟩, hn.1⟩

/-- **The rules of the output**, for a run whose results are in the tree, whose locks are in the
record, in which a node without a result outputs at most its root, and in which no head is below the
root. -/
theorem Run.display_rules {r : Run V B} {P : Parts V B} (hc : Counts P.size) (hr : r.Follows P)
    (hR : r.ResultsHeld P) (hL : r.LocksInRecord P) {head : V → Nat → B}
    (falls : ∀ v s R, P.fallback v s = some R → R ≤ P.root v (4 * s + 6))
    (above : ∀ v t, (r.display P head).reads v t → P.root v t ≤ head v t) :
    (r.display P head).Rules (r.outcome P) where
  tree := hr.tree
  slot := rfl
  closed := Run.closed hr
  someone s hs := by
    by_contra hn
    have h : P.size s (r.others s) < P.size s (r.voters s) := hs.majority
    have e : r.voters s = ∅ := Set.not_nonempty_iff_eq_empty.1 hn
    rw [e, hc.empty] at h
    omega
  reader _ _ h := h.2
  stored v t := by
    change (if t = 4 * slotAt t + 5 then r.record P v (slotAt t) else r.record P v (slotAt t)) = ⊥ ∨
      ∃ j < slotAt t, (r.outcome P).confirms v j
        (if t = 4 * slotAt t + 5 then r.record P v (slotAt t) else r.record P v (slotAt t))
    rw [ite_self]
    exact r.record_confirmed P v (slotAt t)
  same v t t' h := by
    change (if t = 4 * slotAt t + 5 then r.record P v (slotAt t) else r.record P v (slotAt t)) =
      if t' = 4 * slotAt t' + 5 then r.record P v (slotAt t') else r.record P v (slotAt t')
    rw [ite_self, ite_self, h]
  next := rfl
  grows := hr.stores
  climbs := hr.climbs
  above := above
  gets := by
    rintro v s C ⟨⟨R, hres | ⟨-, -, hres⟩, hCR⟩, hX⟩
    swap
    · exact (hCR.trans (falls v s R hres)).trans (root_le_orRoot _ _ _)
    have hv : v ∈ r.awake s := by
      by_contra hv
      exact Option.some_ne_none R (hres.symm.trans (hr.asleep s v hv))
    have e : slotAt (4 * s + 6) = s + 1 := by unfold slotAt; omega
    change C ≤ orRoot (r.has v (4 * s + 6)) (P.root v (4 * s + 6)) (if _ then r.record P v _ else
      r.record P v _)
    rw [ite_self, e, Run.record, hres]
    dsimp only
    split
    · rename_i h
      rcases h with ⟨X, hXv, hn⟩ | ⟨h1, h2⟩
      · -- a lock stops the result, and the record has the part below the lock
        exact ((hX X hXv).resolve_right fun h => hn (Or.inr (h.trans hCR))).trans
          (hL v s hv X hXv)
      · unfold orRoot
        rw [ite_eq_left h2]
        exact hCR.trans h1
    · unfold orRoot
      rw [ite_eq_left (hR v s R hres)]
      exact hCR

end Consensus.Layers.Chain
end

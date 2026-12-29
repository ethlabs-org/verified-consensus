module
public import ConsensusLeanLayers.Optimistic.Finality
public import ConsensusLeanLayers.Check.Backed
public import ConsensusLeanLayers.Check.QuickRecovery
import ConsensusLeanLayers.Check.TodayFinalityProof
import ConsensusLeanLayers.Check.TodayRecovery

public section

/-! # A proof that finality keeps growing with optimistic confirmation

Not part of the design and not measured.

The proof is that of `Check/TodayFinalityProof`. Here is what it needs of this level (`Ground`). A
block is *carried* in a slot if all voted for it, or if three quarters of the committee did when
somebody confirmed it early.

`Setting.finalizes_of` is for every way to find a head, and asks that leaders build on what is
carried. With the walk of today their head extends it (`walk_leads`). For ePBS this is in
`Check/EpbsFinality`. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Optimistic

open Chain Finality Framed Relation

section
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V} {rank : B → Nat} {q : Quick V B} {r : Run V B}

/-- **An honest leader builds on all that is carried.** -/
theorem walk_leads {Φ : V → Nat → Limits B} {dom : V → Nat → Set B} {s lo : Nat} (T : Round k c committee rank Φ dom q r s lo) {p : V} {Q : Proposal V B} (hQ : (p, Q) ∈ r.leaders (s + 1)) {C : B}
    (hC : Carried (wide k c committee rank Φ dom q) q r s C) : C ≤ Q.parent := by
  have h := T.chain
  have hc := T.counts
  have ht := h.tree
  obtain ⟨hp, -, hD, H, hH, hbd⟩ := h.proposes s p Q hQ
  rw [hD] at hH
  obtain ⟨X, hX, h1, h2⟩ := hH
  rw [show forHead Φ dom p s (r.look p s 4 (4 * s + 4)).time = Φ p (4 * s + 4) from forHead_propose] at hX h1 h2
  have hHQ : H = Q.parent := hbd.symm
  rw [← hHQ]
  have low : (Φ p (4 * s + 4)).root ≤ X := hX.2 (Or.inl rfl)
  have one : OneChain C X := T.carried_one hC (hX.1.elim (fun e => e ▸ T.root p (4 * s + 4) (by omega)) (T.binds p hp X))
  rcases one with h3 | h3
  · exact h3.trans (walk_le h1)
  have hr := low.trans h3
  have hin : C ∈ r.has p (4 * s + 4) := h.stores p _ _ (by omega) (T.there hC (h.before s 2 4 (by omega) hp) ((h.climbs p (4 * s + 2) (4 * s + 4) (by omega)).trans hr))
  rcases ((T.clear C fun X hX => T.carried_one hC hX).2 p s rfl hp).1 hin with hf | hf
  swap
  · exact (hf.trans low).trans (walk_le h1)
  have cr : ∀ E, X < E → E ≤ C → E ∈ (Φ p (4 * s + 4)).cross := fun E h4 h5 => cross_between hf (low.trans h4.le) h5
  exact walk_le (wins_passes look_sub hc ht (T.finite p _) h3 (T.wins_look hC hp hr) cr h1 h2).2

variable {way : Way V B} {dom : V → Nat → Set B} {f : Record V B} {justified : B → Option (Nat × B)} {K : V → Nat → Known B} {honest : Set V} {e : Today.FinalityRun V B} {g i z : Nat}

/-- **The locks for signing**, for each way. -/
noncomputable abbrev wayLocks (k c : Nat) (committee : Nat → Set V) (way : Way V B) (dom : V → Nat → Set B) (f : Record V B) (K : V → Nat → Known B) (q : Quick V B) (r : Run V B) : Today.SignerLocks V B :=
  { holds := q.signs (level k c committee way (lim f K) dom q) r
    writes := fun v j C => ∃ L ∈ newLocks k c committee (lim f K) (.fast k c way.moved) way.ballot q r v j, C ≤ L.block
    early := fun v s => {l | ∃ w ∈ q.all v s, l = w.limits}
    ballot := way.ballot }

/-- **A node writes a new fast lock** on what all voted for in a slot, or above, also if it has optimistic locks. -/
theorem writes_quick {lo : Nat} (R : Turn k c committee way (lim f K) dom q r i lo) (T' : Turn k c committee way (lim f K) dom q r (i + 1) lo)
    (half : (committee i).ncard < 2 * (r.voters i).ncard) (fin : ∀ X : B, {Y | Y ≤ X}.Finite) {u D} (hu : u ∈ r.awake i)
    (vetoes : ∀ X ∈ (wider k c committee way (lim f K) dom q).vetoes r u i, Carried (wider k c committee way (lim f K) dom q) q r i X ∨ ∃ E ∈ q.all u (i + 1), X ≤ E.block) (hD0 : D ≠ ⊥)
    (hD : ∀ x ∈ r.voters i, D ≤ r.vote i x) (hD' : ∀ x ∈ r.voters (i + 1), D ≤ r.vote (i + 1) x) (hr : (K u (4 * i + 6)).root ≤ D) : (wayLocks k c committee way dom f K q r).writes u i D := by
  classical
  have h := R.chain
  have up2 := h.before i 2 6 (by omega) hu
  obtain ⟨M, hM, hDM⟩ := (h.results i u hu D).1 ⟨D, le_rfl, hr, R.counted.all i D R.good.toOnTime hD u up2 (4 * i + 6) (by omega) (fun x hx => hr.trans (hD x hx)) u 6 _ _ le_rfl (backed_of le_rfl)⟩
  have half := Today.half_of h half hD R.good.toOnTime hu hr
  change ∃ L ∈ newLocks k c committee (lim f K) (.fast k c way.moved) way.ballot q r u i, D ≤ L.block
  unfold newLocks
  dsimp only
  set T := (((q u (i + 1) 2).foldl (Stock.write (Fresh.fast k c way.moved) (i + 1)) (q.after (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) way.ballot r u i
    (q.stock (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) way.ballot r u i))).stored (lim f K u (4 * i + 6)))
  -- no lock at the count is against it
  have one : ∀ L ∈ T.all, OneChain D L.block := fun L hL => by
    rcases vetoes L.block ⟨L, hL, rfl⟩ with h1 | ⟨E, hE, h1⟩
    · exact (R.carried_one h1 (Or.inl hD)).symm
    · exact (T'.carried_one (Or.inr ⟨u, E, hE, h1⟩) (Or.inl hD')).symm
  obtain ⟨L, hL, hDL⟩ := Today.fast_new (last := addsUp k c) (past := fun i' _ => r.notes u i') h.tree (fin M) hM hDM half (fun L hL => one L (Or.inl (Or.inl hL))) hD0
  have hle : D ≤ (Lock.backTo (fun X => ∀ M ∈ T.all, OneChain X M.block) L).block := Today.le_highestUpTo h.tree (fin _) hDL one
  exact ⟨_, ⟨⟨L, hL, rfl⟩, fun h0 => hD0 (le_bot_iff.1 (hle.trans (le_of_eq h0)))⟩, hle⟩
end

section
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V} {way : Way V B} {dom : V → Nat → Set B} {rank : B → Nat} {r : Run V B} {f : Record V B} {justified : B → Option (Nat × B)} {K : V → Nat → Known B} {honest : Set V} {q : Quick V B} {e : Today.FinalityRun V B} {g H a j z : Nat} {N : B}

/-- **From the renewal on leaders' blocks become final**, if leaders build on all that is carried. What is known of the chain (`S`) may be said of a record with other votes, such as
those of `Record.byAll`. The growth of finality is about the real votes. -/
theorem Setting.finalizes_of [works : way.Works k c committee (lim f K) dom q r] (lead : ∀ s p Q, way.leads r s p Q → (p, Q) ∈ r.leaders (s + 1))
    (builds : ∀ s lo, Round k c committee way (lim f K) dom q r s lo → ∀ p Q, (p, Q) ∈ r.leaders (s + 1) → ∀ C, Carried (wider k c committee way (lim f K) dom q) q r s C → C ≤ Q.parent) {L F : B → Set (V × Nat × B)} (S : Setting k c g H committee way dom r { f with leaving := L, finalizing := F } justified K honest q) (hN : Setting.Renewal H k committee r { f with leaving := L, finalizing := F } q a j N)
    {honest' : Nat → Set V} {enough tested : B → Set V → Prop} (rules : f.Rules enough) (tied : Backed f justified K (wayLocks k c committee way dom f K q r).holds r enough)
    (grow : Today.BackedGrowing committee (wayLocks k c committee way dom f K q r) r f justified K honest' e enough tested g z) : Today.Finalizes (way.led r (q.outcome (level k c committee way (lim f K) dom q) r)) r f K e g a z := by
  have : way.Works k c committee (lim { f with leaving := L, finalizing := F } K) dom q r := works
  have hr := S.runs
  have hgj := S.age hN.high hN.firm
  have hja : j ≤ a := hN.time.elim (·.le) fun h => h.1.le
  have h := S.given.chain
  obtain ⟨v₀⟩ : Nonempty V := (Nat.card_pos_iff.1 (by have := S.few; omega)).1
  have bot : f.height ⊥ ≤ H := S.old v₀ ⊥ (hr.tied.genesis _ _)
  refine Today.finalizes (H := H) (Car := Carried (wider k c committee way (lim f K) dom q) q r) (committee := committee) (locks := wayLocks k c committee way dom f K q r) (f := f) (justified := justified) (honest := honest')
    (enough := enough) (tested := tested) lead fun n hz han hgood => ?_
  have good : ∀ i, g ≤ i → i ≤ n → (q.outcome (wider k c committee way (lim f K) dom q) r).good i := hgood
  have R : ∀ i, a ≤ i → i ≤ n → Round k c committee way (lim f K) dom q r i g := fun i h1 h2 => S.round hN h1 fun i' h3 h4 => good i' h3 (by omega)
  have fol : ∀ i, i ≤ n → Fol k c H committee way dom r f K q i := fun i h1 => S.fol i fun i' h2 h3 => good i' h2 (by omega)
  have awake : ∀ i, g ≤ i → i ≤ n → honest' (4 * i + 2) ⊆ r.up i 2 := fun i h1 h2 => grow.signing.awake i 2 (by omega) (by omega) (by omega)
  exact
    { grow := grow, rules := rules, binds := hr.finality.binds S.few, tied := tied, stores := h.stores, time := hz, start := hgj.trans hja, low := bot
      down := fun _ _ _ _ => signs_down
      held := fun i h1 h2 w t ht X hX h3 => S.rest_car (R i h1 h2).toTurn (fol i h2) (by omega) hX (signs_rest h3)
      one := fun i h1 h2 X D hX hD => (R i h1 h2).carried_one hX (Or.inl hD)
      all := fun _ _ hD => Or.inl hD
      high := fun i h1 h2 => ⟨N, hN.high, by
        rcases (hja.trans h1).lt_or_eq with h3 | rfl
        · exact Or.inl (fol i h2 j h3 N hN.high hN.firm)
        · exact hN.time.elim (fun h => absurd h (by omega)) fun h => by obtain rfl := h.1; exact Or.inr h.2⟩
      leads := fun i h1 h2 p Q hQ X hX => (builds i g (R i h1 h2) p Q (lead i p Q hQ) X hX).trans (grow.signing.proposes i p Q (lead i p Q hQ)).1.1.le
      exact := fun i h1 h2 p Q hQ w hw => (works.leader i (R i h1 h2.le).common p Q hQ w hw).ge
      next := fun i h1 h2 D hD => (R i h1 h2.le).next (Or.inl (Or.inl hD))
      there := fun i h1 h2 v hv D hh hD => let ⟨W, hW, h3⟩ := S.in_time (R i h1 h2).toTurn (fol i h2) (awake i (by omega) h2 (grow.less _ _ (by omega) hv)) hh (Or.inl hD); ⟨W, h.stores v _ _ (by omega) hW, h3⟩
      writes := fun i h1 h2 u hu D hh hD hD' hr' => writes_quick (R i h1 h2.le).toTurn (R (i + 1) (by omega) h2).toTurn (grow.half i (by omega) (by omega)) grow.moves.finite (grow.signing.awake i 6 (by omega) le_rfl (by omega) hu)
        ((R i h1 h2.le).vetoes u (grow.signing.awake i 6 (by omega) le_rfl (by omega) hu))
        (fun e => absurd bot (by rw [← e]; omega)) hD hD' hr'
      tolerated := fun i h1 h2 u hu D hD => Today.tolerated_of h (grow.members i) (grow.half i (by omega) (by omega)) hD (grow.signing.awake i 5 (by omega) (by omega) (by omega) (grow.less _ _ (by omega) hu))
      early := fun i u l ⟨w, hw, hl⟩ => by
        obtain ⟨d, hd, hw⟩ : ∃ d, (d = 1 ∨ d = 2) ∧ w ∈ q u i d := (List.mem_append.1 hw).elim (fun h => ⟨1, Or.inl rfl, h⟩) fun h => ⟨2, Or.inr rfl, h⟩
        obtain ⟨M, hM, e1, -⟩ := hr.moments u i d hd w hw
        exact ⟨M, hl.trans e1, ⟨hM.blocks.1, hM.blocks.2.trans (h.stores u _ _ (by omega))⟩, hM.below, hM.climbs.2.trans ((h.climbs u (4 * i + d) (4 * i + 2) (by omega))), hM.pair⟩ }

/-- **So it is with the walk of today**: leaders build on what is carried (`walk_leads`). -/
theorem Setting.finalizes (S : Setting k c g H committee rank r.domain r f justified K honest q) (hN : Setting.Renewal H k committee r f q a j N)
    (grow : Today.Growing committee (signerLocks k c committee rank f K q r) r f justified K honest e g z) : Today.Finalizes (q.outcome (goldilocks k c committee rank (lim f K) r.domain q) r) r f K e g a z :=
  Setting.finalizes_of (L := f.leaving) (F := f.finalizing) (fun _ _ _ hQ => hQ.1 ▸ rfl) (fun _ _ T _ _ hQ _ hC => walk_leads T hQ hC) S hN S.runs.finality
    (S.runs.tied.toBacked (honest_votes S.runs.enough)) (grow.toBacked S.runs.enough)

/-- **For any quorum rule**, where the chain is that of a run in which everybody voted for what a chain decided. -/
theorem Setting.finalizes_backed {enough tested : B → Set V → Prop} {honest : Nat → Set V} (S : Setting k c g H committee rank r.domain r (f.byAll justified enough) justified K Set.univ q)
    (hN : Setting.Renewal H k committee r (f.byAll justified enough) q a j N) (hr : BackedRuns k c committee rank r f justified K enough q)
    (grow : Today.BackedGrowing committee (signerLocks k c committee rank f K q r) r f justified K honest e enough tested g z) : Today.Finalizes (q.outcome (goldilocks k c committee rank (lim f K) r.domain q) r) r f K e g a z :=
  Setting.finalizes_of (fun _ _ _ hQ => hQ.1 ▸ rfl) (fun _ _ T _ _ hQ _ hC => walk_leads T hQ hC) S hN hr.finality hr.tied grow

/-- **Leaders are on one chain**: a leader builds on the blocks of the sole leaders before it. -/
theorem Setting.leaders_chain (S : Setting k c g H committee rank r.domain r f justified K honest q) (hN : Setting.Renewal H k committee r f q a j N) {n s : Nat} (han : a ≤ n) (hns : n < s)
    (good : (q.outcome (goldilocks k c committee rank (lim f K) r.domain q) r).GoodFrom g s) {p p' : V} {Q Q' : Proposal V B} (hQ : r.OnlyLeader n p Q) (hQ' : (p', Q') ∈ r.leaders (s + 1)) : Q.block ≤ Q'.parent := by
  have R : ∀ i, a ≤ i → i ≤ s → Round k c committee rank (lim f K) r.domain q r i g := fun i h1 h2 => S.round hN h1 fun i' h3 h4 => good i' h3 (by omega)
  have votes : ∀ i, n + 1 ≤ i → i ≤ s → ∀ x ∈ r.voters i, Q.block ≤ r.vote i x := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact fun _ w hw => (walk_leader (R n han (by omega)).common hQ w hw).ge
    | succ i hi ih => exact fun h => (R i (by omega) (by omega)).next (Or.inl (Or.inl (ih (by omega))))
  exact walk_leads (R s (by omega) le_rfl) hQ' (Or.inl (votes s hns le_rfl))

/-- **A sole leader's block extends all roots** until the next count. -/
theorem Setting.root_leads (S : Setting k c g H committee rank r.domain r f justified K honest q) (hN : Setting.Renewal H k committee r f q a j N) {s : Nat} (has : a ≤ s)
    (good : (q.outcome (goldilocks k c committee rank (lim f K) r.domain q) r).GoodFrom g s) {p : V} {Q : Proposal V B} (hQ : (p, Q) ∈ r.leaders (s + 1)) (v : V) {t : Nat} (ht : t ≤ 4 * s + 6) : (K v t).root ≤ Q.parent :=
  have R := S.round hN has good
  walk_leads R hQ (R.root v t (by omega))
end

theorem finalityGrows {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} : FinalityGrows V B k c := by
  intro committee rank r f justified K honest q e g H a z P o hr some few grow hren
  have S : Setting k c g H committee rank r.domain r f justified K honest q := ⟨⟨hr.ruled, given_from hr (fun s => (Set.ncard_pos (Set.toFinite _)).2 (some s)) few, grow.few, hren.old⟩, fun s hs v hv i h1 h2 => (hren.stayed s hs v hv i h1 h2).imp_right (later_of (way := Way.walk rank) (dom := r.domain) hren.raised)⟩
  obtain ⟨j, N, hN⟩ := renewal_of (k := k) (c := c) (committee := committee) (way := Way.walk rank) (Φ := fun v t => (K v t).limits f) (dom := r.domain) (q := q) (r := r) (f := f) (H := H) hren.raised
  exact S.finalizes hN grow

end Consensus.Layers.Optimistic

set_option linter.style.whitespace false

/-- info: 'Consensus.Layers.Optimistic.finalityGrows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Optimistic.finalityGrows
end

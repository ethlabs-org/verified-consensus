module
public import ConsensusLeanLayers.Check.QuickRound

public section

/-! # The claims of optimistic confirmation, from a good start

Not part of the design and not measured. The core is `follow`: in a good run all later votes extend
what was fixed before. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Optimistic

open Chain Finality Framed Relation

section
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V} {way : Way V B} {Φ : V → Nat → Limits B} {dom : V → Nat → Set B} {q : Quick V B} {r : Run V B}

/-- A good slot whose votes extend all that was fixed before. -/
structure Slot (k c : Nat) (committee : Nat → Set V) (way : Way V B) (Φ : V → Nat → Limits B) (dom : V → Nat → Set B) (q : Quick V B) (r : Run V B) (s : Nat) : Prop extends
    Turn k c committee way Φ dom q r s where
  before : ∀ j < s, ∀ X, Fixed q r j X → (r.outcome (wider k c committee way Φ dom q)).AllVoteFor s X

namespace Slot
variable {s : Nat} (T : Slot k c committee way Φ dom q r s)
include T

theorem holds_carried {u i X} (hi : i ≤ s) (hX : X ∈ (wider k c committee way Φ dom q).holds r u i) : (Carried (wider k c committee way Φ dom q) q r s) X := by
  rcases way_holds_fixed hX with ⟨j, hj, h⟩ | h | ⟨h, -⟩
  · exact Or.inl (T.before j (by omega) X h)
  · rcases hi.lt_or_eq with hi | rfl
    · exact Or.inl (T.before i hi X (Or.inr h))
    · exact Or.inr h
  · exact absurd (T.few (i + 1) (Nat.zero_le _)) (not_lt.2 h)
theorem root_carried {v t} (ht : t ≤ 4 * (s + 1) + 2) : (Carried (wider k c committee way Φ dom q) q r s) (Φ v t).root := by
  refine T.down (T.chain.climbs v t _ ht) ?_
  rcases T.law.root v (s + 1) with h | ⟨u, i, hi, X, hX, h⟩
  · exact Or.inl fun x _ => h.le.trans bot_le
  · exact T.down h (T.holds_carried (by omega) hX)
theorem uncontested {C} (hC : ∀ X, (Carried (wider k c committee way Φ dom q) q r s) X → OneChain C X) : r.Uncontested (wider k c committee way Φ dom q) (s + 1) C := fun _ _ hi X hX => hC X (T.holds_carried (by omega) hX)

/-- A voter is ready. -/
theorem ready {w} (hw : w ∈ r.up s 5) : r.Ready (wider k c committee way Φ dom q) w s := fun _ _ hi X hX hr =>
  ⟨X, T.chain.stores w _ _ (by omega) (T.there (T.holds_carried hi hX) (T.chain.before s 2 5 (by omega) hw) ((T.chain.climbs w (4 * s + 2) (4 * s + 5) (by omega)).trans hr)), le_rfl⟩

/-- **Such a slot is a round.** -/
theorem asRound [works : way.Works k c committee Φ dom q r] : Round k c committee way Φ dom q r s := by
  obtain ⟨qr, hq, -⟩ := T.reading
  have clear : ∀ C, (∀ X, Carried (wider k c committee way Φ dom q) q r s X → OneChain C X) → Clear Φ dom (wider k c committee way Φ dom q) r (s + 1) C := fun C hC => hq ▸ qr.isClear _ _ (T.uncontested hC)
  refine ⟨T.toTurn, fun v t h => T.root_carried h, clear, fun C hC w hw hW => ((clear C hC).2 w s rfl (T.chain.before s 4 5 (by omega) (T.chain.joined s hw))).2 hw (T.ready (T.chain.joined s hw)) hW,
    fun v t h E hE hall => T.law.free v (s + 1) t h E hE fun u i hi X hX => hall X (T.holds_carried (by omega) hX),
    fun v _ t _ h C hC hall hq => T.late v (s + 1) t (by omega) t le_rfl C hC (T.uncontested hall) hq, fun w hw X hX => ?_, fun w hw X hX => ?_, fun w hw X hX => ?_⟩
  · rcases way_binds_from hX with ⟨Y, hY, h⟩ | ⟨h, -⟩
    · exact T.down h (T.holds_carried le_rfl hY)
    · change 4 * s + 4 = 4 * s + 5 at h; omega
  · rcases way_binds_from hX with ⟨Y, hY, h⟩ | ⟨-, h⟩
    · exact Or.inl (T.down h (T.holds_carried le_rfl hY))
    · exact Or.inr h
  · rcases way_vetoes_from hX with ⟨Y, hY, h⟩ | h
    · exact Or.inl (T.down h (T.holds_carried le_rfl hY))
    · exact Or.inr h

/-- What the next votes extend. -/
@[expose] def Solid (_ : Slot k c committee way Φ dom q r s) (X : B) : Prop := (Carried (wider k c committee way Φ dom q) q r s) X ∨ r.Found s X
theorem fixed_solid {X} (hX : Fixed q r s X) : T.Solid X := hX.elim Or.inr fun h => Or.inl (Or.inr h)

variable [works : way.Works k c committee Φ dom q r]
include works
theorem solid_one {X Y} (hX : T.Solid X) (hY : T.Solid Y) : OneChain X Y :=
  T.toTurn.solid_one hX hY
/-- **All votes of the next slot extend it.** -/
theorem next {C} (hC : T.Solid C) : (Outcome.AllVoteFor (Run.outcome r (wider k c committee way Φ dom q))) (s + 1) C := T.asRound.next hC
/-- What a node confirms is such a block. -/
theorem confirmed {v C} (hC : r.Confirms (wider k c committee way Φ dom q) v s C) : T.Solid C := T.asRound.confirmed hC
/-- Every awake node confirms what all voted for. -/
theorem confirms {v C} (hC : (Outcome.AllVoteFor (Run.outcome r (wider k c committee way Φ dom q))) s C) (hv : v ∈ r.awake s) : r.Confirms (wider k c committee way Φ dom q) v s C := T.asRound.confirms hC hv
end Slot

/-! ## From a good start -/

namespace Given
variable (G : Given k c committee way Φ dom q r) [works : way.Works k c committee Φ dom q r]
include G works

/-- **In a good run all votes extend what was fixed before.** -/
theorem follow : ∀ s, (∀ i < s, (Quick.outcome q (wider k c committee way Φ dom q) r).good i) → ∀ j < s, ∀ X, Fixed q r j X → (Outcome.AllVoteFor (Run.outcome r (wider k c committee way Φ dom q))) s X := by
  intro s
  induction s with
  | zero => omega
  | succ s ih =>
    intro hs j hj X hX
    have T : Slot k c committee way Φ dom q r s := { G with good := (hs s (Nat.lt_succ_self s)).1, arrive := (hs s (Nat.lt_succ_self s)).2, before := ih fun i hi => hs i (by omega) }
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
    · exact T.next (Or.inl (Or.inl (T.before j h X hX)))
    · exact T.next (T.fixed_solid hX)
theorem slot {s} (hs : ∀ i ≤ s, (Quick.outcome q (wider k c committee way Φ dom q) r).good i) : Slot k c committee way Φ dom q r s :=
  { G with good := (hs s le_rfl).1, arrive := (hs s le_rfl).2, before := G.follow s fun i hi => hs i hi.le }
theorem later {s} (hs : ∀ i ≤ s, (Quick.outcome q (wider k c committee way Φ dom q) r).good i) {C} (hC : (G.slot hs).Solid C) : ∀ s' ≥ s, (∀ i ≤ s', (Quick.outcome q (wider k c committee way Φ dom q) r).good i) → (Outcome.AllVoteFor (Run.outcome r (wider k c committee way Φ dom q))) (s' + 1) C := by
  intro s' h
  induction s', h using Nat.le_induction with
  | base => exact fun _ => (G.slot hs).next hC
  | succ n hn ih => exact fun h => (G.slot h).next (Or.inl (Or.inl (ih fun i hi => h i (by omega))))

theorem solid_safe {s} (hs : ∀ i ≤ s, (Quick.outcome q (wider k c committee way Φ dom q) r).good i) {C} (hC : (G.slot hs).Solid C) :
    (∀ s' ≥ s, (Quick.outcome q (wider k c committee way Φ dom q) r).Settled k 0 s' → (Outcome.AllVoteFor (Run.outcome r (wider k c committee way Φ dom q))) (s' + 1) C) ∧ (∀ s' > s, (Quick.outcome q (wider k c committee way Φ dom q) r).Settled k 0 s' → ∀ w ∈ r.awake s', r.Confirms (wider k c committee way Φ dom q) w s' C) ∧
      ∀ s' ≥ s, ∀ hs' : ∀ i ≤ s', (Quick.outcome q (wider k c committee way Φ dom q) r).good i, (G.slot hs').Solid C := by
  have all : ∀ s' > s, (∀ i ≤ s', (Quick.outcome q (wider k c committee way Φ dom q) r).good i) → (Outcome.AllVoteFor (Run.outcome r (wider k c committee way Φ dom q))) s' C := fun s' h hs' => by
    obtain ⟨n, rfl⟩ : ∃ n, s' = n + 1 := ⟨s' - 1, by omega⟩
    exact G.later hs hC n (by omega) fun i hi => hs' i (by omega)
  refine ⟨fun s' h hs' => G.later hs hC s' h fun i => hs'.1 i (Nat.zero_le i), fun s' h hs' w hw => ?_, fun s' h hs' => ?_⟩
  · exact (G.slot fun i => hs'.1 i (Nat.zero_le i)).confirms (all s' h fun i => hs'.1 i (Nat.zero_le i)) hw
  · rcases h.lt_or_eq with h | rfl
    · exact Or.inl (Or.inl (all s' h hs'))
    · exact hC

/-- **Safe**, also what is shown early. -/
theorem safe : (Quick.outcome q (wider k c committee way Φ dom q) r).Safe k 0 ∧ q.Safe (Quick.outcome q (wider k c committee way Φ dom q) r) k 0 := by
  have good : ∀ {s}, (Quick.outcome q (wider k c committee way Φ dom q) r).Settled k 0 s → ∀ i ≤ s, (Quick.outcome q (wider k c committee way Φ dom q) r).good i := fun hs i => hs.1 i (Nat.zero_le i)
  have pair : ∀ {s s' C C'} (hs : (Quick.outcome q (wider k c committee way Φ dom q) r).Settled k 0 s) (hs' : (Quick.outcome q (wider k c committee way Φ dom q) r).Settled k 0 s'), (G.slot (good hs)).Solid C → (G.slot (good hs')).Solid C' → OneChain C C' := by
    intro s s' C C' hs hs' h h'
    rcases le_total s s' with hle | hle
    · exact (G.slot (good hs')).solid_one ((G.solid_safe (good hs) h).2.2 s' hle (good hs')) h'
    · exact (G.slot (good hs)).solid_one h ((G.solid_safe (good hs') h').2.2 s hle (good hs))
  have shown : ∀ {s v C} (hs : (Quick.outcome q (wider k c committee way Φ dom q) r).Settled k 0 s), q.Shows v s C → (G.slot (good hs)).Solid C := fun hs ⟨L, hL, h⟩ => Or.inl (Or.inr ⟨_, L, hL, h⟩)
  constructor
  · intro s v C hs hC
    have hC := (G.slot (good hs)).confirmed hC
    obtain ⟨h1, h2, -⟩ := G.solid_safe (good hs) hC
    exact ⟨h1, h2, fun s' v' C' hs' hC' => pair hs hs' hC ((G.slot (good hs')).confirmed hC')⟩
  · intro s v C hs hC
    have hC := shown hs hC
    obtain ⟨h1, h2, -⟩ := G.solid_safe (good hs) hC
    exact ⟨h1, h2, fun s' v' C' hs' hC' => pair hs hs' hC (hC'.elim (G.slot (good hs')).confirmed (shown hs'))⟩

/-- **Live**, for what this way asks of a sole leader. -/
theorem live : (way.led r (Quick.outcome q (wider k c committee way Φ dom q) r)).Live k 0 := by
  intro s p Q hs ho _ s' h1 h2 v hv
  have hs : (Quick.outcome q (wider k c committee way Φ dom q) r).Settled k 0 s := hs
  have h2 : (Quick.outcome q (wider k c committee way Φ dom q) r).GoodFrom (s + 1) s' := h2
  have g : ∀ i ≤ s', (Quick.outcome q (wider k c committee way Φ dom q) r).good i := fun i hi => (Nat.lt_or_ge s i).elim (fun h => h2 i h hi) fun h => hs.1 i (Nat.zero_le i) h
  have h3 : (Outcome.AllVoteFor (Run.outcome r (wider k c committee way Φ dom q))) (s + 1) Q.block := fun w hw => (works.leader s (G.slot fun i hi => g i (by omega)).asRound.common p Q ho w hw).ge
  refine (G.slot g).confirms ?_ hv
  rcases Nat.lt_or_ge (s + 1) s' with h4 | h4
  · obtain ⟨n, rfl⟩ : ∃ n, s' = n + 1 := ⟨s' - 1, by omega⟩
    exact G.later (s := s + 1) (fun i hi => g i (by omega)) (Or.inl (Or.inl h3)) n (by omega) fun i hi => g i (by omega)
  · obtain rfl : s' = s + 1 := by omega
    exact h3

theorem quick_live (rule : q.Rule (Today.locks count committee k c) Φ (Fresh.fast k c way.moved) count committee way.ballot r) : q.Live count committee (way.led r (Quick.outcome q (wider k c committee way Φ dom q) r)) k 0 := by
  intro s p Q hs hon ho hq v hv hv'
  have hs : (Quick.outcome q (wider k c committee way Φ dom q) r).Settled k 0 s := hs
  have T := G.slot fun i => hs.1 i (Nat.zero_le i)
  refine T.asRound.fast rule (p := p) ho hon hq hv (G.chain.before (s + 1) 2 6 (by omega) hv') ?_
  rintro M ((hM | hM) | hM)
  · exact T.holds_carried le_rfl (way_stock_holds (Or.inl hM))
  · exact T.holds_carried le_rfl (way_stock_holds (Or.inr hM))
  · rw [stock_new] at hM; exact hM.elim
end Given
end

end Consensus.Layers.Optimistic
end

module
public import ConsensusLeanTest.Layers.Check.TodayCallsRun
public import ConsensusLeanTest.Layers.Check.TodayCallsStep
public import ConsensusLeanTest.Layers.Combined.TodayFinality
import ConsensusLeanTest.Layers.Slots.TodayRunKnown

public section

/-! # Nodes when they sign for finality

Not part of the design and not measured.

A node signs at a time after it has taken its own block and its own vote of this time.

* What it knows then lies between what it knows at this time and at the next (`own_known`).
* The fast lock that it wrote with its last count is still there (`new_lock`): below it may have
  moved back with the vote since then, but not below a block that finality lets the node cross and
  that few oppose. -/

/-! ## Own calls -/

namespace Consensus.Layers.TodayCalls

open Chain Finality Framed Node

variable {V B : Type} [PartialOrder B] [OrderBot B] {P : Parts V B} {r : Run P}

/-- After the first of its own calls a node learns nothing more from them. -/
theorem own_same {v : V} {t : Nat} : ∀ {i : Nat}, r.OwnFirst v t (i + 1) →
    (r.within v t (i + 1)).known = (r.within v t 1).known
  | 0, _ => rfl
  | i + 1, ho => by
    have ho' : r.OwnFirst v t (i + 1) := fun a ha =>
      ho a (List.take_subset_take_left _ (Nat.le_succ (i + 1)) ha)
    have ih := own_same ho'
    rcases Nat.lt_or_ge (i + 1) (len r v t) with hi | hi
    swap
    · rw [within_len (hi.trans (Nat.le_succ _)), ← within_len hi]
      exact ih
    obtain ⟨d, -, ed, e⟩ := within_succ hi
    have hd := ho d (List.mem_of_getElem? (i := i + 1) (by
      rw [List.getElem?_take_of_lt (Nat.lt_succ_self _)]
      exact ed))
    rw [e]
    rcases hd with ⟨b, hb, rfl⟩ | ⟨X, rfl⟩
    swap
    · rw [Slots.TodayRun.take_known _ _ (by simp)]
      exact ih
    -- the block was the first call already
    have hl : 0 < len r v t := by omega
    obtain ⟨d, -, ed', e'⟩ := within_succ hl
    obtain rfl : d = .block b := by
      have : (r.step v t)[0]? = some (.block b) := by
        unfold Run.step
        rw [hb]
        rfl
      exact Option.some.inj (ed'.symm.trans this)
    have hR : Refuses P.text (r.within v t (i + 1)).known ((t + 1 - 1) / 4) b := by
      rw [ih, e']
      by_cases h : Refuses P.text (r.within v t 0).known ((t + 1 - 1) / 4) b
      · have : ((r.within v t 0).take (t + 1) (.block b)).known = (r.within v t 0).known := by
          unfold State.take
          dsimp only
          rw [ite_eq_left h]
        rwa [this]
      · rw [Slots.TodayRun.take_block_known _ _ h]
        refine .inl ?_
        rw [(learn_ok P.text ((fine v t).2 0).sane (not_not.1 fun h' => h (.inr (.inl h')))).2.2]
        exact Or.inl rfl
    unfold State.take
    dsimp only
    rw [ite_eq_left hR]
    exact ih

/-- **What a node knows when it has taken its own block** lies between what it knows at this time
and at the next. -/
theorem own_known (h : r.Follows) {v : V} {t i : Nat} (ho : r.OwnFirst v t i) :
    Grows (r.knows v t) (r.within v t i).known ∧
      Grows (r.within v t i).known (r.knows v (t + 1)) := by
  have h1 : Grows (r.state v t).known (r.within v t i).known :=
    (later_within v t (Nat.zero_le i)).1.grows
  have h2 : Grows (r.within v t i).known (r.state v (t + 1)).known := by
    have := (later_within (r := r) v t (Nat.le_max_left i (len r v t))).1.grows
    rw [within_len (Nat.le_max_right i _)] at this
    rwa [← (succ_view v t).2.1] at this
  constructor
  · refine Grows.trans ?_ h1
    by_cases ht : t % 4 = 1 ∧ 5 ≤ t
    · obtain ⟨s, rfl⟩ : ∃ s, t = 4 * s + 5 := ⟨t / 4 - 1, by omega⟩
      change Grows (r.at v (4 * s + 5)).known _
      rw [at_vote]
      exact (voting_later h v s).2.1.grows
    · change Grows (r.at v t).known _
      rw [show r.at v t = r.state v t from ite_eq_right ht]
      exact .refl _
  · by_cases ht : (t + 1) % 4 = 1 ∧ 5 ≤ t + 1
    swap
    · change Grows _ (r.at v (t + 1)).known
      rwa [show r.at v (t + 1) = r.state v (t + 1) from ite_eq_right ht]
    obtain ⟨s, rfl⟩ : ∃ s, t = 4 * s + 4 := ⟨t / 4 - 1, by omega⟩
    change Grows _ (r.at v (4 * s + 5)).known
    rw [at_vote]
    rcases voting_cases (r := r) v s with ⟨j, -, -, -, e, -⟩ | ⟨-, e, -⟩ <;> rw [e]
    swap
    · exact h2
    rcases Nat.lt_or_ge (j + 1) i with hi | hi
    · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have hj : r.OwnFirst v (4 * s + 4) (j + 1) := fun a ha =>
        ho a (List.take_subset_take_left _ hi.le ha)
      rw [own_same ho, own_same hj]
      exact .refl _
    · exact (later_within v _ hi).1.grows

/-! ## The last fast lock -/

section Locks
variable {k c : Nat} {committee : Nat → Set V} {x : Text V B}
  {r : Run (goldilocks k c committee x)}

/-- A block at or below a lock that can stay there bounds where the lock moves. -/
private theorem le_highest {p : B → Prop} (ht : Chain.Tree B)
    (hf : ∀ b : B, {a | a ≤ b}.Finite) {C X : B} (hC : C ≤ X) (hp : p C) :
    C ≤ highestUpTo p X := by
  have hex : ∃ Z, IsGreatest {D | D ≤ X ∧ p D} Z :=
    greatest ((hf X).subset fun _ h => h.1) ⟨C, hC, hp⟩ fun a ha b hb => ht _ _ X ha.1 hb.1
  unfold highestUpTo
  rw [dite_eq_left hex]
  exact hex.choose_spec.2 ⟨hC, hp⟩

/-- **The fast lock of the last count is still there when a node signs.** -/
theorem new_lock [Finite V] (h : r.Follows) (hx : x.Valid) (hk : 2 ≤ k) (hc : 2 ≤ c) {u : V}
    {j t i : Nat} (h1 : 4 * j + 6 ≤ t) (h2 : t ≤ 4 * j + 9) (hu : u ∈ r.upTo j 6)
    (hu' : t = 4 * j + 9 → u ∈ r.upTo (j + 1) 5) (ho : r.OwnFirst u t i) {L : Lock B}
    (hL : L ∈ Today.newLocks k c committee (lim r) (Pp k c committee x r) r.paper u j) {C : B}
    (hC : C ≤ L.block) (hf : ∀ t', 4 * j + 6 ≤ t' → t' ≤ t → C ∈ (lim r u t').cross)
    (hf' : C ∈ ((r.within u t i).known.limits x.record).cross)
    (ho' : 4 * j + 8 ≤ t → Tolerated (fun _ A => A.ncard) committee (j + 1)
      (r.paper.view twoProposals u (j + 1)) C) :
    ∃ L', (j, L') ∈ LockState.locks (B := B) (r.within u t i).locks ∧ L'.kind = "fast" ∧
      C ≤ L'.block ∧ j + 2 ≤ L'.last := by
  classical
  obtain ⟨hkind, hne, hlast, hG⟩ := hL
  obtain ⟨R, hR, -⟩ := hG.1.1.1
  have hR : r.paper.result u j = some R := hR
  -- the count writes the lock
  obtain ⟨old5, b5⟩ := next_lk h (kept h u j)
  have e6 := count_lk h hu
  set l := lim r u (4 * j + 6) with hl
  let trim : Nat × Lock B → Nat × Lock B := fun y => (y.1, l.pull y.2 y.2)
  let old := {y ∈ (lk r u (4 * j + 5)).locks | j < y.2.last}
  have tN : {L | ∃ i < j, (i, L) ∈ trim '' old} = (Lk k c committee r).trims u j ''
      (Lk k c committee r).next u (did r u) j ((Lk k c committee r).held u (did r u) j) := by
    rw [← b5]
    ext L
    constructor
    · rintro ⟨i, h1, ⟨j', L'⟩, ⟨h2, h3⟩, h4⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
      exact ⟨L', ⟨j', h1, h2, h3⟩, rfl⟩
    · rintro ⟨L', ⟨i, h1, h2, h3⟩, rfl⟩
      exact ⟨i, h1, (i, L'), ⟨h2, h3⟩, rfl⟩
  have hn : (r.paper.notes u j).result ≠ none := by
    change r.paper.result u j ≠ none
    rw [hR]
    exact nofun
  have m6 : (j, l.pull L L) ∈ (lk r u (4 * j + 6)).locks := by
    rw [e6]
    change _ ∈ (if (r.paper.notes u j).result = none then _ else _)
    rw [ite_eq_right hn]
    refine ⟨(j, L), .inr ⟨rfl, .inr ?_⟩, rfl⟩
    change L ∈ fastLocks _ _ _ _ _ {L | ∃ i < j, (i, L) ∈ trim '' old}
    rw [tN]
    refine ⟨hkind, hne, hlast, ?_⟩
    have e : (lk r u (4 * j + 5)).past j (r.paper.notes u j) j le_rfl = r.paper.notes u j := by
      simp [LockState.past]
    rw [e]
    exact hG
  -- it binds the next votes
  have last : j + 2 ≤ L.last := by
    rcases down_count h hk hc u j _ m6 with h' | ⟨L', h', -⟩
    · exact h'
    · exact absurd (old5 _ h') (lt_irrefl j)
  have tree := hx.rules.tree
  -- where a lock moves inside limits
  have stay : ∀ {l : Framed.Limits B} {L L' : Lock B}, C ∈ l.cross → C ≤ L.block →
      C ≤ L'.block → L.kind = "fast" → L'.kind = "fast" →
        (l.pull L L').kind = "fast" ∧ C ≤ (l.pull L L').block := fun h1 h2 h3 h4 h5 => by
    refine ⟨?_, le_highest tree hx.finite h2 (.inl ⟨h1, h3⟩)⟩
    change (if _ then _ else _) = _
    rw [ite_eq_left (h1.1.trans h2)]
    exact h5
  obtain ⟨k1, b1⟩ := stay (hf (4 * j + 6) le_rfl h1) hC hC hkind hkind
  -- with the vote it moves again
  have voted : u ∈ r.paper.up (j + 1) 5 → 4 * j + 8 ≤ t → C ∈ (lim r u (4 * (j + 1) + 5)).cross →
      ∃ L', (j, L') ∈ LockState.locks (B := B) (r.voting u (j + 1)).locks ∧ L'.kind = "fast" ∧
        C ≤ L'.block ∧ j + 2 ≤ L'.last := by
    intro hu5 ht hcr
    obtain ⟨e, -⟩ := settled_lk h hu5
    refine ⟨mv r u (j + 1) (l.pull L L), ?_, ?_⟩
    · rw [show LockState.locks (B := B) (r.voting u (j + 1)).locks = _ from e]
      exact ⟨l.pull L L, m6, last, rfl⟩
    · obtain ⟨k2, b2⟩ := stay (l := lim r u (4 * (j + 1) + 5)) (L := l.pull L L)
        (L' := givingUp (fun _ A => A.ncard) committee (j + 1)
          (r.paper.view twoProposals u (j + 1)) (l.pull L L)) hcr b1
        (le_highest tree hx.finite b1 (ho' ht)) k1 k1
      exact ⟨k2, b2, last⟩
  have calm : ∀ {a b : (goldilocks k c committee x).keeper.State},
      Calm (goldilocks k c committee x) a b →
        LockState.locks (B := B) b = LockState.locks (B := B) a := fun h => (calm_lk h).1
  have s7 := calm (still_step (r := r) u (t := 4 * j + 6) (by omega) (by omega)).1
  have s8 := calm (still_step (r := r) u (t := 4 * j + 7) (by omega) (by omega)).1
  have done : LockState.locks (B := B) (r.within u t i).locks =
      LockState.locks (B := B) (r.state u (4 * j + 6)).locks →
        ∃ L', (j, L') ∈ LockState.locks (B := B) (r.within u t i).locks ∧ L'.kind = "fast" ∧
          C ≤ L'.block ∧ j + 2 ≤ L'.last := fun e => ⟨_, by rw [e]; exact m6, k1, b1, last⟩
  obtain rfl | rfl | rfl | rfl : t = 4 * j + 6 ∨ t = 4 * j + 7 ∨ t = 4 * j + 8 ∨ t = 4 * j + 9 := by
    omega
  · exact done (calm (still_first (r := r) u _ i fun s hs => by omega).1)
  · exact done ((calm (still_first (r := r) u _ i fun s hs => by omega).1).trans s7)
  · by_cases hv : ∃ i' ≤ i, (r.within u (4 * j + 8) i').voted = j + 2
    · -- it voted for its own block
      obtain ⟨i', hi', hv⟩ := hv
      have hex : ∃ i, (r.within u (4 * (j + 1) + 4) i).voted = j + 1 + 1 := ⟨i', hv⟩
      have hle : Nat.find hex ≤ i := (Nat.find_min' hex hv).trans hi'
      have e : r.voting u (j + 1) = r.within u (4 * (j + 1) + 4) (Nat.find hex) := dite_eq_left hex
      have h0 : Nat.find hex ≠ 0 := fun h0 => by
        have h3 := Nat.find_spec hex
        rw [h0] at h3
        have := (voted_late (r := r) u (j + 1) (4 * (j + 1) + 4)).1 h3
        omega
      obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero h0
      obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, by omega⟩
      have same : (r.voting u (j + 1)).known = (r.within u (4 * j + 8) (p + 1)).known := by
        rw [e, hq]
        exact (own_same fun a ha => ho a (List.take_subset_take_left _ (by omega) ha)).trans
          (own_same ho).symm
      obtain ⟨L', h3, h4⟩ := voted (.inr ⟨rfl, hex⟩) le_rfl (by
        rw [lim_vote]
        change C ∈ ((r.voting u (j + 1)).known.limits x.record).cross
        rwa [same])
      refine ⟨L', ?_, h4⟩
      have := calm (still_then (r := r) u (j + 1) (Nat.find_spec hex) (p + 1) hle).1.1
      rw [show LockState.locks (B := B) (r.within u (4 * j + 8) (p + 1)).locks = _ from this,
        ← e]
      exact h3
    · refine done (((calm (still_first (r := r) u _ i fun s hs i' hi' hv' => ?_).1).trans s8).trans
        s7)
      exact hv ⟨i', hi', hv'.trans (by omega)⟩
  · have hu5 := hu' rfl
    obtain ⟨L', h3, h4⟩ := voted (.inl hu5) (by omega) (hf _ (by omega) le_rfl)
    refine ⟨L', ?_, h4⟩
    have e1 := calm ((still_vote h u (j + 1)).1 (.inl hu5)).1
    have e2 := calm (still_first (r := r) u (4 * j + 9) i fun s hs => by omega).1
    rw [e2.trans e1]
    exact h3

end Locks

end Consensus.Layers.TodayCalls
end

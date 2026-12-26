module
public import ConsensusLeanTest.Layers.Check.GiveUp
public import ConsensusLeanTest.Layers.Combined.NodeTodayObligations

public section

/-! # A check of the keeper of locks of any rule

Not part of the design and not measured. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Node

open Chain

/-- The keeper after the slots before `s`: its live locks are those that are held, and it knows
every result since the last gap. -/
structure Knows {V B : Type} (k : Nat) (Λ : Locks V B) (v : V) (D : Diary V B) (s : Nat) (st : LockState B) : Prop where
  held : st.before s = Λ.held v D s
  old : ∀ x ∈ st.locks, x.1 < s
  results : ∀ i < s, s ≤ i + k → (∀ i' < s, i < i' → (D.notes i').result ≠ none) → st.results i = (D.notes i).result

theorem locksKept : LocksKept := by
  intro V B _ k ρ moves hS hR hM v D turn hc hon
  let Λ : Locks V B := { writes := ρ, moves := fun _ => moves }
  have left : ∀ s S H, Λ.left v s S H = Λ.moved v s S H := fun _ _ _ => Set.image_id' _
  have stored : ∀ s H, Λ.stored v D s H = H := fun s H => by unfold Locks.stored; split; exacts [rfl, Set.image_id' _]
  have trims : ∀ s H, Λ.trims v s '' H = H := fun _ _ => Set.image_id' _
  -- a slot that is not counted changes nothing
  have idle : ∀ s, turn s ≠ .counts → Λ.held v D (s + 1) = {L ∈ Λ.held v D s | s + 2 ≤ L.last} := by
    intro s hs
    have h1 := hon s hs
    have e : Λ.next v D s (Λ.held v D s) = Λ.held v D s := by
      have h0 : ¬ D.settles s := fun h => hs ((hc s).1 h)
      unfold Locks.next
      rw [ite_eq_right h0]
    rw [Locks.held]
    simp only [e, stored, trims]
    ext L
    constructor
    · rintro ⟨h | h, h3⟩
      · exact ⟨h, h3⟩
      · obtain ⟨R, hR, _⟩ := hS.rests s _ _ L h h3
        exact absurd (h1.symm.trans hR) (Option.some_ne_none R).symm
    · exact fun h => ⟨Or.inl h.1, h.2⟩
  have next : ∀ {s} {st : LockState B}, Knows k Λ v D s st → ∀ {st' : LockState B}, st'.locks = st.locks → turn s ≠ .counts →
      (st'.results = st.results ∨ st'.results = fun _ => none) → (∀ i ≥ s, st.results i = none) → Knows k Λ v D (s + 1) st' := by
    intro s st K st' hl ht hr hs
    refine ⟨?_, fun x hx => (K.old x (hl ▸ hx)).trans (Nat.lt_succ_self s), fun i hi hk hn => ?_⟩
    · rw [idle s ht, ← K.held]
      ext L
      simp only [LockState.before, hl, Set.mem_ofPred_eq]
      exact ⟨fun ⟨i, h1, h2, h3⟩ => ⟨⟨i, K.old _ h2, h2, by omega⟩, h3⟩, fun ⟨⟨i, h1, h2, _⟩, h3⟩ => ⟨i, by omega, h2, h3⟩⟩
    · obtain rfl : i = s := by
        by_contra hne
        exact hn s (Nat.lt_succ_self s) (by omega) (hon s ht)
      rw [hon i ht]
      rcases hr with hr | hr <;> rw [hr]
      exact hs i le_rfl
  have late : ∀ s, ∀ i ≥ s, ((lockKeeper k ρ moves).after D turn s).results i = none := by
    intro s
    induction s with
    | zero => exact fun _ _ => rfl
    | succ s ih =>
      intro i hi
      rw [Keeper.after]
      split
      · change (if i = s then _ else if s < i + k then _ else none) = none
        rw [ite_eq_right (by omega), ih i (by omega), ite_self]
      · rfl
      · exact ih i (by omega)
  have key : ∀ s, Knows k Λ v D s ((lockKeeper k ρ moves).after D turn s) := by
    intro s
    induction s with
    | zero => exact ⟨Set.eq_empty_of_forall_notMem fun L ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _), fun _ h => h.elim, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ s ih =>
      have hs := late s
      rw [Keeper.after]
      split
      next ht =>
        set st := (lockKeeper k ρ moves).after D turn s
        have hw : ρ s (st.past s (D.notes s)) (moves s (D.used s) '' st.before s) = ρ s (fun i _ => D.notes i) (Λ.moved v s (D.used s) (Λ.held v D s)) := by
          rw [ih.held]
          refine (hR s _ _ _ (by simp [LockState.past]) fun i h1 h2 h3 => ?_).symm
          rcases h1.eq_or_lt with rfl | h1
          · simp [LockState.past]
          · simp only [LockState.past, ite_eq_right h1.ne]
            exact (ih.results i h1 (by omega) fun i' h4 h5 => h3 i' h4.le h5).symm
        refine ⟨?_, ?_, fun i hi hk hn => ?_⟩
        · rw [Locks.held]
          simp only [Locks.next, (hc s).2 ht, ite_true, stored, trims]
          change _ = {L ∈ Λ.moved v s (D.used s) (Λ.held v D s) ∪ ρ s (fun i _ => D.notes i) (Λ.moved v s (D.used s) (Λ.held v D s)) | s + 2 ≤ L.last}
          rw [← hw]
          ext L
          constructor
          · rintro ⟨i, h1, ⟨L', h2, h3, rfl⟩ | ⟨h2, h3⟩, h4⟩
            · refine ⟨Or.inl ⟨L', ih.held ▸ ⟨i, ih.old _ h2, h2, h3⟩, rfl⟩, h4⟩
            · exact ⟨Or.inr h3, h4⟩
          · rintro ⟨⟨L', h1, rfl⟩ | h1, h4⟩
            · obtain ⟨i, h2, h3, h5⟩ : L' ∈ st.before s := ih.held ▸ h1
              exact ⟨i, by omega, Or.inl ⟨L', h3, h5, rfl⟩, h4⟩
            · exact ⟨s, Nat.lt_succ_self s, Or.inr ⟨rfl, h1⟩, h4⟩
        · rintro x (⟨L, h1, -⟩ | ⟨h1, -⟩)
          · exact (ih.old _ h1).trans (Nat.lt_succ_self s)
          · exact h1 ▸ Nat.lt_succ_self s
        · change (if i = s then _ else if s < i + k then _ else none) = _
          split
          · next h => rw [h]
          · rw [ite_eq_left (by omega)]
            exact ih.results i (by omega) (by omega) fun i' h1 h2 => hn i' (by omega) h2
      next ht => exact next ih rfl (by simp [ht]) (Or.inr rfl) hs
      next ht => exact next ih rfl (by simp [ht]) (Or.inl rfl) hs
  intro s
  have now : ∀ votes, (lockKeeper k ρ moves).binds ((lockKeeper k ρ moves).after D turn s) s votes = Lock.block '' Λ.moved v s votes (Λ.held v D s) := by
    intro votes
    rw [← (key s).held]
    rfl
  refine ⟨now, fun hs => ?_⟩
  rw [left, ← now]
  rw [Keeper.after, (hc s).1 hs]
  dsimp only
  · set st := (lockKeeper k ρ moves).after D turn s
    change Lock.block '' (moves s (D.used s) '' _) = Lock.block '' (moves s (D.used s) '' _)
    congr 1
    ext L
    constructor
    · rintro ⟨M, ⟨i, h1, ⟨L', h2, h3, h4⟩ | ⟨h2, _⟩, h5⟩, rfl⟩
      · obtain rfl : M = _ := h4
        exact ⟨L', ⟨i, h1, h2, h3⟩, (hM.twice s _ L').symm⟩
      · exact absurd h2 h1.ne
    · rintro ⟨L', ⟨i, h1, h2, h3⟩, rfl⟩
      exact ⟨_, ⟨i, h1, Or.inl ⟨L', h2, h3, rfl⟩, (hM.last s _ L').symm ▸ h3⟩, hM.twice s _ L'⟩

end Consensus.Layers.Node

namespace Consensus.Layers.NodeToday

open Chain Node

theorem rests_of {V B : Type} [PartialOrder B] {j k : Nat} {n n' : Past V B j} {X : B}
    (h : ∀ i, ∀ hi : i ≤ j, j < i + k → (∀ i', ∀ h' : i' ≤ j, i < i' → (n i' h').result ≠ none) → (n i hi).result = (n' i hi).result) :
    n.Rests k X ↔ n'.Rests k X := by
  -- down from `j`, no slot is a gap
  have key : (∀ i, ∀ hi : i ≤ j, j < i + k → ∃ R, (n i hi).result = some R ∧ X ≤ R) ↔ ∀ i, ∀ hi : i ≤ j, j < i + k → ∃ R, (n' i hi).result = some R ∧ X ≤ R := by
    constructor
    · intro hn i hi hk
      rw [← h i hi hk fun i' h' hlt e => by
        obtain ⟨R, hR, _⟩ := hn i' h' (by omega)
        exact Option.some_ne_none R (hR.symm.trans e)]
      exact hn i hi hk
    · intro hn
      have : ∀ d, ∀ i, ∀ hi : i ≤ j, j ≤ i + d → j < i + k → ∃ R, (n i hi).result = some R ∧ X ≤ R := by
        intro d
        induction d with
        | zero =>
          intro i hi hd hk
          rw [h i hi hk fun i' h' hlt => by omega]
          exact hn i hi hk
        | succ d ih =>
          intro i hi hd hk
          rw [h i hi hk fun i' h' hlt e => by
            obtain ⟨R, hR, _⟩ := ih i' h' (by omega) (by omega)
            exact Option.some_ne_none R (hR.symm.trans e)]
          exact hn i hi hk
      exact fun i hi hk => this j i hi (by omega) hk
  exact and_congr_right fun _ => key

theorem todayRecent : TodayRecent := by
  intro V B _ _ size committee k c j n n' H h0 h
  refine congrArg₂ (· ∪ ·) (Set.ext fun L => ?_) ?_
  · exact and_congr_right fun _ => and_congr_left fun _ => rests_of h
  · unfold fastLocks
    rw [h0]

theorem givingUpMovable : GivingUpMovable := by
  intro V B _ _ size committee
  refine ⟨fun _ _ _ => rfl, fun s votes L => ?_⟩
  · refine congrArg (fun b => (⟨L.kind, b, L.last⟩ : Lock B)) ?_
    exact highestUpTo_twice _ _

end Consensus.Layers.NodeToday
end

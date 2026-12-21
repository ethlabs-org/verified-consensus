/-!
# Prototype 3: the run-level argument over a data-only available-chain run

`Run` records what honest nodes did: votes, confirmations ("origins"), updates, and the few node
values the argument reads. It has no block, status, pool, store or message in it. `Step` lists the
facts a protocol proves about one event. Everything after `Step` is proved once.

Appended to `Kernel.lean` by the check script.
-/
namespace Proto.Kernel
open Relation

/-- What honest nodes did, over any candidate tree. Events are numbered in run order. -/
structure Run (V α : Type) [DecidableEq V] where
  T : Tree α
  genesis : α
  /-- `Cast v s x j`: at event `j` the then-honest `v` cast its slot-`s` vote for `x` -/
  Cast : V → Nat → α → Nat → Prop
  /-- `Origin i s x`: at event `i` a then-honest node confirmed `x` from the votes of slot `s` -/
  Origin : Nat → Nat → α → Prop
  /-- `Update y k m`: at event `k` the then-honest, joined `y` ran the update of slot `m` -/
  Update : V → Nat → Nat → Prop
  final : V → Nat → α
  record : V → Nat → α
  locks : V → Nat → Locks α
  /-- the votes that the update reads -/
  tally : V → Nat → Nat → Tally V T
  /-- the candidates that the votes of a slot may confirm -/
  elig : V → Nat → Nat → α → Prop

namespace Run
variable {V α : Type} [DecidableEq V] (R : Run V α)

/-- Below genesis or below an origin before event `i`. -/
def Anchored (i : Nat) (x : α) : Prop :=
  R.T.le x R.genesis ∨ ∃ j < i, ∃ s c, R.Origin j s c ∧ R.T.le x c

/-- S1: honest confirmations agree. -/
def Agree : Prop := ∀ i s x j t y, R.Origin i s x → R.Origin j t y → R.T.Compat x y
/-- S2: an honest vote extends every confirmation of an earlier slot. -/
def VoteLine : Prop := ∀ i s x v t y j, R.Origin i s x → R.Cast v t y j → s < t → R.T.le x y

/-! ### The slot induction -/

def AgreeUpTo (s : Nat) : Prop := ∀ i k x j l y, k ≤ s → l ≤ s → R.Origin i k x → R.Origin j l y →
  R.T.Compat x y
def VoteLineUpTo (s : Nat) : Prop := ∀ i k x v t y j, R.Origin i k x → R.Cast v t y j → k < t →
  t ≤ s → R.T.le x y

/-- What a protocol supplies for the induction: agreement inside one slot, an honest supporter of
each confirmation, and one step of vote transfer. -/
structure SlotStep : Prop where
  same : ∀ i s x j y, R.Origin i s x → R.Origin j s y → R.T.Compat x y
  supporter : ∀ i s x, R.Origin i s x → ∃ v y j, R.Cast v s y j ∧ R.T.le x y
  carry : ∀ s, R.AgreeUpTo s → R.VoteLineUpTo s → R.VoteLineUpTo (s + 1)

variable {R}

theorem SlotStep.compare (h : R.SlotStep) {s : Nat} (hv : R.VoteLineUpTo s) {i k j l : Nat} {x y : α}
    (hl : l ≤ s) (hkl : k < l) (hx : R.Origin i k x) (hy : R.Origin j l y) : R.T.Compat x y := by
  obtain ⟨v, z, q, hc, hz⟩ := h.supporter j l y hy
  exact Tree.line (hv i k x v l z q hx hc hkl hl) hz

theorem SlotStep.upTo (h : R.SlotStep) (s : Nat) : R.AgreeUpTo s ∧ R.VoteLineUpTo s := by
  have agree : ∀ {s}, R.VoteLineUpTo s → R.AgreeUpTo s := by
    intro s hv i k x j l y hk hl hx hy
    rcases lt_trichotomy k l with h' | rfl | h'
    · exact h.compare hv hl h' hx hy
    · exact h.same i k x j y hx hy
    · exact (h.compare hv hk h' hy hx).symm
  induction s with
  | zero =>
      have hv : R.VoteLineUpTo 0 := fun _ _ _ _ _ _ _ _ _ h1 h2 => by omega
      exact ⟨agree hv, hv⟩
  | succ s ih => have hv := h.carry s ih.1 ih.2; exact ⟨agree hv, hv⟩

/-- **S1 and S2 for the whole run.** -/
theorem SlotStep.agree (h : R.SlotStep) : R.Agree := fun i s x j t y hx hy =>
  (h.upTo (max s t)).1 i s x j t y (le_max_left _ _) (le_max_right _ _) hx hy
theorem SlotStep.voteLine (h : R.SlotStep) : R.VoteLine := fun i s x v t y j hx hc hst =>
  (h.upTo t).2 i s x v t y j hx hc hst le_rfl

/-- **The safety row**, before ledgers: reads below genesis or an origin are compatible. -/
theorem anchored_compat (hA : R.Agree) (hg : ∀ i s x, R.Origin i s x → R.T.le R.genesis x)
    {i j : Nat} {x y : α} (hx : R.Anchored i x) (hy : R.Anchored j y) : R.T.Compat x y := by
  rcases hx with hx | ⟨_, _, s, c, hc, hx⟩ <;> rcases hy with hy | ⟨_, _, t, d, hd, hy⟩
  · exact Tree.line hx hy
  · exact Tree.line (hx.trans (hg _ _ _ hd)) hy
  · exact Tree.line hx (hy.trans (hg _ _ _ hc))
  · exact (hA _ _ _ _ _ _ hc hd).back hx hy

/-! ### Adoption by a later update -/

/-- What a protocol supplies about one update event. `batch` is the delivery and counting fact:
the honest voters still honest outnumber the other participants, and the reader counts each of
their votes for every candidate between its finalized tip and the vote. -/
structure UpdateStep (R : Run V α) : Prop where
  batch : ∀ y k m, R.Update y k m → ∃ H : Finset V,
    ((R.tally y k m).voters \ H).card < H.card ∧
    ∀ v ∈ H, ∃ x j, R.Cast v m x j ∧
      ∀ b, R.T.le (R.final y k) b → R.T.le b x → v ∈ (R.tally y k m).supp b ∧ R.elig y k m b
  /-- the update finds a result when some candidate qualifies -/
  finds : ∀ y k m b, R.Update y k m → R.elig y k m b → R.T.le (R.final y k) b →
    (R.tally y k m).Majority b → ∃ c, IsResult (R.tally y k m) (R.elig y k m) (R.final y k) c
  /-- the result is an origin, and the record takes the kernel's step -/
  writes : ∀ y k m c, R.Update y k m → IsResult (R.tally y k m) (R.elig y k m) (R.final y k) c →
    R.Origin k m c ∧ RecordStep R.T (R.locks y k) c (R.record y k) (R.record y (k + 1))
  locks : ∀ y k m, R.Update y k m → ∀ a ∈ R.locks y k, R.Anchored k a.node
  final : ∀ y k m, R.Update y k m → R.Anchored k (R.final y k)
  genesis : ∀ i s x, R.Origin i s x → R.T.le R.genesis x

/-- An honest confirmation is never vetoed. -/
theorem UpdateStep.not_vetoed (h : R.UpdateStep) (hA : R.Agree) {y : V} {k m : Nat} {c : α}
    (hu : R.Update y k m) (hc : R.Origin k m c) : ¬ Vetoed R.T (R.locks y k) c := by
  rintro ⟨H, ⟨⟨a, ha, rfl⟩, _⟩, hcf⟩
  exact hcf (anchored_compat hA h.genesis (i := k + 1) (Or.inr ⟨k, by omega, m, c, hc, .refl⟩)
    (h.locks y k m hu a ha))

/-- **An update adopts what its slot's honest votes extend.** -/
theorem UpdateStep.adopts_of_casts (h : R.UpdateStep) (hA : R.Agree) {y : V} {k m : Nat} {b : α}
    (hu : R.Update y k m) (hF : R.T.le (R.final y k) b)
    (hb : ∀ v x j, R.Cast v m x j → R.T.le b x) :
    (∃ c, R.Origin k m c ∧ R.T.le b c) ∧ R.T.le b (R.record y (k + 1)) := by
  obtain ⟨H, hcard, hH⟩ := h.batch y k m hu
  have hsupp : H ⊆ (R.tally y k m).supp b := fun v hv => by
    obtain ⟨x, j, hc, hs⟩ := hH v hv; exact (hs b hF (hb v x j hc)).1
  obtain ⟨v, hv⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt hcard)
  obtain ⟨x, j, hc, hs⟩ := hH v hv
  have hel := (hs b hF (hb v x j hc)).2
  have hmaj := Tally.majority_of_honest H hsupp hcard
  obtain ⟨c, hres⟩ := h.finds y k m b hu hel hF hmaj
  have hbc := hres.extends hmaj hel (Or.inl hF)
  obtain ⟨ho, hr⟩ := h.writes y k m c hu hres
  refine ⟨⟨c, ho, hbc⟩, ?_⟩
  have hnv := h.not_vetoed hA hu ho
  generalize R.record y (k + 1) = E' at hr
  cases hr with
  | vetoed hv => exact absurd hv hnv
  | behind _ hE => exact hbc.trans hE
  | moves _ _ => exact hbc

/-- A candidate `P` that the honest votes of its slot `s` and of the next slot extend: an honest
proposal. `first` is an honest update of slot `s`, before every update of a later slot. -/
structure Pivot (R : Run V α) (P : α) (s : Nat) : Prop where
  casts : ∀ v x j, R.Cast v s x j → R.T.le P x
  next : ∀ v x j, R.Cast v (s + 1) x j → R.T.le P x
  genesis : R.T.le R.genesis P
  first : ∃ y k, R.Update y k s ∧ (∀ y' k' m', R.Update y' k' m' → s < m' → k < k') ∧
    ∀ j t c, j < k → R.Origin j t c → t ≤ s + 1
  /-- origins of slot `s` and `s + 1` have an honest supporter; earlier ones are below `P` -/
  before : ∀ i t c, R.Origin i t c → t ≤ s + 1 → R.T.Compat c P

/-- **Every update from the proposal's slot on adopts it**: afterwards the record, or the finalized
tip that the update read, extends the proposal. -/
theorem UpdateStep.adopts (h : R.UpdateStep) (hA : R.Agree) (hV : R.VoteLine) {P : α} {s : Nat}
    (hP : R.Pivot P s) {y : V} {k m : Nat} (hu : R.Update y k m) (hsm : s ≤ m)
    (hearly : m = s → ∀ j t c, j < k → R.Origin j t c → t ≤ s + 1) :
    R.T.le P (R.record y (k + 1)) ∨ R.T.le P (R.final y k) := by
  -- a finalized tip whose earlier origins are compatible with `P` is itself compatible
  have tip : ∀ {y k m}, R.Update y k m → (∀ j t c, j < k → R.Origin j t c → R.T.Compat c P) →
      R.T.Compat (R.final y k) P := by
    intro y k m hu hc
    rcases h.final y k m hu with hg | ⟨j, hj, t, c, ho, hFc⟩
    · exact Or.inl (hg.trans hP.genesis)
    · exact (hc j t c hj ho).back hFc .refl
  -- the update, given votes above `P` and compatible earlier origins
  have go : ∀ {y k m}, R.Update y k m → (∀ v x j, R.Cast v m x j → R.T.le P x) →
      (∀ j t c, j < k → R.Origin j t c → R.T.Compat c P) →
      ((∃ c, R.Origin k m c ∧ R.T.le P c) ∧ R.T.le P (R.record y (k + 1))) ∨
        R.T.le P (R.final y k) := by
    intro y k m hu hb hc
    rcases tip hu hc with hF | hF
    · exact Or.inl (h.adopts_of_casts hA hu hF hb)
    · exact Or.inr hF
  rcases hsm.eq_or_lt with rfl | hlt
  · rcases go hu hP.casts (fun j t c hj ho => hP.before j t c ho (hearly rfl j t c hj ho)) with
      ⟨_, h'⟩ | h'
    · exact Or.inl h'
    · exact Or.inr h'
  -- an origin above `P` of label at most `s + 1`, before `k`
  obtain ⟨w, k₀, hw, hbefore, hlab⟩ := hP.first
  have hk := hbefore y k m hu hlt
  have hz : ∃ i t z, i < k ∧ R.Origin i t z ∧ t ≤ s + 1 ∧ R.T.le P z := by
    rcases go hw hP.casts (fun j t c hj ho => hP.before j t c ho (hlab j t c hj ho)) with
      ⟨⟨c, ho, hc⟩, _⟩ | hF
    · exact ⟨k₀, s, c, hk, ho, by omega, hc⟩
    · rcases h.final w k₀ s hw with hg | ⟨j, hj, t, c, ho, hFc⟩
      · -- the finalized tip is genesis, so `P` is genesis and any origin will do
        obtain ⟨⟨c, ho, hc⟩, _⟩ := h.adopts_of_casts hA hw (hg.trans hP.genesis) hP.casts
        exact ⟨k₀, s, c, hk, ho, by omega, hc⟩
      · exact ⟨j, t, c, hj.trans hk, ho, hlab j t c hj ho, hF.trans hFc⟩
  obtain ⟨i, t, z, hi, ho, ht, hPz⟩ := hz
  have hb : ∀ v x j, R.Cast v m x j → R.T.le P x := by
    intro v x j hc
    rcases Nat.lt_or_ge t m with htm | htm
    · exact hPz.trans (hV i t z v m x j ho hc htm)
    · have : m = s + 1 := by omega
      subst this; exact hP.next v x j hc
  rcases go hu hb (fun j t' c _ ho' => (hA j t' c i t z ho' ho).back .refl hPz) with ⟨_, h'⟩ | h'
  · exact Or.inl h'
  · exact Or.inr h'

end Run

variable {α : Type}
/-! ### The form used for the two real instances

Here a protocol gives the whole update as one fact (`confirms`), because delivery and counting are
proved from its own message log. -/

/-- One honest update, as both trees already prove it. -/
structure AdoptStep (T : Tree α) (U : Type) (genesis : α) (Cast : Nat → α → Prop)
    (Origin : Nat → α → Prop) (Update : U → Nat → Nat → Prop) (final : U → Nat → α)
    (locks : U → Nat → Set α) (RecAbove : U → Nat → α → Prop) (ok : α → Prop) : Prop where
  confirms : ∀ y k m b, Update y k m → ok b → T.le (final y k) b → (∀ x, Cast m x → T.le b x) →
    ∃ c, Origin m c ∧ T.le b c ∧ ((∀ a ∈ locks y k, T.Compat a c) → RecAbove y k b)
  final : ∀ y k m, Update y k m → T.le (final y k) genesis ∨ ∃ s c, Origin s c ∧ T.le (final y k) c
  locks : ∀ y k m, Update y k m → ∀ a ∈ locks y k, T.le a genesis ∨ ∃ s c, Origin s c ∧ T.le a c
  genesis : ∀ s c, Origin s c → T.le genesis c
  agree : ∀ s c t d, Origin s c → Origin t d → T.Compat c d
  voteLine : ∀ s c m x, Origin s c → Cast m x → s < m → T.le c x

/-- **A later update adopts what an earlier confirmation extends**: `z` is an origin above `P`, and
the update's slot is later, or its votes are known to extend `P`. -/
theorem AdoptStep.adopts {T : Tree α} {U : Type} {g : α} {Cast Origin Update final locks RecAbove ok}
    (h : AdoptStep T U g Cast Origin Update final locks RecAbove ok) {P z : α} {t : Nat}
    (hP : ok P) (hz : Origin t z) (hPz : T.le P z) {y : U} {k m : Nat} (hu : Update y k m)
    (hm : t < m ∨ ∀ x, Cast m x → T.le P x) : T.le P (final y k) ∨ RecAbove y k P := by
  have comp : ∀ a, (T.le a g ∨ ∃ s c, Origin s c ∧ T.le a c) → ∀ s c, Origin s c → T.Compat a c := by
    rintro a (ha | ⟨s, d, hd, ha⟩) t c hc
    · exact Or.inl (ha.trans (h.genesis t c hc))
    · exact (h.agree _ _ _ _ hd hc).back ha .refl
  rcases (comp _ (h.final y k m hu) t z hz).back .refl hPz with hF | hF
  · obtain ⟨c, hc, _, hr⟩ := h.confirms y k m P hu hP hF (hm.elim
      (fun hlt x hx => hPz.trans (h.voteLine t z m x hz hx hlt)) id)
    exact Or.inr (hr fun a ha => comp a (h.locks y k m hu a ha) m c hc)
  · exact Or.inl hF

end Proto.Kernel
#print axioms Proto.Kernel.Run.UpdateStep.adopts
#print axioms Proto.Kernel.Run.SlotStep.voteLine

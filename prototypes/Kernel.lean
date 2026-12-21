import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Relation
/-!
# Prototype 2: the available-chain argument over an abstract candidate tree

A tree is a set of candidates with an edge relation in which each candidate has at most one parent.
Plain Goldilocks: blocks and parent edges in the frame. ePBS: `(root, status)` nodes and the edges
"beacon to its status" and "status to the child that binds it".

Everything the safety argument needs about locks, unlocking, the veto, the record, confirmation and
the walk is proved here from that fact and a rank that grows along
edges. A protocol supplies policies, never proofs about trees.
-/
namespace Proto.Kernel
open Relation

structure Tree (α : Type) where
  edge : α → α → Prop
  uniq : ∀ {a b c}, edge a c → edge b c → a = b
  rank : α → Nat
  rank_lt : ∀ {a b}, edge a b → rank a < rank b

namespace Tree
variable {α : Type} (T : Tree α)

abbrev le (a b : α) : Prop := ReflTransGen T.edge a b
def Compat (a b : α) : Prop := T.le a b ∨ T.le b a
def Conflict (a b : α) : Prop := ¬ T.Compat a b

variable {T}
/-- Two ancestors of one candidate lie on one chain. -/
theorem line {a b c : α} (h1 : T.le a c) (h2 : T.le b c) : T.Compat a b := by
  have := ReflTransGen.total_of_right_unique (r := Function.swap T.edge)
    (fun _ _ _ h h' => T.uniq h h') (reflTransGen_swap.2 h1) (reflTransGen_swap.2 h2)
  rcases this with h | h
  · exact Or.inr (reflTransGen_swap.1 h)
  · exact Or.inl (reflTransGen_swap.1 h)

theorem rank_le {a b : α} (h : T.le a b) : T.rank a ≤ T.rank b := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact ih.trans (T.rank_lt h).le

theorem le_antisymm {a b : α} (h : T.le a b) (h' : T.le b a) : a = b := by
  rcases ReflTransGen.cases_head h with h | ⟨x, h1, h2⟩
  · exact h
  · have := T.rank_lt h1; have := rank_le h2; have := rank_le h'; omega

theorem Compat.symm {a b : α} (h : T.Compat a b) : T.Compat b a := Or.symm h

/-- Siblings conflict. -/
theorem siblings {p x y : α} (hx : T.edge p x) (hy : T.edge p y) (hne : x ≠ y) :
    T.Conflict x y := by
  have aux : ∀ {x y}, T.edge p x → T.edge p y → x ≠ y → ¬ T.le x y := by
    intro x y hx hy hne h
    rcases ReflTransGen.cases_tail h with h | ⟨q, h1, h2⟩
    · exact hne h.symm
    · rw [T.uniq h2 hy] at h1; have := rank_le h1; have := T.rank_lt hx; omega
  rintro (h | h)
  · exact aux hx hy hne h
  · exact aux hy hx (Ne.symm hne) h

theorem Compat.back {a b a' b' : α} (h : T.Compat a b) (ha : T.le a' a) (hb : T.le b' b) :
    T.Compat a' b' := by
  rcases h with h | h
  · exact line (ha.trans h) hb
  · exact line ha (hb.trans h)

theorem step_toward {a b : α} (h : T.le a b) (hne : a ≠ b) : ∃ x, T.edge a x ∧ T.le x b := by
  rcases ReflTransGen.cases_head h with h | ⟨x, h1, h2⟩
  · exact absurd h hne
  · exact ⟨x, h1, h2⟩

/-- Two conflicting candidates above a common one leave each other at a fork. -/
theorem fork {r a b : α} (ha : T.le r a) (hb : T.le r b) (hc : T.Conflict a b) :
    ∃ p x y, x ≠ y ∧ T.edge p x ∧ T.edge p y ∧ T.le x a ∧ T.le y b := by
  induction ha using ReflTransGen.head_induction_on with
  | refl => exact absurd (Or.inl hb) hc
  | @head p x hpx hxa ih =>
      by_cases hxb : T.le x b
      · exact ih hxb
      · have hne : p ≠ b := by rintro rfl; exact hc (Or.inr (.head hpx hxa))
        obtain ⟨y, hpy, hyb⟩ := step_toward hb hne
        exact ⟨p, x, y, by rintro rfl; exact hxb hyb, hpx, hpy, hxa, hyb⟩
end Tree

variable {V α : Type} [DecidableEq V] {T : Tree α}

/-! ### Counting -/

/-- What a reader counts. The three laws hold for any count of "non-equivocators whose vote names a
descendant"; see `Tally.ofVotes`. -/
structure Tally (V : Type) [DecidableEq V] (T : Tree α) where
  voters : Finset V
  equiv : Finset V
  supp : α → Finset V
  supp_voters : ∀ c, supp c ⊆ voters \ equiv
  equiv_voters : equiv ⊆ voters
  mono : ∀ {a b}, T.le a b → supp b ⊆ supp a
  disj : ∀ {p x y}, T.edge p x → T.edge p y → x ≠ y → Disjoint (supp x) (supp y)

/-- Both protocols' counts are this one: each non-equivocator has one supported name. -/
def Tally.ofVotes (T : Tree α) [DecidableRel T.le] (voters equiv : Finset V)
    (h : equiv ⊆ voters) (vote : V → Option α) : Tally V T where
  voters := voters
  equiv := equiv
  supp c := (voters \ equiv).filter fun v => ∃ x ∈ vote v, T.le c x
  supp_voters c := Finset.filter_subset _ _
  equiv_voters := h
  mono hab := by
    intro v hv
    simp only [Finset.mem_filter] at hv ⊢
    obtain ⟨h1, x, h2, h3⟩ := hv
    exact ⟨h1, x, h2, hab.trans h3⟩
  disj {p x y} hx hy hne := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [Finset.mem_filter] at h1 h2
    obtain ⟨_, a, ha, hxa⟩ := h1
    obtain ⟨_, b, hb, hyb⟩ := h2
    obtain rfl : a = b := Option.some.inj (ha.symm.trans hb)
    exact Tree.siblings hx hy hne (Tree.line hxa hyb)

namespace Tally
variable (Y : Tally V T)
def score (c : α) : Nat := Y.equiv.card + (Y.supp c).card
/-- The confirmation test: a strict majority of the participants, equivocators not counted. -/
def Majority (c : α) : Prop := Y.voters.card < 2 * (Y.supp c).card
/-- The candidate beats every sibling whichever way the equivocators go. -/
def Strong (c : α) : Prop := Y.voters.card < 2 * (Y.supp c).card + Y.equiv.card
variable {Y}

theorem Majority.strong {c : α} (h : Y.Majority c) : Y.Strong c := by
  unfold Majority at h; unfold Strong; omega
theorem Strong.mono {a b : α} (h : T.le a b) (hb : Y.Strong b) : Y.Strong a := by
  have := Finset.card_le_card (Y.mono h); unfold Strong at *; omega
theorem Majority.mono {a b : α} (h : T.le a b) (hb : Y.Majority b) : Y.Majority a := by
  have := Finset.card_le_card (Y.mono h); unfold Majority at *; omega

theorem Strong.beats {p x y : α} (hx : T.edge p x) (hy : T.edge p y) (hxy : x ≠ y)
    (h : Y.Strong x) : Y.voters.card < 2 * Y.score x ∧ Y.score y < Y.score x := by
  have h1 : (Y.supp x ∪ Y.supp y) ⊆ Y.voters \ Y.equiv :=
    Finset.union_subset (Y.supp_voters _) (Y.supp_voters _)
  have h2 := Finset.card_le_card h1
  rw [Finset.card_union_of_disjoint (Y.disj hx hy hxy),
    Finset.card_sdiff_of_subset Y.equiv_voters] at h2
  have h3 := Finset.card_le_card Y.equiv_voters
  unfold Strong at h; unfold score; omega

/-- Majority candidates above a common one lie on one chain. -/
theorem Majority.compat {r a b : α} (ra : T.le r a) (rb : T.le r b) (ha : Y.Majority a)
    (hb : Y.Majority b) : T.Compat a b := by
  by_contra hc
  obtain ⟨p, x, y, hxy, hx, hy, h1, h2⟩ := Tree.fork ra rb hc
  have h3 := ((ha.mono h1).strong.beats hx hy hxy).2
  have h4 := ((hb.mono h2).strong.beats hy hx (Ne.symm hxy)).2
  omega

/-- The optimistic test: three quarters of the committee cast for `c`, equivocators included, and
fewer than half equivocate. -/
theorem strong_of_optimistic {c : α} {n : Nat} (cast : Finset V) (h34 : 3 * n ≤ 4 * cast.card)
    (hcast : cast \ Y.equiv ⊆ Y.supp c) (hn : Y.voters.card ≤ n) (he : 2 * Y.equiv.card < n) :
    Y.Strong c := by
  have h1 := Finset.card_le_card hcast
  have h2 := Finset.le_card_sdiff Y.equiv cast
  unfold Strong; omega

/-- **Result transfer** between two readers. No participation bound and no tree. -/
theorem Majority.transfer {T' : Tree α} {Z : Tally V T'} {c : α} (h : Y.Majority c)
    (hs : Y.supp c ⊆ Z.supp c) (hv : Z.voters ⊆ Y.voters) : Z.Majority c := by
  have h1 := Finset.card_le_card hs
  have h2 := Finset.card_le_card hv
  unfold Majority at *; omega

theorem majority_of_honest {b : α} (H : Finset V) (hH : H ⊆ Y.supp b)
    (hf : (Y.voters \ H).card < H.card) : Y.Majority b := by
  have h1 := Finset.card_le_card hH
  have h3 := Finset.card_sdiff_add_card Y.voters H
  have h2 := Finset.card_le_card (Finset.subset_union_left (s₁ := Y.voters) (s₂ := H))
  unfold Majority; omega
end Tally

/-! ### The walk -/

/-- **The fork-choice policy.** `sound` is all that safety reads: a walk standing at `p` goes to a
strong child that is in the domain, and does not stop there. -/
structure Policy (V : Type) [DecidableEq V] (T : Tree α) where
  dom : α → Prop
  tally : Tally V T
  Picks : α → α → Prop
  Stops : α → Prop
  sound : ∀ {p x}, T.edge p x → dom x → tally.Strong x → (∀ y, Picks p y → y = x) ∧ ¬ Stops p
  picks_edge : ∀ {p x}, Picks p x → T.edge p x

inductive Policy.Head (P : Policy V T) : α → α → Prop
  | stop {a} : P.Stops a → P.Head a a
  | step {a x h} : P.Picks a x → P.Head x h → P.Head a h

theorem Policy.Head.start_le {P : Policy V T} {a h : α} (w : P.Head a h) : T.le a h := by
  induction w with
  | stop _ => exact .refl
  | step hp _ ih => exact .head (P.picks_edge hp) ih

/-- **Vote transfer.** The domain holds the path to `B`, `B` is strong in the reader's tally, and
the walk starts on `B`'s chain. Then the head extends `B`. -/
theorem Policy.transfer (P : Policy V T) {a h B : α} (w : P.Head a h)
    (hdom : ∀ c, T.le a c → T.le c B → c ≠ a → P.dom c) (hB : P.tally.Strong B)
    (hc : T.Compat a B) : T.le B h := by
  induction w with
  | @stop a hs =>
      rcases hc with hc | hc
      · by_cases he : a = B
        · exact he ▸ .refl
        · obtain ⟨x, hx, hxB⟩ := Tree.step_toward hc he
          have hne : x ≠ a := by rintro rfl; exact (T.rank_lt hx).ne rfl
          exact absurd hs (P.sound hx (hdom x (.single hx) hxB hne) (hB.mono hxB)).2
      · exact hc
  | @step a x h hp w ih =>
      have hax := P.picks_edge hp
      rcases hc with hc | hc
      · by_cases he : a = B
        · subst he; exact .head hax w.start_le
        · obtain ⟨y, hy, hyB⟩ := Tree.step_toward hc he
          have hne : y ≠ a := by rintro rfl; exact (T.rank_lt hy).ne rfl
          have := (P.sound hy (hdom y (.single hy) hyB hne) (hB.mono hyB)).1 x hp
          subst this
          refine ih (fun c h1 h2 _ => hdom c (.head hax h1) h2 ?_) (Or.inl hyB)
          rintro rfl; have := Tree.rank_le h1; have := T.rank_lt hax; omega
      · refine ih (fun c h1 h2 hne => ?_) (Or.inr (hc.tail hax))
        have hBx : T.le B x := hc.tail hax
        exact absurd (Tree.le_antisymm h1 (h2.trans hBx)).symm hne

/-! ### Locks -/

structure Lock (α : Type) where
  node : α
  slot : Nat
  fast : Bool
  exp : Nat

abbrev Locks (α : Type) := Set (Lock α)

def OneChain (T : Tree α) (K : Locks α) : Prop := ∀ a ∈ K, ∀ b ∈ K, T.Compat a.node b.node
def Highest (T : Tree α) (K : Locks α) (H : α) : Prop :=
  (∃ a ∈ K, a.node = H) ∧ ∀ a ∈ K, T.le a.node H

/-- **The one shape of every rule that changes stored locks**: some locks are dropped, the others
move to an ancestor and keep slot, bit and expiry. Expiry, the frame projection and unlocking are
of this shape, whatever they retreat to. -/
def Retreats (T : Tree α) (K K' : Locks α) : Prop :=
  ∀ b ∈ K', ∃ a ∈ K, T.le b.node a.node ∧ b.slot = a.slot ∧ b.fast = a.fast ∧ b.exp = a.exp

theorem Retreats.trans {K₁ K₂ K₃ : Locks α} (h : Retreats T K₁ K₂) (h' : Retreats T K₂ K₃) :
    Retreats T K₁ K₃ := by
  intro c hc
  obtain ⟨b, hb, h1, h2, h3, h4⟩ := h' c hc
  obtain ⟨a, ha, g1, g2, g3, g4⟩ := h b hb
  exact ⟨a, ha, h1.trans g1, h2.trans g2, h3.trans g3, h4.trans g4⟩

theorem OneChain.retreats {K K' : Locks α} (h : OneChain T K) (hr : Retreats T K K') :
    OneChain T K' := by
  intro a ha b hb
  obtain ⟨a₀, h1, h2, _⟩ := hr a ha
  obtain ⟨b₀, h3, h4, _⟩ := hr b hb
  exact (h a₀ h1 b₀ h3).back h2 h4

/-- The veto of a rule that knows its highest lock, if there is one. -/
def Vetoed (T : Tree α) (K : Locks α) (c : α) : Prop := ∃ H, Highest T K H ∧ T.Conflict c H

theorem compat_of_not_vetoed {K : Locks α} (hH : K.Nonempty → ∃ H, Highest T K H) {x : α}
    (hx : ¬ Vetoed T K x) {a : Lock α} (ha : a ∈ K) : T.Compat x a.node := by
  obtain ⟨H, hH⟩ := hH ⟨a, ha⟩
  have : T.Compat x H := by by_contra hc; exact hx ⟨H, hH, hc⟩
  exact this.back .refl (hH.2 a ha)

/-- What a confirmation of `C` adds: locks below `C` that the locks held before do not veto. The
locks may be stored where they are (ePBS) or moved back at once (stock). -/
def Writes (T : Tree α) (K : Locks α) (C : α) (N : Locks α) : Prop :=
  ∀ a ∈ N, ∃ y, T.le a.node y ∧ T.le y C ∧ ¬ Vetoed T K y

theorem OneChain.write {K N : Locks α} (h : OneChain T K)
    (hH : K.Nonempty → ∃ H, Highest T K H) {C : α} (hN : Writes T K C N) :
    OneChain T (K ∪ N) := by
  have cross : ∀ a ∈ K, ∀ b ∈ N, T.Compat a.node b.node := by
    intro a ha b hb
    obtain ⟨y, h1, _, h3⟩ := hN b hb
    exact (compat_of_not_vetoed hH h3 ha).symm.back .refl h1
  rintro a (ha | ha) b (hb | hb)
  · exact h a ha b hb
  · exact cross a ha b hb
  · exact (cross b hb a ha).symm
  · obtain ⟨y, h1, h2, _⟩ := hN a ha
    obtain ⟨z, h3, h4, _⟩ := hN b hb
    exact Tree.line (h1.trans h2) (h3.trans h4)

/-- The record after a confirmation of `C`. -/
inductive RecordStep (T : Tree α) (K : Locks α) (C E : α) : α → Prop
  | vetoed : Vetoed T K C → RecordStep T K C E E
  | behind : ¬ Vetoed T K C → T.le C E → RecordStep T K C E E
  | moves : ¬ Vetoed T K C → ¬ T.le C E → RecordStep T K C E C

/-- **Lock to tip.** The record extends every lock, and a confirmation keeps it so. -/
theorem lock_to_tip {K N : Locks α} (hH : K.Nonempty → ∃ H, Highest T K H) {C E E' : α}
    (hE : ∀ a ∈ K, T.le a.node E) (hN : Writes T K C N) (hr : RecordStep T K C E E') :
    ∀ a ∈ K ∪ N, T.le a.node E' := by
  rintro a (ha | ha)
  · cases hr with
    | vetoed _ => exact hE a ha
    | behind _ _ => exact hE a ha
    | moves hv hb =>
        rcases compat_of_not_vetoed hH hv ha with h1 | h1
        · exact absurd (h1.trans (hE a ha)) hb
        · exact h1
  · obtain ⟨y, h1, h2, h3⟩ := hN a ha
    cases hr with
    | behind _ hb => exact (h1.trans h2).trans hb
    | moves _ _ => exact h1.trans h2
    | vetoed hv =>
        obtain ⟨H, hH', hc⟩ := hv
        obtain ⟨b, hb, rfl⟩ := hH'.1
        rcases compat_of_not_vetoed hH h3 hb with h4 | h4
        · exact h1.trans (h4.trans (hE b hb))
        · exact absurd (Or.inr (h4.trans h2)) hc

/-! ### Unlocking -/

/-- Where unlocking may leave a lock of an earlier slot: with fewer than half of the committee as
opponents, or at the finalized tip. Every other lock may only retreat. -/
def Unlocked (opp : α → Finset V) (n : Nat) (F : α) (s : Nat) (K' : Locks α) : Prop :=
  ∀ a ∈ K', a.slot < s → 2 * (opp a.node).card < n ∨ a.node = F

/-- **Unlocking clears the way**: half of the committee cast for descendants of `B`, and whoever
cast against a candidate is its opponent. Then every lock ends compatible with `B`. -/
theorem unlock_compat {K' : Locks α} {opp : α → Finset V} {n s : Nat} {F B : α}
    (hu : Unlocked opp n F s K') (S : Finset V)
    (hS : ∀ v ∈ S, ∀ x, T.Conflict B x → v ∈ opp x) (half : n ≤ 2 * S.card)
    (hF : T.Compat F B) (hnew : ∀ a ∈ K', s ≤ a.slot → T.Compat a.node B) :
    ∀ a ∈ K', T.Compat a.node B := by
  intro a ha
  rcases Nat.lt_or_ge a.slot s with h | h
  · rcases hu a ha h with h | h
    · by_contra hc
      have := Finset.card_le_card (fun v hv => hS v hv a.node fun h' => hc h'.symm : S ⊆ opp a.node)
      omega
    · rw [h]; exact hF
  · exact hnew a ha h

/-- A vote for a descendant of `B` conflicts with everything `B` conflicts with, so the opponents
of any count "the head conflicts with `x`" satisfy `unlock_compat`'s hypothesis. -/
theorem conflict_above {B h x : α} (hB : T.le B h) (hc : T.Conflict B x) : T.Conflict h x :=
  fun h' => hc (h'.back hB .refl)

/-- **The next vote.** One statement for the first transfer (a fast lock), the next transfer
(honest votes) and the optimistic confirmation, on any tree and under any policy. The walk starts at
a lock left by unlocking, possibly projected again, or at the finalized tip. -/
theorem next_vote_extends (P : Policy V T) {K' K'' : Locks α} {opp : α → Finset V} {n s : Nat}
    {F B A h : α} (hu : Unlocked opp n F s K') (S : Finset V)
    (hS : ∀ v ∈ S, ∀ x, T.Conflict B x → v ∈ opp x) (half : n ≤ 2 * S.card)
    (hF : T.Compat F B) (hnew : ∀ a ∈ K', s ≤ a.slot → T.Compat a.node B)
    (hr : Retreats T K' K'') (hA : (∃ a ∈ K'', a.node = A) ∨ A = F)
    (hdom : ∀ c, T.le A c → T.le c B → c ≠ A → P.dom c)
    (hB : P.tally.Strong B) (w : P.Head A h) : T.le B h := by
  refine P.transfer w hdom hB ?_
  rcases hA with ⟨b, hb, rfl⟩ | rfl
  · obtain ⟨a, ha, hba, _⟩ := hr b hb
    exact (unlock_compat hu S hS half hF hnew a ha).back hba .refl
  · exact hF

/-! ### Confirmation -/

/-- The result of a slot's update. `elig` is the tree's only say: ePBS refuses a status of the
slot itself; stock refuses nothing. -/
structure IsResult (Y : Tally V T) (elig : α → Prop) (F C : α) : Prop where
  mem : elig C
  above : T.le F C
  maj : Y.Majority C
  last : ∀ x, elig x → T.le F x → Y.Majority x → T.le C x → x = C

theorem IsResult.extends {Y : Tally V T} {elig : α → Prop} {F B C : α}
    (h : IsResult Y elig F C) (hB : Y.Majority B) (he : elig B) (hF : T.Compat F B) :
    T.le B C := by
  rcases hF with hF | hF
  · rcases h.maj.compat h.above hF hB with h1 | h1
    · rw [h.last B he hF hB h1]
    · exact h1
  · exact hF.trans h.above

end Proto.Kernel
#print axioms Proto.Kernel.next_vote_extends
#print axioms Proto.Kernel.lock_to_tip
#print axioms Proto.Kernel.IsResult.extends

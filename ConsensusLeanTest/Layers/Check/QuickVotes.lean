module
public import ConsensusLeanTest.Layers.Check.Framed
public import ConsensusLeanTest.Layers.Optimistic.Obligations
import Mathlib.Data.Fintype.Card

public section

/-! # Why three quarters are enough: a check of the obligations about counting

Not part of the design and not measured. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Optimistic

open Chain Framed Relation

section
variable {V B : Type} [PartialOrder B] [OrderBot B] {size : Nat → Set V → Nat} {committee : Nat → Set V} {s : Nat}

/-- Two sets of three quarters share half of the committee. -/
theorem quarters_share (hc : Counts size) {A A' : Set V} (h : 3 * size s (committee s) ≤ 4 * size s (A ∩ committee s)) (h' : 3 * size s (committee s) ≤ 4 * size s (A' ∩ committee s)) :
    size s (committee s) ≤ 2 * size s (A ∩ A' ∩ committee s) := by
  have h1 := hc.union s (A ∩ committee s) (A' ∩ committee s)
  have h2 := hc.mono s (A ∩ committee s ∪ A' ∩ committee s) (committee s) (Set.union_subset Set.inter_subset_right Set.inter_subset_right)
  rw [show A ∩ committee s ∩ (A' ∩ committee s) = A ∩ A' ∩ committee s by rw [← Set.inter_inter_distrib_right]] at h1
  omega

theorem threeQuartersMeet : ThreeQuartersMeet := by
  intro V B _ _ size committee s S S' C C' hc ht hf h h'
  have h1 := quarters_share hc h h'
  obtain ⟨x, ⟨⟨⟨X, hX, hCX⟩, ⟨Y, hY, hCY⟩⟩, hx⟩, hn⟩ : ∃ x ∈ backers S C ∩ backers S' C' ∩ committee s, x ∉ votedTwice (S.resolved ∪ S'.resolved) := by
    by_contra hn
    push Not at hn
    have := hc.mono s _ (votedTwice (S.resolved ∪ S'.resolved) ∩ committee s) fun x hx => ⟨hn x hx, hx.2⟩
    unfold FewTwice at hf
    omega
  obtain rfl := once_iff.1 hn X Y (Or.inl hX) (Or.inr hY)
  exact ht _ _ _ hCX hCY

/-- Three quarters of the committee back `C`, with those who voted twice. -/
@[expose] def Heavy (size : Nat → Set V → Nat) (committee : Nat → Set V) (s : Nat) (S : Look V B) (C : B) : Prop :=
  3 * size s (committee s) ≤ 4 * size s ((votedTwice S.all ∪ support S.resolved S.all C) ∩ committee s)

theorem Heavy.mono (hc : Counts size) {S : Look V B} {C D : B} (h : Heavy size committee s S D) (hCD : C ≤ D) : Heavy size committee s S C := by
  have := hc.mono s ((votedTwice S.all ∪ support S.resolved S.all D) ∩ committee s) ((votedTwice S.all ∪ support S.resolved S.all C) ∩ committee s)
    fun x ⟨h1, h2⟩ => ⟨h1.imp id fun ⟨⟨X, hX, h3⟩, h4⟩ => ⟨⟨X, hX, hCD.trans h3⟩, h4⟩, h2⟩
  unfold Heavy at *
  omega

/-- Somebody who voted once supports such a block. -/
theorem Heavy.supporter (hc : Counts size) {S : Look V B} {C : B} (h : Heavy size committee s S C) (hf : FewTwice size committee s S.all) :
    ∃ x X, (x, X) ∈ S.resolved ∧ C ≤ X ∧ x ∉ votedTwice S.all := by
  by_contra hn
  push Not at hn
  have := hc.mono s ((votedTwice S.all ∪ support S.resolved S.all C) ∩ committee s) (votedTwice S.all ∩ committee s)
    fun x ⟨h1, h2⟩ => ⟨h1.elim id fun ⟨⟨X, hX, h3⟩, h4⟩ => by_contra fun h5 => h5 (hn x X hX h3), h2⟩
  unfold Heavy at h
  unfold FewTwice at hf
  omega

theorem Heavy.one (hc : Counts size) (ht : Tree B) {S : Look V B} (hsub : S.resolved ⊆ S.all) (hf : FewTwice size committee s S.all) {C D : B} (hC : Heavy size committee s S C)
    (hD : Heavy size committee s S D) : OneChain C D := by
  have h1 := quarters_share hc hC hD
  obtain ⟨x, ⟨⟨h2, h3⟩, hx⟩, hn⟩ : ∃ x ∈ (votedTwice S.all ∪ support S.resolved S.all C) ∩ (votedTwice S.all ∪ support S.resolved S.all D) ∩ committee s, x ∉ votedTwice S.all := by
    by_contra hn
    push Not at hn
    have := hc.mono s _ (votedTwice S.all ∩ committee s) fun x hx => ⟨hn x hx, hx.2⟩
    unfold FewTwice at hf
    omega
  obtain ⟨⟨X, hX, hCX⟩, h4⟩ := h2.resolve_left hn
  obtain ⟨⟨Y, hY, hDY⟩, -⟩ := h3.resolve_left hn
  obtain rfl := h4 X Y (hsub hX) (hsub hY)
  exact ht _ _ _ hCX hDY

/-- Also with a block that a majority of single votes supports. -/
theorem Heavy.majority (hc : Counts size) (ht : Tree B) {S : Look V B} (hsub : S.resolved ⊆ S.all) (hh : heard S.all ⊆ committee s) {C D : B} (hC : Heavy size committee s S C)
    (hD : Majority size s S.resolved S.all D) : OneChain C D := by
  have sub : support S.resolved S.all D ⊆ heard S.all := fun x ⟨⟨X, hX, _⟩, _⟩ => ⟨X, hsub hX⟩
  have sub' : votedTwice S.all ∪ support S.resolved S.all C ⊆ heard S.all := by
    rintro x (⟨X, _, hX, _⟩ | ⟨⟨X, hX, _⟩, _⟩)
    exacts [⟨X, hX⟩, ⟨X, hsub hX⟩]
  obtain ⟨x, ⟨h2, -⟩, ⟨Y, hY, hDY⟩, h4⟩ : (((votedTwice S.all ∪ support S.resolved S.all C) ∩ committee s) ∩ support S.resolved S.all D).Nonempty := by
    by_contra hn
    have h1 := hc.union s ((votedTwice S.all ∪ support S.resolved S.all C) ∩ committee s) (support S.resolved S.all D)
    have h2 := hc.mono s ((votedTwice S.all ∪ support S.resolved S.all C) ∩ committee s ∪ support S.resolved S.all D) _ (Set.union_subset (Set.inter_subset_left.trans sub') sub)
    have h3 := hc.mono s _ _ hh
    rw [Set.not_nonempty_iff_eq_empty.1 hn, hc.empty] at h1
    unfold Heavy at hC
    unfold Majority at hD
    omega
  obtain ⟨⟨X, hX, hCX⟩, -⟩ := h2.resolve_left fun h => once_iff.2 h4 h
  obtain rfl := h4 X Y (hsub hX) (hsub hY)
  exact ht _ _ _ hCX hDY

/-- Votes that count the same back it too. -/
theorem Heavy.alike {T : Set B} {S S' : Look V B} (al : Alike T S S') {C : B} (hT : ∀ X, C ≤ X → X ∈ T) (h : Heavy size committee s S C) : Heavy size committee s S' C := by
  unfold Heavy at *
  rwa [← al.1, ← al.support hT]
end

section
variable {V B : Type} [PartialOrder B] [OrderBot B] {size : Nat → Set V → Nat} {committee : Nat → Set V} {s : Nat} {S : Look V B}

/-- Such a block has more than half by the count of a walk. -/
theorem Heavy.enough (hc : Counts size) (hsub : S.resolved ⊆ S.all) (hh : heard S.all ⊆ committee s) (htw : FewTwice size committee s S.all) {D : B} (hD : Heavy size committee s S D) :
    3 * size s (committee s) ≤ 4 * score size s S D ∧ size s (heard S.all) < 2 * score size s S D := by
  have e : (votedTwice S.all ∪ support S.resolved S.all D) ⊆ heard S.all := by
    rintro x (⟨X, _, hX, _⟩ | ⟨⟨X, hX, _⟩, _⟩)
    exacts [⟨X, hX⟩, ⟨X, hsub hX⟩]
  unfold Heavy at hD
  rw [Set.inter_eq_left.2 (e.trans hh)] at hD
  have hD : 3 * size s (committee s) ≤ 4 * score size s S D := hD
  have h1 := hc.mono s _ _ hh
  have h2 := hc.mono s (votedTwice S.all ∩ committee s) (committee s) Set.inter_subset_right
  unfold FewTwice at htw
  exact ⟨hD, by omega⟩
/-- And more than any other child of the block before it. -/
theorem Heavy.most (hc : Counts size) (hsub : S.resolved ⊆ S.all) (ht : Tree B) (hh : heard S.all ⊆ committee s) (htw : FewTwice size committee s S.all) {H D D' : B} (hcov : H ⋖ D) (hcov' : H ⋖ D') (hne : D' ≠ D)
    (hD : Heavy size committee s S D) : score size s S D' < score size s S D := by
  have hD := (hD.enough hc hsub hh htw).1
  have e : ∀ E : B, (votedTwice S.all ∪ support S.resolved S.all E) ⊆ heard S.all := by
    rintro E x (⟨X, _, hX, _⟩ | ⟨⟨X, hX, _⟩, _⟩)
    exacts [⟨X, hX⟩, ⟨X, hsub hX⟩]
  have htw' : 2 * size s (votedTwice S.all) < size s (committee s) := by
    unfold FewTwice at htw
    rwa [Set.inter_eq_left.2 (fun x hx => hh (by obtain ⟨X, _, hX, _⟩ := hx; exact ⟨X, hX⟩))] at htw
  have h2 := score_eq (s := s) (S := S) hc D
  have h3 := score_eq (s := s) (S := S) hc D'
  have h4 := hc.union s (support S.resolved S.all D) (support S.resolved S.all D')
  rw [apart hsub ht hcov hcov' hne, hc.empty] at h4
  have h5 := hc.union s (votedTwice S.all) (support S.resolved S.all D ∪ support S.resolved S.all D')
  rw [Set.inter_union_distrib_left, twice_once, twice_once, Set.empty_union, hc.empty] at h5
  have h6 := hc.mono s (votedTwice S.all ∪ (support S.resolved S.all D ∪ support S.resolved S.all D')) (committee s)
    (Set.union_subset ((Set.subset_union_left.trans (e D)).trans hh) (Set.union_subset ((Set.subset_union_right.trans (e D)).trans hh) ((Set.subset_union_right.trans (e D')).trans hh)))
  omega
end

/-- The walk passes `C`, and goes on from there. -/
theorem heavy_passes {V B : Type} [PartialOrder B] [OrderBot B] {size : Nat → Set V → Nat} {committee : Nat → Set V} {rank : B → Nat} {cross stop : Set B} {s : Nat} {S : Look V B} {X C H : B}
    (hsub : S.resolved ⊆ S.all) (hc : Counts size) (ht : Tree B) (hf : cross.Finite) (hX : X ≤ C) (hh : heard S.all ⊆ committee s) (htw : FewTwice size committee s S.all)
    (hC : Heavy size committee s S C) (hk : ∀ D, X < D → D ≤ C → D ∈ cross) : let w := byScore size rank cross stop s S
    ReflTransGen w.Step X H → w.children H = ∅ → ReflTransGen w.Step X C ∧ ReflTransGen w.Step C H := by
  intro w h he
  refine passes (fun Y hY hlt => ?_) h he hX
  obtain ⟨D, hcov, hDC⟩ := cover (hf.subset fun D (h : Y < D ∧ D ≤ C) => hk D (hY.trans_lt h.1) h.2) hlt
  have hD := hC.mono hc hDC
  exact ⟨D, hDC, ⟨hcov, hk D (hY.trans_lt hcov.1) hDC, fun _ => (hD.enough hc hsub hh htw).2⟩, fun D' hD' hne => Or.inl (hD.most hc hsub ht hh htw hcov hD'.1 hne)⟩

theorem walkPassesThem : WalkPassesThem := by
  intro V B _ _ size committee rank cross stop s S X C H w hsub hc ht hf hX hh htw hC hk h he
  exact walk_le (heavy_passes hsub hc ht hf hX hh htw hC hk h he).2

/-! ## On a run -/

section
variable {V B : Type} [PartialOrder B] [OrderBot B] {P : Parts V B} {r : Run V B} {size : Nat → Set V → Nat} {committee : Nat → Set V}

/-- Who voted twice is no voter. -/
theorem twice_others (h : r.Follows P) {S : Votes V B} {s : Nat} (hS : ∀ x X, (x, X) ∈ S → ∃ v d, (x, X) ∈ r.seen v s d) : votedTwice S ⊆ r.others s \ r.voters s := by
  rintro x ⟨X, Y, hX, hY, hn⟩
  obtain ⟨v, d, hX⟩ := hS x X hX
  obtain ⟨w, d', hY⟩ := hS x Y hY
  have g := h.genuine v s d x X hX
  have hv : x ∉ r.voters s := fun hv => hn ((g.2 hv).trans ((h.genuine w s d' x Y hY).2 hv).symm)
  exact ⟨g.1.resolve_left hv, hv⟩

/-- What the rule says about the votes of one write. -/
@[expose] def Genuine (r : Run V B) (s : Nat) (w : Write V B) : Prop := w.votes.resolved ⊆ w.votes.all ∧
  ∀ x X, (x, X) ∈ w.votes.all → (x ∈ r.voters s ∨ x ∈ r.others s) ∧ (x ∈ r.voters s → X = r.vote s x)

/-- One of the voters is behind a block that three quarters back. -/
theorem quarters_voter (hc : Counts size) {s C} {w : Write V B} (hw : Genuine r s w) (hf : 2 * size s (r.others s \ r.voters s) < size s (committee s)) (hC : ThreeQuarters size committee s w.votes C) :
    ∃ x ∈ r.voters s, C ≤ r.vote s x ∧ (x, r.vote s x) ∈ w.votes.all := by
  by_contra hn
  push Not at hn
  have := hc.mono s (backers w.votes C ∩ committee s) (r.others s \ r.voters s) fun x ⟨⟨X, hX, hCX⟩, _⟩ => by
    have g := hw.2 x X (hw.1 hX)
    have hv : x ∉ r.voters s := fun hv => hn x hv (g.2 hv ▸ hCX) (g.2 hv ▸ hw.1 hX)
    exact ⟨g.1.resolve_left hv, hv⟩
  unfold ThreeQuarters at hC
  omega

/-- What the test says about each write, whatever locks the node has. -/
theorem allowed {last : Nat → Set (Lock B) → Nat} {s : Nat} : ∀ {ws : List (Write V B)} {S : Stock B}, S.AllowsAll size committee last s ws → ∀ w ∈ ws, w.limits.root ≤ w.block ∧ ThreeQuarters size committee s w.votes w.block
  | [], _, _, _, hw => by cases hw
  | _ :: _, _, h, w, hw => (List.mem_cons.1 hw).elim (fun e => e ▸ ⟨h.1.1, h.1.2.1⟩) (allowed h.2 w)

theorem quick_allowed {last : Nat → Set (Lock B) → Nat} {Φ : V → Nat → Limits B} {Λ : Locks V B} {q : Quick V B} {b : Ballot V B} (R : q.Rule Λ Φ last size committee b r) {v s} :
    ∀ w ∈ q.all v (s + 1), w.limits.root ≤ w.block ∧ ThreeQuarters size committee (s + 1) w.votes w.block := fun w hw =>
  (List.mem_append.1 hw).elim (allowed (R.may v s).1 w) (allowed (R.may v s).2 w)

theorem quickSound : QuickSound := by
  intro V B _ _ size committee last Φ c Λ q b r hc h R s hf
  cases s with
  | zero =>
    have e : ∀ v, q.all v 0 = [] := fun v => by unfold Quick.all; rw [R.start, R.start]; rfl
    exact ⟨fun v _ w hw => (List.not_mem_nil (e v ▸ hw)).elim, fun v w hw => (List.not_mem_nil (e v ▸ hw)).elim⟩
  | succ s =>
    refine ⟨fun v v' w hw w' hw' => ?_, fun v w hw => ?_⟩
    · have g := R.genuine v _ w hw
      have g' := R.genuine v' _ w' hw'
      refine threeQuartersMeet V B size committee (s + 1) _ _ _ _ hc h.tree ?_ (quick_allowed R w hw).2 (quick_allowed R w' hw').2
      have h1 := hc.mono (s + 1) (votedTwice (w.votes.resolved ∪ w'.votes.resolved) ∩ committee (s + 1)) (r.others (s + 1) \ r.voters (s + 1)) (by
        rintro x ⟨⟨X, Y, hX, hY, hn⟩, -⟩
        have G : ∀ {Z}, (x, Z) ∈ w.votes.resolved ∪ w'.votes.resolved → (x ∈ r.voters (s + 1) ∨ x ∈ r.others (s + 1)) ∧ (x ∈ r.voters (s + 1) → Z = r.vote (s + 1) x) :=
          fun hZ => hZ.elim (fun h => g.2 _ _ (g.1 h)) fun h => g'.2 _ _ (g'.1 h)
        have hv : x ∉ r.voters (s + 1) := fun hv => hn (((G hX).2 hv).trans ((G hY).2 hv).symm)
        exact ⟨(G hX).1.resolve_left hv, hv⟩)
      unfold FewTwice
      omega
    · obtain ⟨x, h1, h2, -⟩ := quarters_voter hc (R.genuine v _ w hw) hf (quick_allowed R w hw).2
      exact ⟨x, h1, h2⟩

theorem onTimeFew : OnTimeFew := by
  intro V B _ _ P r committee hc hm s hs
  have h1 := hc.union s (r.others s \ r.voters s) (r.voters s)
  rw [Set.sdiff_inter_self, hc.empty] at h1
  have h2 := hc.mono s (r.others s \ r.voters s ∪ r.voters s) (committee s) fun x hx => hm s (hx.elim (fun h => Or.inr h.1) Or.inl)
  have h3 := hc.mono s (r.others s \ r.voters s) (r.others s) Set.sdiff_subset
  have h4 := hs.majority
  omega
end

end Consensus.Layers.Optimistic
end

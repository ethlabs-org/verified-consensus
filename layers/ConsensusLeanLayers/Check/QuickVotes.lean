module
public import ConsensusLeanLayers.Check.Framed
public import ConsensusLeanLayers.Optimistic.Obligations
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

/-- **A block wins that three quarters of the committee back**, whether they support it here or voted twice, if fewer than half voted twice. -/
theorem quarters_win (hc : Counts size) {S : Look V B} (hh : heard S.all ⊆ committee s) (htw : FewTwice size committee s S.all) {A : Set V} (hA : 3 * size s (committee s) ≤ 4 * size s (A ∩ committee s))
    {C : B} (h : ∀ x ∈ A ∩ committee s, x ∉ votedTwice S.all → ∃ X, (x, X) ∈ S.resolved ∧ C ≤ X) : Wins size s S C := by
  refine wins_of hc _ h ?_
  have h1 := hc.mono s _ _ hh
  have h2 := hc.mono s (A ∩ committee s ∩ votedTwice S.all) (votedTwice S.all ∩ committee s) fun _ hx => ⟨hx.2, hx.1.2⟩
  unfold FewTwice at htw
  omega

theorem threeQuartersMeet : ThreeQuartersMeet := by
  intro V B _ _ size committee s S S' C C' hc ht hf h h'
  let U : Look V B := full {x | x ∈ S.resolved ∪ S'.resolved ∧ x.1 ∈ committee s} 0
  have few : FewTwice size committee s U.all := by
    have := hc.mono s (votedTwice U.all ∩ committee s) (votedTwice (S.resolved ∪ S'.resolved) ∩ committee s) (Set.inter_subset_inter_left _ (twice_mono fun _ (h : _ ∧ _) => h.1))
    unfold FewTwice at *; omega
  exact (quarters_win hc (S := U) (fun _ ⟨_, hX⟩ => hX.2) few h fun x ⟨⟨X, hX, hC⟩, hx⟩ _ => ⟨X, ⟨Or.inl hX, hx⟩, hC⟩).one le_rfl hc ht
    (quarters_win hc (S := U) (fun _ ⟨_, hX⟩ => hX.2) few h' fun x ⟨⟨X, hX, hC⟩, hx⟩ _ => ⟨X, ⟨Or.inr hX, hx⟩, hC⟩)
end

theorem walkPassesThem : WalkPassesThem := by
  intro V B _ _ size committee rank cross stop s S X C H w hsub hc ht hf hX hh htw hC hk h he
  exact walk_le (wins_passes hsub hc ht hf hX (quarters_win hc hh htw hC fun x hx hn => (hx.1.resolve_left hn).1) hk h he).2

/-! ## On a run -/

section
variable {V B : Type} [PartialOrder B] [OrderBot B] {P : Parts V B} {r : Run V B} {size : Nat → Set V → Nat} {committee : Nat → Set V}

/-- Who voted twice is no voter. -/
theorem twice_others {S : Votes V B} {s : Nat} (gen : ∀ x X, (x, X) ∈ S → (x ∈ r.voters s ∨ x ∈ r.others s) ∧ (x ∈ r.voters s → X = r.vote s x)) : votedTwice S ⊆ r.others s \ r.voters s := fun x ⟨X, Y, hX, hY, hn⟩ =>
  have hv : x ∉ r.voters s := fun hv => hn (((gen x X hX).2 hv).trans ((gen x Y hY).2 hv).symm)
  ⟨(gen x X hX).1.resolve_left hv, hv⟩

/-- **What all voters voted for wins** wherever their votes are, if they outnumber the others. -/
theorem voters_win (hc : Counts size) {S : Look V B} {s : Nat} {C : B} (hm : size s (r.others s) < size s (r.voters s)) (gen : ∀ x X, (x, X) ∈ S.all → (x ∈ r.voters s ∨ x ∈ r.others s) ∧ (x ∈ r.voters s → X = r.vote s x))
    (h : ∀ x ∈ r.voters s, (x, r.vote s x) ∈ S.resolved ∧ C ≤ r.vote s x) : Wins size s S C := by
  refine wins_of hc (r.voters s) (fun x hx _ => ⟨_, h x hx⟩) ?_
  have h0 : r.voters s ∩ votedTwice S.all = ∅ := Set.eq_empty_of_forall_notMem fun x ⟨h1, h2⟩ => (twice_others gen h2).2 h1
  rw [h0, hc.empty]
  have h1 := hc.mono s (heard S.all) (r.voters s ∪ r.others s) fun x ⟨Y, hY⟩ => (gen x Y hY).1
  have h2 := size_union_le hc s (r.voters s) (r.others s)
  omega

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
theorem allowed {e : Fresh B} {s : Nat} : ∀ {ws : List (Write V B)} {S : Stock B}, S.AllowsAll size committee e s ws → ∀ w ∈ ws, w.limits.root ≤ w.block ∧ ThreeQuarters size committee s w.votes w.block
  | [], _, _, _, hw => by cases hw
  | _ :: _, _, h, w, hw => (List.mem_cons.1 hw).elim (fun e => e ▸ ⟨h.1.1, h.1.2.1⟩) (allowed h.2 w)

theorem quick_allowed {e : Fresh B} {Φ : V → Nat → Limits B} {Λ : Locks V B} {q : Quick V B} {b : Ballot V B} (R : q.Allowed Λ Φ e size committee b r) {v s} :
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
      have h1 := hc.mono (s + 1) (votedTwice (w.votes.resolved ∪ w'.votes.resolved) ∩ committee (s + 1)) _ (Set.inter_subset_left.trans (twice_others fun x X hX => hX.elim (fun h => g.2 x X (g.1 h)) fun h => g'.2 x X (g'.1 h)))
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

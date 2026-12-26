module
public import ConsensusLeanTest.Layers.Check.Chain
public import ConsensusLeanTest.Layers.Plain.Core

@[expose] public section

/-! # A check that the short text is a special case of the core

Not part of the design and not measured. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Plain

open Chain

variable {V B : Type} [PartialOrder B] [OrderBot B] {r : Run V B} {P : Parts V B}

namespace Run

theorem look_eq {v s d t} : r.core.look v s d t = full (r.seen v s d) t := look_full (fun _ _ => rfl) fun _ _ => rfl

theorem view_eq (hb : ∀ s v S, P.ballot.takes s v S ⊆ S) (h : ∀ s v, ∀ Q ∈ r.received s v, Q.parent < Q.block ∧ Q.votes.resolved = Q.votes.all) (v : V) (s : Nat) : r.core.view P.ballot v s = full (r.view P v s) (4 * s + 5) := by
  rw [view_full (fun _ _ => rfl) (fun _ _ => rfl) hb fun Q hQ => (h _ _ Q hQ).2]
  refine congrArg (fun S => full (r.seen v s 3 ∪ S) _) (Set.ext fun x => ?_)
  exact ⟨fun ⟨⟨Q, y⟩, ⟨h1, h2, h3⟩, e⟩ => by obtain rfl : y = x := e; exact ⟨⟨Q, h1, h2⟩, h3⟩, fun ⟨⟨Q, h1, h2⟩, h3⟩ => ⟨(Q, x), ⟨h1, h2, h3⟩, rfl⟩⟩

theorem held_eq (v : V) (s : Nat) : ({ writes := P.writes } : Locks V B).held v (r.core.diary P.ballot v) s = r.held P v s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Locks.held]
    simp only [(next_still P.writes v _ s _).1, (next_still P.writes v _ s _).2, Set.image_id']
    rw [ih, Run.held]
    have e : (fun i (_ : i ≤ s) => (r.core.diary P.ballot v).notes i) = fun i _ => r.notes v i := by
      funext i _
      change r.core.notes v i = _
      unfold Chain.Run.notes
      rw [look_eq]; rfl
    rw [e]

theorem binds_eq {v s S} : P.core.binds r.core v s S = Lock.block '' r.held P v s := by
  change Lock.block '' ((fun L => L) '' _) = _
  rw [Set.image_id', held_eq]

theorem head_eq {v s t H} {S : Votes V B} : r.core.Head P.core v s (full S t) H ↔ r.Head P v s S H := by
  change IsHead P.size (P.core.binds r.core v s _) s (full S t) H ↔ _
  rw [binds_eq]
  exact ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

theorem follows (hb : ∀ s v S, P.ballot.takes s v S ⊆ S) (h : r.Follows P) : r.core.Follows P.core where
  tree := h.tree
  start := h.start
  genuine := h.genuine
  before _ _ _ _ := subset_rfl
  keeps s d' h6 v hv d hd := h.keeps s v hv d d' hd h6
  roots _ _ := rfl
  stores _ _ _ _ := subset_rfl
  climbs _ _ _ _ := le_rfl
  joined := h.joined
  results s v hv C := by rw [look_eq]; exact h.results s v hv C
  asleep := h.asleep
  onParent s v Q hQ := ⟨(h.onParent s v Q hQ).1, trivial⟩
  votes s v hv := by
    obtain ⟨H, h1, h2⟩ := h.votes s v hv
    exact ⟨H, by rw [show P.core.ballot = P.ballot from rfl, view_eq hb h.onParent]; exact head_eq.2 h1, by rw [Chain.Run.open_all _ _ rfl]; exact h2, fun h => h.elim⟩
  proposes s p Q hl := by
    obtain ⟨h1, h2, h3, H, h4, h5⟩ := h.proposes s p Q hl
    exact ⟨h1, h2, by rw [look_eq]; exact h3, H, by rw [h3]; exact head_eq.2 h4, h5⟩

theorem refines : (r.outcome P).Refines (r.core.outcome P.core) where
  good s h := { toOnTime := ⟨h.arrive, fun _ _ _ _ _ => trivial, h.majority⟩, relay := fun d a b v hv w hw _ => ⟨h.relay v hv w hw d a b, fun _ _ _ => trivial⟩, earlier := fun _ _ _ _ _ _ _ => trivial, proposal := fun x hx v hv _ _ => h.proposal x hx v hv }
  onTime s h := ⟨h.arrive, fun _ _ _ _ _ => trivial, h.majority⟩
  awake := rfl
  voters := rfl
  vote := rfl
  confirms v s C := by
    refine and_congr (exists_congr fun R => and_congr_left fun _ => (or_iff_left fun h => nomatch h.2.2).symm) ?_
    have e : P.core.vetoes r.core v s = Lock.block '' r.held P v s := by
      change Lock.block '' ((fun L => L) '' ((fun L => L) '' _)) = _
      rw [Set.image_id', Set.image_id', held_eq]
    rw [e]
    exact ⟨fun h X ⟨L, hL, e⟩ => e ▸ h L hL, fun h L hL => h _ ⟨L, hL, rfl⟩⟩
  onlyLeader _ _ _ _ h := h
  hasHead v s h S := let ⟨H, hH⟩ := h (full S 0) subset_rfl; ⟨H, head_eq.1 hH⟩

/-! ### The other way, for examples -/

/-- A run of the core with nothing more in it is a run of the short text. -/
theorem follows_back (hb : ∀ s v S, P.ballot.takes s v S ⊆ S) (hf : ∀ s v, ∀ Q ∈ r.received s v, Q.votes.resolved = Q.votes.all) (h : r.core.Follows P.core) : r.Follows P := by
  have par : ∀ s v, ∀ Q ∈ r.received s v, Q.parent < Q.block ∧ Q.votes.resolved = Q.votes.all := fun s v Q hQ => ⟨(h.onParent s v Q hQ).1, hf s v Q hQ⟩
  refine ⟨h.tree, h.start, h.genuine, fun s v hv d d' hd h6 => h.keeps s d' h6 v hv d hd, h.joined, fun s v hv C => ?_, h.asleep, par, fun s v hv => ?_, fun s p Q hl => ?_⟩
  · have := h.results s v hv C
    rwa [look_eq] at this
  · obtain ⟨H, h1, h2, -⟩ := h.votes s v hv
    rw [show P.core.ballot = P.ballot from rfl, view_eq hb par] at h1
    rw [Chain.Run.open_all _ _ rfl] at h2
    exact ⟨H, head_eq.1 h1, h2⟩
  · obtain ⟨h1, h2, h3, H, h4, h5⟩ := h.proposes s p Q hl
    rw [look_eq] at h3
    rw [h3] at h4
    exact ⟨h1, h2, h3, H, head_eq.1 h4, h5⟩

theorem onTime_iff {s : Nat} : r.OnTime P s ↔ r.core.OnTime P.core.toCount s := ⟨refines.onTime s, fun h => ⟨h.arrive, h.majority⟩⟩
theorem good_iff {s : Nat} : r.Good P s ↔ r.core.Good P.core.toCount s := ⟨refines.good s, fun h =>
  { toOnTime := onTime_iff.2 h.toOnTime, relay := fun v hv w hw d a b => (h.relay d a b v hv w hw fun _ h' => h'.elim).1
    proposal := fun x hx v hv => h.proposal x hx v hv (fun h' => h'.elim) bot_le }⟩

end Run

/-- **The short text is a special case of the core.** -/
theorem specialCase : SpecialCase := fun _ _ _ _ _ _ hb h => ⟨Run.follows hb h, Run.refines⟩

end Consensus.Layers.Plain
end

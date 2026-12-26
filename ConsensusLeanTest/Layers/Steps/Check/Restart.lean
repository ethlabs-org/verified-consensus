module
public import ConsensusLeanTest.Layers.Steps.Restart.Glue

public section

/-! # A check of the step from nodes that restart to the paper level

Not part of the design and not measured. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Steps.Restart

open Chain Node

/-- The steps for the slots before `i` read the notes of these slots only. -/
theorem after_congr {V B : Type} (K : Keeper V B) {n n' : Nat → Note V B} {turn : Nat → Turn} : ∀ {i}, (∀ j < i, n j = n' j) →
    K.after n turn i = K.after n' turn i
  | 0, _ => rfl
  | i + 1, h => by
    rw [Keeper.after, Keeper.after, after_congr K fun j hj => h j (by omega), h i (by omega)]

theorem restartsFollow : RestartsFollow := by
  classical
  intro V B _ _ P locks r hK h
  let turn (v : V) (i : Nat) : Turn := if v ∈ r.awake i then .counts else if v ∈ r.restarts i then .restarts else .sleeps
  have st : ∀ v s, r.state v s = P.keeper.after (r.notes P.ballot v) (turn v) s := by
    intro v s
    induction s with
    | zero => exact h.first v
    | succ s ih =>
      rw [Keeper.after, ← ih]
      by_cases hv : v ∈ r.awake s
      · rw [show turn v s = .counts from ite_eq_left hv]; exact h.counts s v hv
      · by_cases hr : v ∈ r.restarts s
        · rw [show turn v s = .restarts from (ite_eq_right hv).trans (ite_eq_left hr)]; exact h.restart s v hr
        · rw [show turn v s = .sleeps from (ite_eq_right hv).trans (ite_eq_right hr)]; exact h.sleeps s v hv hr
  have none' : ∀ v i, turn v i ≠ .counts → r.result v i = none := fun v i hi =>
    h.chain.asleep i v fun hv => hi (ite_eq_left hv)
  have votes : ∀ v s S, P.keeper.binds (r.state v s) (s + 1) = locks (r.notesFor P.ballot v s S) (s + 1) := by
    intro v s S
    rw [st, after_congr P.keeper (n' := r.notesFor P.ballot v s S)]
    · exact hK _ _ (none' v) (s + 1) s (by omega) (by omega)
    · intro j hj
      unfold Run.notesFor
      rw [ite_eq_right (by omega)]
  have done : ∀ v s, P.keeper.binds (r.state v (s + 1)) (s + 1) = locks (r.notes P.ballot v) (s + 1) := fun v s => by
    rw [st]
    exact hK _ _ (none' v) (s + 1) (s + 1) (by omega) le_rfl
  have c := h.chain
  refine ⟨⟨c.tree, c.start, c.genuine, c.keeps, c.joined, c.results, c.asleep, c.onParent, fun s v hv => ?_, fun s p Q hl => ?_⟩,
    ⟨fun _ hs => hs, rfl, rfl, rfl, fun v s C => ?_, fun _ _ _ _ hl => hl⟩⟩
  · obtain ⟨H, hH, hp⟩ := c.votes s v hv
    rw [votes v s (r.view P.ballot v s)] at hH
    exact ⟨H, hH, hp⟩
  · obtain ⟨h1, h2, H, hH, hb⟩ := c.proposes s p Q hl
    rw [votes p s Q.votes] at hH
    exact ⟨h1, h2, H, hH, hb⟩
  · change (_ ∧ ∀ X ∈ P.keeper.binds (r.state v (s + 1)) (s + 1), _) ↔ _
    rw [done]
    rfl

end Consensus.Layers.Steps.Restart
end

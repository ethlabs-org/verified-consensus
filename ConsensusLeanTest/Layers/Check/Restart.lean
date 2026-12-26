module
public import ConsensusLeanTest.Layers.Restart.Glue

public section

/-! # A check of the step from nodes that restart to the paper level

Not part of the design and not measured. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Restart

open Chain Node

theorem restartsFollow : RestartsFollow := by
  classical
  intro V B _ _ P Λ r hK h
  let turn (v : V) (i : Nat) : Turn := if v ∈ r.awake i then .counts else if v ∈ r.restarts i then .restarts else .sleeps
  have st : ∀ v s, r.state v s = P.keeper.after (r.diary P.ballot v) (turn v) s := by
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
  have keeps := fun v => hK v (r.diary P.ballot v) (turn v) (fun i => by
      change v ∈ r.up i 5 ↔ (if v ∈ r.awake i then Turn.counts else if v ∈ r.restarts i then .restarts else .sleeps) = .counts
      rw [h.settles]
      split
      · simp [*]
      · split <;> simp [*]) fun i hi =>
    h.chain.asleep i v fun hv => hi (ite_eq_left hv)
  have binds : r.parts.binds r.toRun = (simple P.size Λ P.ballot).binds r.toRun := by
    funext v s votes
    change P.keeper.binds (r.state v s) s votes = _
    rw [st]
    exact (keeps v s).1 votes
  have c := h.chain
  have head : ∀ {v s S H}, r.toRun.Head r.parts v s S H → r.toRun.Head (simple P.size Λ P.ballot) v s S H := by
    intro v s S H hH
    unfold Chain.Run.Head at hH ⊢
    rw [← binds]
    exact hH
  refine ⟨⟨c.tree, c.start, c.genuine, c.before, c.keeps, c.stores, c.roots, c.climbs, c.joined, c.results, c.asleep, c.onParent, fun s v hv => ?_, fun s p Q hl => ?_⟩,
    ⟨fun _ hs => hs, fun _ hs => hs, rfl, rfl, rfl, fun v s C => ?_, fun _ _ _ _ hl => hl, fun v s hh votes hsub => ?_⟩⟩
  · obtain ⟨H, hH, hp⟩ := c.votes s v hv
    exact ⟨H, head hH, hp⟩
  · obtain ⟨h1, h1', h2, H, hH, hb⟩ := c.proposes s p Q hl
    exact ⟨h1, h1', h2, H, head hH, hb⟩
  · change (_ ∧ ∀ X ∈ P.keeper.binds (r.state v (s + 1)) s (r.used P.ballot v s), _) ↔ _
    refine and_congr_right fun ⟨R, hR, _⟩ => ?_
    have hv : v ∈ r.awake s := by
      by_contra hv
      rcases hR with hR | hR
      · exact Option.some_ne_none R (hR.symm.trans (h.chain.asleep s v hv))
      · exact hv hR.2.1
    have e := (keeps v s).2 (show v ∈ r.up s 5 from h.settles s ▸ hv)
    rw [st]
    change (∀ X ∈ P.keeper.binds _ s ((r.diary P.ballot v).used s), _) ↔ _
    rw [e]
    rfl
  · obtain ⟨H, hH⟩ := hh votes hsub
    refine ⟨H, ?_⟩
    unfold Chain.Run.Head at hH ⊢
    rw [binds]
    exact hH

end Consensus.Layers.Restart
end

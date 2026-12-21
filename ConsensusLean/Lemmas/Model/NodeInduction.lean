module
public import ConsensusLean.Spec.Model.System
import ConsensusLean.Lemmas.Model.Objects

public section

/-! # Induction over the events of one node

A property of one node holds at every event cut if it holds at the start and each event keeps it.
`Run.node_induction` splits off the events that are not the node's, so a proof handles only its
ticks, deliveries and restarts. -/

namespace Consensus.Model.Run

variable {V : Type} [Fintype V] {O : OutputSchema} {F : ProtocolFamily O} {E : Env V}

/-- **Induction over the cuts of one node.** `Q i nd` holds of the node `v` at every cut if it holds
at the start and every event keeps it: one that is not `v`'s, and its ticks, deliveries and
restarts. -/
theorem node_induction [DecidableEq V] (rho : Run F E) (v : V)
    {Q : Nat → Node (protoOf F E) → Prop} (init : Q 0 (rho.initWorld v))
    (idle : ∀ i nd, (∀ e, rho.events[i]? = some e → e.node ≠ v) → Q i nd → Q (i + 1) nd)
    (tick : ∀ i t, rho.events[i]? = some (.tick v t) → Q i (rho.stateBefore i v) →
      Q (i + 1) (rho.tick (rho.stateBefore i v) v t).1)
    (deliver : ∀ i o t, rho.events[i]? = some (.deliver v o t) → Q i (rho.stateBefore i v) →
      Q (i + 1) (rho.deliver (rho.stateBefore i v) v o t).1)
    (restart : ∀ i t, rho.events[i]? = some (.restart v t) → Q i (rho.stateBefore i v) →
      Q (i + 1) ⟨(protoOf F E).restore (rho.ownKey v)
        ((protoOf F E).durable (rho.stateBefore i v).st) t, (rho.stateBefore i v).seen⟩) :
    ∀ i, Q i (rho.stateBefore i v)
  | 0 => init
  | i + 1 => by
    have ih := node_induction rho v init idle tick deliver restart i
    cases he : rho.events[i]? with
    | none =>
      rw [show rho.stateBefore (i + 1) = rho.stateBefore i by
        simp [stateBefore, List.take_add_one, he]]
      exact idle i _ (by simp [he]) ih
    | some e =>
      by_cases hv : e.node = v
      · rw [rho.stateBefore_succ he]
        cases e <;> obtain rfl := hv <;> simp only [Event.node, step, Function.update_self]
        exacts [tick i _ he ih, deliver i _ _ he ih, restart i _ he ih]
      · rw [show rho.stateBefore (i + 1) v = rho.stateBefore i v by
          rw [rho.stateBefore_succ he]
          cases e <;> exact Function.update_of_ne (Ne.symm hv) _ _]
        exact idle i _ (fun e' he' => by cases he.symm.trans he'; exact hv) ih

end Consensus.Model.Run

end

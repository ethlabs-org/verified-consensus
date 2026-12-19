module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedActions
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Proto
import ConsensusLean.Lemmas.Model.Candidates

public section

/-! # Envelope identity of native actions and duty steps

A protocol action and a whole duty step (the action, then the release of its candidates) keep
the node envelope's own key and clock. Shared by the timed engine and its report and signing
source traces. -/

namespace Consensus.Goldilocks.Dynasty.Simulation
open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)
variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (dynastyFamily S epochOf) E)
  (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
/-- A protocol action keeps the envelope's own key and clock. -/
theorem act_envelope_identity
    (st : (dynastyProto S epochOf E).State)
    (d : (dynastyProto S epochOf E).Duty) :
    let post :=
        ((dynastyProto S epochOf E).act st d).1.1
            hn
    (post.envelope.self, post.envelope.now) =
      ((st.1 hn).envelope.self, (st.1 hn).envelope.now) := by
  cases d with
  | act s k => rfl
  | propose s hs =>
    dsimp only [dynastyProto, dynastyFamily, protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact propose_identity _ _ _ s
  | pollPropose t =>
    dsimp only [dynastyProto, dynastyFamily, protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact nodeTick_identity _ _ _
  | poll t =>
    dsimp only [dynastyProto, dynastyFamily, protoOf, compiled, compile,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact pollBatch_identity _ _ (t : Time)

omit [DecidableEq V] in
/-- A duty step keeps the envelope's own key and clock. -/
theorem dutyStep_envelope_identity (v : V)
    (nd : Model.Node (dynastyProto S epochOf E))
    (d : (dynastyProto S epochOf E).Duty) :
    let post := (rho.dutyStep v nd d).1.st.1 hn
    (post.envelope.self, post.envelope.now) =
      ((nd.st.1 hn).envelope.self, (nd.st.1 hn).envelope.now) := by
  classical
  unfold Model.Run.dutyStep
  split
  · apply Model.releaseAll_invariant
      (P := dynastyProto S epochOf E)
      (fun st => ((st.1 hn).envelope.self, (st.1 hn).envelope.now) =
        ((nd.st.1 hn).envelope.self, (nd.st.1 hn).envelope.now))
      rho.hash (rho.ownKey v)
    · intro st o hs _ h
      exact (recordOwn_identity (st.1 hn) o hs).trans h
    · exact act_envelope_identity S epochOf hn nd.st d
  · rfl

omit [DecidableEq V] in
/-- A whole duty list keeps the envelope's own key and clock. -/
theorem runDuties_envelope_identity (v : V)
    (nd : Model.Node (dynastyProto S epochOf E))
    (ds : List (dynastyProto S epochOf E).Duty) :
    let post := (rho.runDuties v nd ds).1.st.1 hn
    (post.envelope.self, post.envelope.now) =
      ((nd.st.1 hn).envelope.self, (nd.st.1 hn).envelope.now) := by
  induction ds generalizing nd with
  | nil => rfl
  | cons d ds ih =>
    rw [rho.runDuties_cons]
    exact (ih (rho.dutyStep v nd d).1).trans (dutyStep_envelope_identity S epochOf rho hn v nd d)

end Consensus.Goldilocks.Dynasty.Simulation
end

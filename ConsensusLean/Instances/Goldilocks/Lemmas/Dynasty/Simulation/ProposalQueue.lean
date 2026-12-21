module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.PublicationInventory
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Envelope
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import Mathlib.Tactic.LinearCombination

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

/-- A slot start cannot also be the AC voting phase. -/
theorem slotStart_not_vote_phase (s : Nat) :
    sp.ts s ≠ sp.ts (sp.slot (sp.ts s)) + sp.Δ := by
  intro h
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  set k : Int := (sp.slot (sp.ts s) : Int)
  have he : sp.Δ * (4 * (s : Int) - 4 * k - 1) = 0 := by
    change 4 * sp.Δ * (s : Int) = 4 * sp.Δ * k + sp.Δ at h
    linear_combination h
  clear_value k
  rcases mul_eq_zero.mp he with he | he
  · exact hΔ.ne' he
  · have h₃ : (4 * (s : Int) - 4 * k - 1 : Int) = 0 := he
    omega

/-- At a non-voting tick, the shared AC call cannot extend the dynasty queue. -/
theorem nodeTick_outbox_of_not_vote (st : AsChainShape.State sp R binding) sign release
    (ht : st.envelope.now ≠ sp.ts (sp.slot st.envelope.now) + sp.Δ) :
    (NodeAsChainShape.nodeTick (AsChainShape.adapter sign release) st).envelope.outbox =
      st.envelope.outbox := by
  classical
  have he : (AC.acOnTick sp st.envelope.self st.node.ac st.node.fg.toStore.toFrame
      st.envelope.now).2 = [] := by
    by_contra h
    exact ht (AC.acOnTick_vote_phase h).2
  unfold NodeAsChainShape.nodeTick
  split
  · change st.envelope.outbox ++ emitted st.envelope.voteIO
      [(Node.acCall st.envelope.self st.node st.envelope.now .tick).2] = _
    simp only [Node.acCall, ACInterface.step, emitted, List.flatMap_cons, List.flatMap_nil,
      he, List.filterMap_nil, List.append_nil]
  · rfl

open Shape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (dynastyFamily S epochOf) E)
  (hn : 1 ≤ Fintype.card V)

end Consensus.Goldilocks.Dynasty.Simulation

end

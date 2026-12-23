module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Inclusion
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LocalStep

/-! # The carried outbox holds only AC data

A node's outbox collects the AC emissions of its handler calls and the envelopes its release
step queues; duties that emit candidates empty it. So between steps it holds only AC data
messages: no block item, no FG attestation, no forwarded relay. -/

public section

namespace Consensus.EpbsGoldilocks.Family

open Wire

variable {ep : EpbsParams} {p : Model.Public}

/-- Every outbox entry is an AC data message. -/
def OutboxAC (L : Local ep p) : Prop := ∀ c ∈ L.outbox, ∃ m, c.1 = .data (.ac m)

theorem outboxAC_iff (L : Local ep p) : OutboxAC L ↔ ∀ c ∈ L.outbox, ∃ m, c.1 = .data (.ac m) :=
  Iff.rfl

private theorem outboxAC_of_eq {L U : Local ep p} (h : OutboxAC L) (he : U.outbox = L.outbox) :
    OutboxAC U := fun c hc => h c (he ▸ hc)

private theorem transition_outboxAC {L : Local ep p}
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L))))
    (h : OutboxAC L) : OutboxAC (transition L r) := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact h c hc
  · obtain ⟨cut, -, hc⟩ := List.mem_flatMap.mp hc
    cases cut with
    | fg _ => cases hc
    | ac l =>
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hc
      exact ⟨_, rfl⟩

private theorem publish_outboxAC {L : Local ep p} (origin : Option (Object p.n))
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L))))
    (h : OutboxAC L) : OutboxAC (publish L origin r) :=
  outboxAC_of_eq (transition_outboxAC r h) rfl

/-- Every step of the node keeps the outbox shape. -/
private theorem outboxAC_inv : DutyInv (ep := ep) (p := p) AnyObj OutboxAC :=
  .of_queues (fun _ _ _ _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ h => h) (fun _ _ _ h => h)
    (fun _ _ h => h) (fun origin r _ h => publish_outboxAC origin r h)
    (fun _ h => List.forall_mem_append.mpr ⟨h, List.forall_mem_singleton.mpr ⟨_, rfl⟩⟩)
    fun _ _ _ => trivial

/-- **The outbox holds only AC data at every cut.** -/
theorem outboxAC_atCut {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (i : Nat) : OutboxAC (Reads.atCut r v i) :=
  RunInv.stateBefore (rho := r.2) (v := v) (I := OutboxAC)
    { outboxAC_inv with
      digests := fun _ _ _ => trivial
      inbox := fun _ _ _ _ _ => trivial
      drain := fun _ => List.forall_mem_nil _
      receive_start := fun _ h => h
      clock := fun _ _ h => h
      deliver := fun _ h => h
      restart := fun _ _ => List.forall_mem_nil _ } (List.forall_mem_nil _) i

end Consensus.EpbsGoldilocks.Family

end

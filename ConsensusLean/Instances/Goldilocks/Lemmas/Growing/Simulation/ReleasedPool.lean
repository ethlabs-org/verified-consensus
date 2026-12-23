module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.AdmitsAtTick
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.HeldSign
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.EventGroups
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.GoldilocksStateAgreement
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.OwnReleaseProcessing
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Cut.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo

public section

/-! # Goldilocks Simulation: a released own attestation is in the releaser's pool

An own attestation enters the node's pool when it is released, not when it is signed. An engine
event releases an attestation only at a tick: a held attestation that the tick's first trailing
poll flushes, or the attestation that poll's FG update signs at a time the release schedule
allows. That poll processes both by the own `on_attestation`
(`pollBatch_node_eq`), and the rest of the tick keeps the pool (`tick_node_rel`), so the
attestation is in the node's pool after the event (`released_att_mem_pool`).

Every step is proved. -/

namespace Consensus.Goldilocks.Simulation
open AsChainShape

open Blocks Shape Node
open Consensus.Model (pubOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

omit [Fintype V] [DecidableEq V] in
/-- Processing attestations keeps the pool and adds each processed attestation. -/
private theorem mem_foldl_onAttestation {sp : AC.ACParams}
    {a : FG.Att sp.n} :
    ∀ (l : List (FG.Att sp.n)) (n : NodeState (goldilocksNode sp)),
      a ∈ l ∨ a ∈ n.fg.atts →
        a ∈ (l.foldl (fun n a => (Node.onAttestation n a).1) n).fg.atts
  | [], _, h => h.resolve_left List.not_mem_nil
  | b :: l, n, h => by
    rw [List.foldl_cons]
    refine mem_foldl_onAttestation l _ ?_
    by_cases hb : b ∈ n.fg.atts
    · have hn : (Node.onAttestation n b).1 = n := by
        simp [Node.onAttestation, Store.onAttestation, hb]
      rw [hn]
      rcases h with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr hb
        · exact Or.inl h
      · exact Or.inr h
    · have hn : (Node.onAttestation n b).1 =
          { n with fg := { n.fg with atts := n.fg.atts ++ [b] } } := by
        simp [Node.onAttestation, Store.onAttestation, hb]
      rw [hn]
      rcases h with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (by simp)
        · exact Or.inl h
      · exact Or.inr (by simp [h])

/-- The engine node of `v` is the generic replay's engine node. -/
private theorem stateAt_node_trace (v : V) (i : Nat) : (stateAt S rho hn v i).node =
    (traceEncoding S hn).adapter.node
      (NodeAsChainShape.CanonicalTrace.stateAt (traceEncoding S hn) rho v i) := by
  rw [stateAt_eq]
  exact traceEncoding_induction S hn (fun e _ =>
    ((rho.stateBefore i v).st.1 hn).node =
      e.adapter.node (NodeAsChainShape.CanonicalTrace.stateAt e rho v i)) fun _ => by
    rw (config := { transparency := .default })
      [NodeAsChainShape.CanonicalTrace.stateAt_eq, cast_eq]
    rfl

/-- **A released own attestation is in the releaser's pool.** An attestation an engine event
releases is in the pool of the event's node after the event: the event is a tick, and the tick's
first trailing poll processes it, as a held attestation it flushes or as the attestation its FG
update signs at a time the schedule allows release. -/
private theorem released_att_mem_pool (hv : rho.ExecutionValid) {i : Nat}
    {ev : Model.Event V (Model.protoOf (compiled (goldilocks S)) E).Object}
    (he : rho.events[i]? = some ev) {a : FG.Att (Fintype.card V)}
    (ho : (attObj a : (Model.protoOf (compiled (goldilocks S)) E).Object) ∈ rho.releasesAt i) :
    a ∈ (stateAt S rho hn ev.node (i + 1)).node.fg.atts := by
  cases ev with
  | tick v t =>
    change a ∈ (stateAt S rho hn v (i + 1)).node.fg.atts
    rw [stateAt_node_trace, NodeAsChainShape.CanonicalTrace.Encoding.OpLaws.tick_node_rel
      (traceEncoding_opLaws S hn) (goldilocks_ready S hn) rho hv he _ (trailing_rel S rho hn)]
    refine mem_foldl_onAttestation _ _ (Or.inl ?_)
    obtain ⟨hs, hn', hk, hh⟩ := beforeTrailing_state S rho hn hv v i t
    obtain ⟨hr, h | ⟨hp, C, hc⟩⟩ := att_release_cases S rho hn hv he ho
    · refine List.mem_append_left _ ?_
      rw [pollFlush_eq, hs, hn', hk, hr, hh]
      exact h
    · obtain ⟨hf, ha⟩ := fgSigned_of_tick_cut S rho hn hv he hp hc
      refine List.mem_append_right _ ?_
      rw [hf, hs, hn', hr, ha]
      exact List.mem_singleton_self _
  | deliver v o t => exact absurd ho (deliver_not_att S rho hn hv he a)
  | restart v t =>
    simp only [Model.Run.releasesAt, he] at ho
    exact absurd ho List.not_mem_nil

omit [Fintype V] [DecidableEq V] in
/-- An attestation in the pool after processing a list was in the pool before or in the list. -/
private theorem mem_of_mem_foldl_onAttestation {sp : AC.ACParams}
    {a : FG.Att sp.n} :
    ∀ (l : List (FG.Att sp.n)) (n : NodeState (goldilocksNode sp)),
      a ∈ (l.foldl (fun n a => (Node.onAttestation n a).1) n).fg.atts → a ∈ n.fg.atts ∨ a ∈ l
  | [], _, h => Or.inl h
  | b :: l, n, h => by
    rw [List.foldl_cons] at h
    rcases mem_of_mem_foldl_onAttestation l _ h with h | h
    · by_cases hb : b ∈ n.fg.atts
      · have hn : (Node.onAttestation n b).1 = n := by
          simp [Node.onAttestation, Store.onAttestation, hb]
        rw [hn] at h
        exact Or.inl h
      · have hn : (Node.onAttestation n b).1 =
            { n with fg := { n.fg with atts := n.fg.atts ++ [b] } } := by
          simp [Node.onAttestation, Store.onAttestation, hb]
        rw [hn] at h
        simp only [List.mem_append, List.mem_singleton] at h
        rcases h with h | rfl
        · exact Or.inl h
        · exact Or.inr List.mem_cons_self
    · exact Or.inr (List.mem_cons_of_mem _ h)

/-- **A tick grows the pool only by its own admissions.** An attestation in `v`'s pool after its
tick was in the pool before it or is an own admission of the tick. -/
private theorem tick_pool_split (hv : rho.ExecutionValid) {i : Nat} {v : V} {t : Time}
    (he : rho.events[i]? = some (.tick v t)) {a : FG.Att (Fintype.card V)}
    (ha : a ∈ (stateAt S rho hn v (i + 1)).node.fg.atts) :
    a ∈ (stateAt S rho hn v i).node.fg.atts ∨ a ∈ admitsAt S rho hn v i := by
  have h := (traceEncoding_lawful S hn).tick_admits rho hv he
  change _ = (NodeAsChainShape.CanonicalTrace.admitsAt (traceEncoding S hn) rho v i).foldl
    (fun n a => (Node.onAttestation n a).1) _ at h
  rw [stateAt_node_trace S rho hn, h] at ha
  simp only [admitsAt_eq, stateAt_node_trace S rho hn]
  rw [← NodeAsChainShape.CanonicalTrace.admitsAt_eq]
  rcases mem_of_mem_foldl_onAttestation _ _ ha with h | h
  · left
    rw [NodeAsChainShape.CanonicalTrace.postTick_eq] at h
    split at h
    · rwa [NodeAsChainShape.CanonicalTrace.exec_tick_atts] at h
    · exact h
  · exact Or.inr h

/-- **An own attestation is processed by its releaser no later than its release.** The released
attestation is in the releaser's pool after the releasing tick (`released_att_mem_pool`): an own
admission of that tick, processed at the tick's time (`admit_processAt`), or already in the pool
before the tick, whose agreement with the trace (`simTrace_state_of`) makes it an attestation the
node processed at an earlier cut of the trace's prefix through that time (`pool_processed`). -/
theorem released_att_processAt (hv : rho.ExecutionValid) {v : V}
    {a : FG.Att (Fintype.card V)} {t : Time} (hs : rho.releases v (attObj a) t) :
    ∃ k, (simTrace S rho hn).ProcessAttAt (rho.ownKey v) k a ∧
      (simTrace S rho hn).time k ≤ t := by
  obtain ⟨i, he, ho⟩ := hs
  rcases he with he | ⟨o, he⟩
  swap
  · exact absurd ho (deliver_not_att S rho hn hv he a)
  have hpool := released_att_mem_pool S rho hn hv he ho
  rcases tick_pool_split S rho hn hv he hpool with hold | hadm
  swap
  · obtain ⟨k, hk, ht⟩ := Obligations.admit_processAt S rho hn he hadm
    exact ⟨k, hk, ht.le⟩
  have hi : i ≤ rho.events.length := (List.getElem?_eq_some_iff.mp he).1.le
  have hm := List.mem_of_getElem? he
  have hstate := simTrace_state_of S rho hn hv (v := v)
    (fun he' hnode => hnode ▸ event_honest_zero S rho hv he') i hi
  rw [hstate] at hold
  have hlaws := (Model.sysOf_laws schema (compiled (goldilocks S)) V).trace ⟨E, rho⟩ hv
  have hct : rho.cutTime i ≤ t := by
    have h := hlaws.cutTime_mono i (i + 1) (Nat.le_succ i)
      ((List.getElem?_eq_some_iff.mp he).1)
    change rho.cutTime i ≤ rho.cutTime (i + 1) at h
    simpa only [Model.Run.cutTime, he, Model.Event.time] using h
  have h0 : 0 ≤ rho.cutTime i := by
    have h := hlaws.cutTime_mono 0 i (Nat.zero_le i) hi
    change rho.cutTime 0 ≤ rho.cutTime i at h
    exact h
  have hth : t ≤ rho.horizon := (hv.in_horizon _ hm).2
  have hfa : v ∉ rho.faultyAt (rho.cutTime i) := fun hf =>
    hv.honest_only _ hm (rho.faultyAt_mono hct hf)
  have hrun := (simTraceAt_goldilocksRun S rho hn hv).upTo h0
  have hy := honest_ownKey_at S rho hfa (hct.trans hth)
  have hcut : ∀ k < cutMap S rho hn i, (simTraceAt S rho hn).time k ≤ rho.cutTime i := by
    rw [simTraceAt_eq, (simTrace_encoding S rho hn).1, (simTrace_encoding S rho hn).2]
    exact (NodeAsChainShape.CanonicalTrace.cutMap_time_bounds (traceEncoding S hn) rho hv hi).1
  rw [← simTraceAt_eq S rho hn, ← Trace.upTo_state _ _ hcut] at hold
  obtain ⟨k, -, hk⟩ := Healing.pool_processed hrun.toLocalRun hy hold
  rw [← simTraceAt_eq S rho hn]
  rcases hk with hk | ⟨B, hB, hB'⟩
  · obtain ⟨hkt, hk⟩ := (Trace.upTo_callAt _).mp hk
    exact ⟨k, Or.inl hk, hkt.trans hct⟩
  · obtain ⟨hkt, hk⟩ := (Trace.upTo_callAt _).mp hB
    exact ⟨k, Or.inr ⟨B, hk, hB'⟩, hkt.trans hct⟩

end Consensus.Goldilocks.Simulation

end

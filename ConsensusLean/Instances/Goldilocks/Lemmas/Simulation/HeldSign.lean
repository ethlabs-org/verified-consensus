module
public import ConsensusLean.Lemmas.Model.Accepted
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Tick
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.ReleaseTick
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.SignBridge

public section

/-! # Goldilocks Simulation: a signing the schedule refuses to release is held

The step that puts an attestation into the held queue. The FG update's signing cut signs
`fgSigned` (`fgSigned_of_attest`), and a batch poll with the FG update due at a time the release
schedule refuses holds it (`pollBatch_held`). At the engine, a public tick whose node's tick signs
`a` (an `fg_attest` cut of the tick event) at a time the schedule refuses release leaves `a` in
the node's held queue after the event (`tick_sign_held`). With `held_flush` (`HeldFlush`) this
closes the `hflush` premise from the signing tick.

Every step is proved. -/

namespace Consensus.Goldilocks.Simulation
open AsChainShape

open Blocks Shape Node
open Consensus.Model (pubOf)
open AC (ACParams Vote Payload)

section ShapeSign

variable {binding : VoteBinding} {sp : ACParams}

/-- The FG update step's signing cut signs the attestation `fgSigned` names. -/
theorem fgSigned_of_attest (proposer : Nat → Fin sp.n)
    (dg : Digest (List (FG.Att sp.n)) (Payload sp.n)) (x : Nat)
    (st : State sp binding) {C} {a : FG.Att sp.n}
    (hc : Cut.fg (.attest C (some a)) ∈
      (Node.tickStep proposer dg st.self st.node st.now x .fgUpdate).2) :
    fgSigned st = some a := by
  rw [fgSigned_eq]
  obtain ⟨hC, ha⟩ := (Compose.fgUpdate_attest_mem_iff proposer dg st.self
    st.node st.now x C (some a)).mp hc
  rw [hC, Option.bind_some, ← ha]

/-- A batch poll at a time the schedule refuses release keeps the held queue. -/
private theorem pollBatch_held_keep {release : Fin sp.n → Time → Bool} (st : State sp binding)
    (k : Time) (hr : release st.self st.now = false) {a : FG.Att sp.n} (ha : a ∈ st.held) :
    a ∈ (pollBatch st k release).1.held := by
  rw [pollBatch_held]
  simp [hr, ha]

end ShapeSign

section TickSign

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

/-- The signing cut of a public tick is the attestation that the FG update of the tick's first
trailing poll signs. -/
theorem fgSigned_of_tick_cut (hv : rho.StructuralValid) {i : Nat} {v : V} {s : Time}
    (he : rho.events[i]? = some (.tick v s))
    (hp : (S.params (pubOf E) hn).toParams.IsPublic s) {C} {a : FG.Att (Fintype.card V)}
    (hc : Cut.fg (.attest C (some a)) ∈ (exec (runProposer S rho hn) (digestOf S rho)
      (rho.ownKey v) (stateAt S rho hn v i).node s
      (.tick (encodeTxs (Model.mempool rho.inbox v s)) (S.sign (pubOf E) (rho.ownKey v) s))).2) :
    (shapeOf S hn (beforeTrailing S rho v (rho.stateBefore i v) s)).fgDue = true ∧
      fgSigned (shapeOf S hn (beforeTrailing S rho v (rho.stateBefore i v) s)) = some a := by
  obtain ⟨hs, hnow, -, -⟩ := beforeTrailing_state S rho hn hv v i s
  obtain ⟨hf, hnode, -, -⟩ := beforeTrailing_tick_public S rho hn hv v i s he hp
  obtain ⟨hsg, hc⟩ := attest_of_mem_exec_tick hc
  refine ⟨hf.trans hsg, fgSigned_of_attest (runProposer S rho hn) (digestOf S rho)
    (encodeTxs (Model.mempool rho.inbox v s)) _ (C := C) ?_⟩
  rw [hs, hnow, hnode]
  exact hc

/-- **A signing the schedule refuses to release is held.** A public tick of `v` at `s` whose
node's tick has a signing cut of `a`, at a time the release schedule refuses release, leaves `a`
in `v`'s held queue after the event: the held signing changes only the record, and `a` enters the
pool at its release. -/
theorem tick_sign_held (hv : rho.StructuralValid) {i : Nat} {v : V} {s : Time}
    (he : rho.events[i]? = some (.tick v s))
    (hp : (S.params (pubOf E) hn).toParams.IsPublic s)
    (_hpre : ∀ sl (hs : 0 < sl), (skeleton (pubOf E) S.vote).proposeAt s = [.propose sl hs] →
      rho.ownKey v ∈ rho.sel (.proposer sl) → ∀ par info cs,
      (propose (shapeOf S hn (preNode S rho v (rho.stateBefore i v) s)) sl).2 =
        some (par, info, cs) →
      ∀ o ∈ cs, o ∈ Model.closure (preNode S rho v (rho.stateBefore i v) s).seen)
    {C} {a : FG.Att (Fintype.card V)}
    (hc : Cut.fg (.attest C (some a)) ∈ (exec (runProposer S rho hn) (digestOf S rho)
      (rho.ownKey v) (stateAt S rho hn v i).node s
      (.tick (encodeTxs (Model.mempool rho.inbox v s)) (S.sign (pubOf E) (rho.ownKey v) s))).2)
    (hr : S.release (pubOf E) (rho.ownKey v) s = false) :
    a ∈ (stateAt S rho hn v (i + 1)).held := by
  have hm := List.mem_of_getElem? he
  have hsel := poll_selected S rho hv v
  obtain ⟨hs, hnow, -, -⟩ := beforeTrailing_state S rho hn hv v i s
  obtain ⟨hf, ha⟩ := fgSigned_of_tick_cut S rho hn hv he hp hc
  rw [stateAt_tick S rho hn v he,
    tick_unroll S rho v _ s (hv.in_horizon _ hm).1 (hv.tick_awake v s hm)]
  refine releaseAll_pres S rho hn (fun st => a ∈ st.held)
    (fun st o hs h => (recordOwn_held st o hs).symm ▸ h) _ _ _ ?_
  simp only [dutyStep_poll S rho hn v _ _ hsel]
  refine pollBatch_held_keep _ _ (by rw [pollBatch_self, pollBatch_now, hs, hnow, hr]) ?_
  rw [pollBatch_held, ha]
  simp [hf, hs, hnow, hr]

end TickSign

end Consensus.Goldilocks.Simulation

end

module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTrace
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Projection
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.ClientHistory

public section

namespace Consensus.Goldilocks.Dynasty

open Shape Goldilocks.AsChainShape

section Signing

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

end Signing

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (dynastyFamily S epochOf) E)
  (hn : 1 ≤ Fintype.card V)

/-- Forget registry bookkeeping only. Labels, event addresses, times and awake
intervals remain those of the native execution, not a replay of stock handlers. -/
noncomputable def projectedTrace : RunTrace (goldilocksNode (S.params (Model.pubOf E) hn)) where
  init y := Simulation.project ((Simulation.nativeTrace S epochOf rho hn).init y)
  node := (Simulation.nativeTrace S epochOf rho hn).node
  time := (Simulation.nativeTrace S epochOf rho hn).time
  event := (Simulation.nativeTrace S epochOf rho hn).event
  pos := (Simulation.nativeTrace S epochOf rho hn).pos
  label := (Simulation.nativeTrace S epochOf rho hn).label
  post k := Simulation.project ((Simulation.nativeTrace S epochOf rho hn).post k)
  awake := (Simulation.nativeTrace S epochOf rho hn).awake
  observationHorizon := (Simulation.nativeTrace S epochOf rho hn).observationHorizon

/-- Projecting FG preserves the native micro-cut trace, including ignored AC cuts. -/
theorem projectedTrace_projFG :
    (projectedTrace S epochOf rho hn).projFG = Simulation.nativeFGTrace S epochOf rho hn := by
  rw [Simulation.nativeFGTrace_eq]
  simp only [RunTrace.projFG, projectedTrace, Simulation.project_eq,
    Simulation.nativeTrace_observationHorizon_eq]
  congr 1
  funext k
  cases (Simulation.nativeTrace S epochOf rho hn).label k with
  | none => rfl
  | some c => cases c <;> rfl

theorem projectedTrace_node (k : Nat) :
    (projectedTrace S epochOf rho hn).node k = (Simulation.nativeTrace S epochOf rho
        hn).node k := by rfl

theorem projectedTrace_pos (k : Nat) :
    (projectedTrace S epochOf rho hn).pos k = (Simulation.nativeTrace S epochOf rho
        hn).pos k := by rfl

theorem projectedTrace_label (k : Nat) :
    (projectedTrace S epochOf rho hn).label k = (Simulation.nativeTrace S epochOf rho
        hn).label k := by rfl

theorem projectedTrace_post (k : Nat) :
    (projectedTrace S epochOf rho hn).post k =
      Simulation.project ((Simulation.nativeTrace S epochOf rho hn).post k) := by rfl

theorem projectedTrace_state (y : Fin (Fintype.card V)) (k : Nat) :
    (projectedTrace S epochOf rho hn).state y k =
      Simulation.project ((Simulation.nativeTrace S epochOf rho hn).state y k) := by
  classical
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Trace.state, Trace.state]
    rw [projectedTrace_node, projectedTrace_label, projectedTrace_post]
    split <;> simp_all

theorem projectedTrace_callAt (y : Fin (Fintype.card V)) (k : Nat)
    (c : Cut (goldilocksNode (S.params (Model.pubOf E) hn))) :
    (projectedTrace S epochOf rho hn).CallAt y k c ↔
      (Simulation.nativeTrace S epochOf rho hn).CallAt y k c := by rfl

theorem projectedTrace_time (k : Nat) :
    (projectedTrace S epochOf rho hn).time k = (Simulation.nativeTrace S epochOf rho
        hn).time k := by rfl

theorem projectedTrace_awake (y : Fin (Fintype.card V)) (t : Time) :
    (projectedTrace S epochOf rho hn).awake y t ↔ (Simulation.nativeTrace S epochOf rho
        hn).awake y t := by
  rfl

theorem projectedTrace_ac_state (y : Fin (Fintype.card V)) (k : Nat) :
    ((projectedTrace S epochOf rho hn).state y k).ac =
      (Simulation.nativeACTrace S epochOf rho hn).state y k := by
  rw [projectedTrace_state, Simulation.project_eq, Simulation.nativeACTrace_state]

theorem projectedTrace_state_boundary (i : Nat) (y : Fin (Fintype.card V)) :
    (projectedTrace S epochOf rho hn).state y (Simulation.nativeCutMap S epochOf rho hn i) =
      Simulation.project (Simulation.stateAt S epochOf rho hn (rho.key y) i).node := by
  rw [projectedTrace_state, Simulation.nativeTrace_state_boundary]

theorem projectedTrace_projAC_callAt (y : Fin (Fintype.card V)) (k : Nat)
    (l : ACLabel (goldilocksNode (S.params (Model.pubOf E) hn))) :
    (projectedTrace S epochOf rho hn).projAC.CallAt y k l ↔
      (Simulation.nativeACTrace S epochOf rho hn).CallAt y k l := by
  rw [Simulation.nativeACTrace_callAt]
  simp only [Trace.CallAt, RunTrace.projAC, projectedTrace]
  cases h : (Simulation.nativeTrace S epochOf rho hn).label k with
  | none => simp
  | some c => cases c <;> simp [RunTrace.acLabel]

/-- The stock AC projection is the actual native AC history, not a second run. -/
theorem projectedTrace_projAC :
    (projectedTrace S epochOf rho hn).projAC = Simulation.nativeACTrace S epochOf rho hn := by
  suffices h :
      (projectedTrace S epochOf rho hn).projAC.init = (Simulation.nativeACTrace S epochOf rho
          hn).init ∧
      (projectedTrace S epochOf rho hn).projAC.node = (Simulation.nativeACTrace S epochOf rho
          hn).node ∧
      (projectedTrace S epochOf rho hn).projAC.time = (Simulation.nativeACTrace S epochOf rho
          hn).time ∧
      (projectedTrace S epochOf rho hn).projAC.event = (Simulation.nativeACTrace S epochOf rho
          hn).event ∧
      (projectedTrace S epochOf rho hn).projAC.pos = (Simulation.nativeACTrace S epochOf rho
          hn).pos ∧
      (projectedTrace S epochOf rho hn).projAC.label = (Simulation.nativeACTrace S epochOf rho
          hn).label ∧
      (projectedTrace S epochOf rho hn).projAC.post = (Simulation.nativeACTrace S epochOf rho
          hn).post ∧
      (projectedTrace S epochOf rho hn).projAC.awake = (Simulation.nativeACTrace S epochOf rho
          hn).awake ∧
      (projectedTrace S epochOf rho hn).projAC.observationHorizon =
        (Simulation.nativeACTrace S epochOf rho hn).observationHorizon by
    generalize (projectedTrace S epochOf rho hn).projAC = a at h ⊢
    generalize Simulation.nativeACTrace S epochOf rho hn = b at h ⊢
    cases a
    cases b
    simp_all only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext y
    simp only [RunTrace.projAC, projectedTrace, Simulation.project_eq,
      Simulation.nativeACTrace_init_eq]
  · funext k
    exact (Simulation.nativeACTrace_node_eq S epochOf rho hn k).symm
  · funext k
    exact (Simulation.nativeACTrace_time_eq S epochOf rho hn k).symm
  · funext k
    exact (Simulation.nativeACTrace_event_eq S epochOf rho hn k).symm
  · funext k
    exact (Simulation.nativeACTrace_pos_eq S epochOf rho hn k).symm
  · funext k
    rw [Simulation.nativeACTrace_label_eq]
    simp only [RunTrace.projAC, projectedTrace]
    cases (Simulation.nativeTrace S epochOf rho hn).label k with
    | none => rfl
    | some c => cases c <;> rfl
  · funext k
    simp only [RunTrace.projAC, projectedTrace, Simulation.project_eq,
      Simulation.nativeACTrace_post_eq]
  · funext y t
    exact propext (Simulation.nativeACTrace_awake_iff S epochOf rho hn y t).symm
  · exact (Simulation.nativeTrace_observationHorizon_eq S epochOf rho hn).trans
      (Simulation.nativeACTrace_observationHorizon_eq S epochOf rho hn).symm

end Consensus.Goldilocks.Dynasty
end

module
public import ConsensusLeanTest.Model.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
@[expose] public section

/-! # Key exposure at the arrival boundary

An unreleased signature is a forgery before compromise and none from the compromise on. Nodes
discard it if its key is not selected for the role, whenever it arrives, and then it is no forgery
either. All of this holds inside a wrapper too.
-/

namespace Consensus.Shape.Tests.Model.Growth
open Consensus.Model

/-- Key one is exposed at one; key zero remains honest. -/
def faults (t : Time) : Finset (Fin 2) := if 1 ≤ t then {1} else ∅

theorem faults_mono : Monotone faults := by
  intro a b hab
  unfold faults
  split_ifs with ha hb
  · exact Finset.Subset.refl _
  · exact False.elim (hb (ha.trans hab))
  · exact Finset.empty_subset _
  · exact Finset.Subset.refl _

/-- An adversarial object signed in a selected or unselected role. -/
def forged (role : Bool) : (protoOf family env).Object :=
  .mk (.signed 1 role) (.data ()) []

/-- An unsigned wrapper tests nested signatures under the same arrival-time rule. -/
def payload (nested role : Bool) : (protoOf family env).Object :=
  if nested then .mk .none (.data ()) [forged role] else forged role

def arrival (t : Time) (nested role : Bool) : Run family env :=
  Run.mk faults faults_mono 2 [.deliver 0 (payload nested role) t] (pkiFin 2) sel
    (fun _ _ => []) (fun _ _ => []) (fun _ => 0) (fun _ _ _ => 0)

/-- At key exposure, no earlier honest release is required, even for a nested signature. -/
theorem arrival_at_compromise_unforgeable (nested role : Bool) :
    (arrival 1 nested role).Unforgeable := by
  rw [Run.unforgeable_iff]
  intro i w o t he o' hc u hs hu
  have hm := ((arrival 1 nested role).mem_events.mp (List.mem_of_getElem? he)).1
  have hi : i < 1 := (List.getElem?_eq_some_iff.mp he).1.trans_le (List.length_filter_le _ _)
  obtain rfl : i = 0 := by omega
  have he' : w = 0 ∧ o = payload nested role ∧ t = 1 := by
    simpa [arrival] using hm
  rcases he' with ⟨rfl, rfl, rfl⟩
  cases nested <;>
    simp [payload, forged, Obj.Contains, Obj.parts, Obj.parts.partsList] at hc <;>
    rcases hc with rfl | hc
  all_goals simp_all [Run.signerOf, payload, forged, Obj.signer?, Obj.auth, pkiFin,
    arrival, faults]
  all_goals
    apply hu
    apply Fin.ext
    simpa using (congrArg Fin.val hs).symm

/-- Before exposure the very same unreleased signature is a forgery, of key one and by that time. -/
theorem arrival_before_compromise_forged (nested : Bool) :
    (arrival 0 nested false).Forged 1 0 ∧ ¬ (arrival 0 nested false).ExecutionValid := by
  have key : (arrival 0 nested false).Forged 1 0 := ?_
  · exact ⟨key, fun hv => (Run.unforgeable_iff_forged _).mp
      (hv.toStructuralValid.unforgeable_iff.mpr hv.unforged) 1 0 key⟩
  have hc : Obj.Contains (payload nested false) (forged false) := by
    cases nested
    · exact .refl _
    · exact Obj.Contains.step (by simp [payload, Obj.carried]) (.refl _)
  refine ⟨0, 0, _, _, 0, by cases nested <;> rfl, le_rfl, hc, rfl, by simp [arrival, faults], ?_⟩
  rintro ⟨j, _, hj, _⟩
  omega

/-- Exposing key one does not select it for the singleton role owned by key zero: node zero discards
what it signs there, bare or in a wrapper, before and after the exposure. -/
theorem compromised_wrong_role_discarded (nested late : Bool) :
    (arrival (if late then 1 else 0) nested true).events = [] := by
  cases nested <;> cases late <;> decide

/-- In a role it is selected for, the exposed key is heard. -/
theorem compromised_selected_role_accepted (nested : Bool) :
    (arrival 1 nested false).events = (arrival 1 nested false).schedule := by
  cases nested <;> decide

/-- So a discarded arrival is no forgery, although key one is honest and never released it. -/
theorem discarded_not_forged (nested : Bool) : ¬ (arrival 0 nested true).Forgery := by
  rintro ⟨u, i, w, o, o', t, he, -⟩
  have h := compromised_wrong_role_discarded nested false
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  simp [h] at he

/-- A conflicting data bit, signed honestly once and contradicted after exposure. -/
def bitProto (pub : Public) : Protocol pub Unit :=
  { proto pub with
    Body := Bool
    decBody := inferInstance
    init := fun _ _ => ()
    act := fun _ _ => ((), [(false, .data false, [])])
    gossip := fun _ _ => []
    process := fun _ _ _ => ()
    recordOwn := fun _ _ _ => ()
    slow := fun _ => False
    conflicts := fun a b => decide (a.msg ≠ b.msg) }

def bitFamily : ProtocolFamily schema := bitProto

def bitEnv : Env (Fin 2) := ⟨1, by decide, fun _ _ => true⟩

def honestBit : (protoOf bitFamily bitEnv).Object :=
  .mk (.signed 1 false) (.data false) []

def forgedBit : (protoOf bitFamily bitEnv).Object :=
  .mk (.signed 1 false) (.data true) []

/-- Both keys tick before exposure; only key zero acts afterwards and receives the forgery. -/
def growthRun : Run bitFamily bitEnv :=
  Run.mk faults faults_mono 1
    [.tick 0 0, .tick 1 0, .tick 0 1, .deliver 0 forgedBit 1]
    (pkiFin 2) sel (fun _ _ => []) (fun _ _ => []) (fun _ => 0) (fun _ _ _ => 0)

/-- Nodes accept every scheduled object. -/
theorem growthRun_events :
    growthRun.events = [.tick 0 0, .tick 1 0, .tick 0 1, .deliver 0 forgedBit 1] := by decide

theorem growthRun_faultyAt : growthRun.faultyAt = faults := rfl

/-- Non-vacuity at L1: the honest release and the post-exposure forgery share a valid run. -/
theorem growth_run_valid : growthRun.ExecutionValid := by
  have hev : growthRun.events = growthRun.schedule := growthRun_events
  refine Run.StructuralValid.valid_of_unforgeable
    ⟨by decide, ?_, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_
  all_goals try rw [hev]
  · simp [growthRun, Event.keyLe, Event.time, Event.phase]
  · intro e he
    simp only [growthRun, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> decide
  · intro e he
    simp only [growthRun, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> decide
  · intro v t ht hh hv _
    change t ≤ 1 at hh
    fin_cases v <;> interval_cases t <;> simp_all [growthRun, faults]
  · intro v t _; rfl
  · intro v o t _; rfl
  · intro v t he
    simp [growthRun] at he
  · intro v t _ _ _ h
    simp [Wakes, bitEnv] at h
  · intro r
    cases r
    · rfl
    · change ({0} : Finset (Fin 2)).card = min 1 2
      decide
  · rw [Run.unforgeable_iff]
    intro i v o t he q hq u hu hs
    rw [hev] at he
    have hi : i < 4 := (List.getElem?_eq_some_iff.mp he).1
    interval_cases i <;> simp [growthRun] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    have hq' : q = forgedBit := List.mem_singleton.mp hq
    subst q
    change some (1 : Fin 2) = some u at hu
    cases Option.some.inj hu
    exact False.elim (hs (by simp [growthRun, faults]))

/-- The exposed key really released the first bit before compromise. -/
theorem growth_run_honest_release : honestBit ∈ growthRun.releasesAt 1 := by
  decide

/-- Both the honest release and the conflicting forgery occur in honest historical views. -/
theorem growth_run_slashable : growthRun.Slashable growthRun.Observed 1 := by
  refine ⟨honestBit, ?_, forgedBit, ?_, rfl, rfl, by decide⟩
  · exact ⟨1, 2, by decide, by simp [EnvPoint.HonestAt, Run.point, growthRun_events,
      growthRun_faultyAt, faults, Run.cutTime, Event.time], by
        change honestBit ∈ closure (growthRun.stateBefore 2 1).seen
        decide⟩
  · exact ⟨0, 4, by decide, by simp [EnvPoint.HonestAt, Run.point, growthRun_events,
      growthRun_faultyAt, faults, Run.cutTime, Event.time], by
        change forgedBit ∈ closure (growthRun.stateBefore 4 0).seen
        decide⟩

/-- Slashing protection never fires on the run: every honest signing repeats the same bit. -/
theorem growth_run_guardIdle : growthRun.GuardIdle := by
  intro i
  rcases Nat.lt_or_ge i 4 with h | h
  · interval_cases i <;> decide
  · have hn : growthRun.events[i]? = none :=
      List.getElem?_eq_none (by simpa [growthRun_events] using h)
    simp [Run.guardRefusalsAt, hn]

/-- The same key cannot be convicted by the honest evidence collected before exposure. -/
theorem growth_run_nonframing_before :
    ¬ growthRun.Slashable
      {o | ∃ v i, i ≤ growthRun.events.length ∧ growthRun.cutTime i ≤ 0 ∧
        o ∈ growthRun.ViewIdx v i} 1 :=
  growthRun.honestNeverSlashed growth_run_valid growth_run_guardIdle 1 0
    (by simp [growthRun, faults])

/-- Compromise is not a restart: the exposed node's honest history remains in `seen`. -/
theorem compromise_preserves_seen :
    (growthRun.stateBefore 2 1).seen = (growthRun.stateBefore 4 1).seen ∧
      honestBit ∈ (growthRun.stateBefore 4 1).seen := by
  decide

/-- The compromised key's pre-exposure read is covered by ready-reader safety. -/
theorem growth_run_readySafe :
    ((sysOf schema bitFamily (Fin 2)).trace ⟨bitEnv, growthRun⟩).ReadySafe 0 () 0 := by
  constructor
  · intro u v i j _ _ _ _
    change Compatible [] []
    exact Or.inl (List.prefix_refl _)
  · intro v i j _ _ _ _ _
    change ([] : List Tx) <+: []
    exact List.prefix_refl _

/-- Equal-time phases straddle exposure without changing their cut times;
empty and terminal cuts keep the expected reads. -/
theorem growth_run_cut_boundaries :
    growthRun.cutTime 0 = 0 ∧ growthRun.cutTime 2 = 0 ∧
      growthRun.cutTime 3 = 1 ∧ growthRun.cutTime 4 = 1 ∧
      growthRun.point.HonestAt 1 (growthRun.cutTime 2) ∧
      ¬ growthRun.point.HonestAt 1 (growthRun.cutTime 3) ∧
      growthRun.readIdx () 1 0 = [] ∧ growthRun.readIdx () 1 4 = [] := by
  simp [Run.cutTime, Run.point, EnvPoint.HonestAt, growthRun_events, growthRun_faultyAt, faults,
    Event.time]
  exact ⟨rfl, rfl⟩

/-- Truncating before exposure retains the two equal-time honest events. -/
theorem growth_run_prefix_before :
    (growthRun.truncate 0).events = [.tick 0 0, .tick 1 0] ∧
      ((sysOf schema bitFamily (Fin 2)).trace ⟨bitEnv, growthRun.truncate 0⟩).PrefixOf
        ((sysOf schema bitFamily (Fin 2)).trace ⟨bitEnv, growthRun⟩) 0 := by
  exact ⟨by rw [Run.truncate_eq]; decide, (growthRun.truncate_prefix growth_run_valid 0).1⟩

end Consensus.Shape.Tests.Model.Growth
end

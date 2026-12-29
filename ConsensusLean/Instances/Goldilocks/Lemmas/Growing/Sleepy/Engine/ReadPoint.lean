module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Engine.Transport
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.Sleepy
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Schedule
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.State
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Trees
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolAt
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.DeclaredVoteTransfer
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.ConfirmationLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.FastExpiry
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Regimes.Outputs
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Chains
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Cuts
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.EngineSteps

public section

/-! # Engine cuts on the trace

`cutMap_boundary`: the trace cut at an engine cut is a boundary of every node. If it is a call, it
is the first one of its engine event. -/

namespace Consensus.Goldilocks.Obligations.Growing

open AsChainShape Simulation
open Blocks Shape Node
open Consensus.Model (pubOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

/-- The first cut of an event's group is at position `0`. -/
private theorem groupRecs_head_pos {sp : AC.ACParams}
    (proposer : Nat → Fin sp.n) (dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n))
    (self : Fin sp.n) (st : NodeState (goldilocksNode sp)) (t : Time) (id : Nat)
    (e : Event (goldilocksNode sp)) {r : CutRec sp}
    (h : (groupRecs proposer dg self st t id e)[0]? = some r) : r.pos = 0 := by
  simp only [groupRecs_eq, List.getElem?_mapIdx, Option.map_eq_some_iff] at h
  obtain ⟨_, -, rfl⟩ := h
  rfl

/-- The first cut of a delivery is at position `0`. -/
private theorem deliverRecs_head_pos {sp : AC.ACParams}
    {binding : VoteBinding}
    (proposer : Nat → Fin sp.n)
    (dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n))
    (hs : List (Header Info × Nat)) (self : Fin sp.n) (t : Time) (i : Nat) :
    ∀ (os : List (Wire sp.n binding)) (st : NodeState (goldilocksNode sp)) (sub : Nat)
      {r : CutRec sp},
      (deliverRecs proposer dg hs self t i os st sub)[0]? = some r →
      r.pos = 0
  | [], st, sub, r, h => by simp [deliverRecs_nil] at h
  | o :: os, st, sub, r, h => by
    cases he : canonEvent sp hs o with
    | none =>
      rw [deliverRecs_cons_none _ _ _ _ _ _ _ _ _ _ he] at h
      exact deliverRecs_head_pos proposer dg hs self t i os st (sub + 1) h
    | some e =>
      rw [deliverRecs_cons_some _ _ _ _ _ _ _ _ _ _ e he] at h
      by_cases hg : (groupRecs proposer dg self st t (Nat.pair i sub) e).length = 0
      · rw [List.getElem?_append_right (by omega), hg] at h
        exact deliverRecs_head_pos proposer dg hs self t i os _ (sub + 1) h
      · rw [List.getElem?_append_left (by omega)] at h
        exact groupRecs_head_pos proposer dg self st t _ e h

/-- The first cut of a concatenation of runs whose first cuts are at position `0`. -/
private theorem head_pos_append {sp : AC.ACParams}
    {l₁ l₂ : List (CutRec sp)} (h₁ : ∀ r, l₁[0]? = some r → r.pos = 0)
    (h₂ : ∀ r, l₂[0]? = some r → r.pos = 0) {r : CutRec sp}
    (h : (l₁ ++ l₂)[0]? = some r) : r.pos = 0 := by
  cases l₁ with
  | nil => exact h₂ r h
  | cons x xs => exact h₁ r h

/-- The first cut of a run of own admissions is at position `0`. -/
private theorem admitRecs_head_pos {sp : AC.ACParams}
    (proposer : Nat → Fin sp.n) (dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n))
    (self : Fin sp.n) (t : Time) (i : Nat) :
    ∀ (as : List (FG.Att sp.n)) (st : NodeState (goldilocksNode sp)) (sub : Nat)
      {r : CutRec sp}, (admitRecs proposer dg self t i as st sub)[0]? = some r → r.pos = 0
  | [], st, sub, r, h => by simp [admitRecs_nil] at h
  | a :: as, st, sub, r, h => by
    rw [admitRecs_cons] at h
    by_cases hg : (groupRecs proposer dg self st t (Nat.pair i sub) (.attestation a)).length = 0
    · rw [List.getElem?_append_right (by omega), hg] at h
      exact admitRecs_head_pos proposer dg self t i as _ (sub + 1) h
    · rw [List.getElem?_append_left (by omega)] at h
      exact groupRecs_head_pos proposer dg self st t _ _ h

/-- The first cut of an engine event is at position `0`. -/
private theorem eventCuts_head_pos (i : Nat) {r : CutRec (S.params (pubOf E) hn)}
    (h : (eventCuts S rho hn i)[0]? = some r) : r.pos = 0 := by
  rw [eventCuts_eq S rho hn] at h
  split at h
  · split at h
    · exact head_pos_append (fun _ h => groupRecs_head_pos _ _ _ _ _ _ _ h)
        (fun _ h => admitRecs_head_pos _ _ _ _ _ _ _ _ h) h
    · rw [List.nil_append] at h
      exact admitRecs_head_pos _ _ _ _ _ _ _ _ h
  · exact deliverRecs_head_pos _ _ _ _ _ _ _ _ _ h
  · exact groupRecs_head_pos _ _ _ _ _ _ _ h
  · simp at h

/-- The trace cut at engine cut `q` is a boundary of every node: if it is a call, it is the first
cut of its engine event. -/
theorem cutMap_boundary (y : Fin (Fintype.card V)) (q : Nat) :
    Regimes.Boundary (simTraceAt S rho hn) y (cutMap S rho hn q) := by
  rintro ⟨c, hc⟩
  rw [simTraceAt_eq S rho hn] at hc ⊢
  obtain ⟨r, i, ev, hr, _, hlo, hhi, hri, _, _, hpos, _⟩ :=
    simTrace_cut_origin S rho hn (k := cutMap S rho hn q) (by rw [hc.2]; simp)
  have hiq : cutMap S rho hn i = cutMap S rho hn q := by
    rcases Nat.lt_or_ge i q with h | h
    · have := cutMap_mono S rho hn (show i + 1 ≤ q by omega)
      omega
    · exact le_antisymm hlo (cutMap_mono S rho hn h)
  rw [hiq, Nat.sub_self] at hri
  rw [hpos]
  exact eventCuts_head_pos S rho hn i hri

end Consensus.Goldilocks.Obligations.Growing

end

module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.IngestInd

public section

/-! # Retry leaves only blocked items pending

`retry k L` with `k` at least the queue length retries every queued item whose dependency holds,
in queue order, so afterwards every queued item still misses its dependency (`retry_blocked`).
This is the engine step behind block-row step 4: a deferred child is admitted in the event that
supplies its last missing dependency. Stock Goldilocks has no deferral queue: its acceptance has
no payload dependency. -/

namespace Consensus.EpbsGoldilocks.Family

open Wire

variable {ep : EpbsParams} {p : Model.Public}

/-- Every queued item misses its dependency. -/
def PendingBlocked (L : Local ep p) : Prop := ∀ e ∈ L.pending, missingDependency L e.1

theorem pendingBlocked_iff (L : Local ep p) :
    PendingBlocked L ↔ ∀ e ∈ L.pending, missingDependency L e.1 := Iff.rfl

/-- Ingesting an object whose dependency holds does not change the queue. -/
theorem ingest_pending_of_not_missing (L : Local ep p) {o : Object p.n} (ds : List (Item p.n × Nat))
    (h : ¬ missingDependency L o) : (ingest L o ds).pending = L.pending :=
  ingest_ind (Q := fun U => U.pending = L.pending) rfl (fun _ _ hd => absurd hd h) (fun _ _ => rfl)
    (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl)

theorem missingDependency_pending (L : Local ep p) (q) (o : Object p.n) :
    missingDependency {L with pending := q} o ↔ missingDependency L o := by
  unfold missingDependency
  constructor <;> rintro ⟨i, hi, hm⟩ <;> refine ⟨i, hi, ?_⟩ <;> revert hm <;>
    cases L.node.fg.blocks (parentRoot ep.genesisRoot i.parent) <;> exact id

/-- **Retry with enough steps leaves only blocked items pending.** -/
theorem retry_blocked (k : Nat) (L : Local ep p) (hk : L.pending.length ≤ k) :
    PendingBlocked (retry k L) := by
  classical
  induction k generalizing L with
  | zero =>
    intro e he
    have : L.pending = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hk)
    change e ∈ L.pending at he
    rw [this] at he
    cases he
  | succ k ih =>
    rw [retry]
    split
    · rename_i hn
      intro e he
      have := List.find?_eq_none.mp hn e he
      simpa using this
    · rename_i e hfe
      apply ih
      have hmem := List.mem_of_find?_eq_some hfe
      have hnm : ¬ missingDependency L e.1 := by
        simpa using List.find?_some hfe
      let L' : Local ep p := {L with pending := L.pending.erase e}
      have hnm' : ¬ missingDependency L' e.1 := by
        rwa [missingDependency_pending]
      rw [release_pending, ingest_pending_of_not_missing L' e.2 hnm']
      change (L.pending.erase e).length ≤ k
      rw [List.length_erase_of_mem hmem]
      omega

end Consensus.EpbsGoldilocks.Family

end

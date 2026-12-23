module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Schedule
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Truncate

public section

namespace Consensus.EpbsGoldilocks

open Model

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {E : Env V}

private theorem samples_release {p : Public} (L : Family.Local ep p) :
    (Family.release L).node.ac.observations = L.node.ac.observations := by
  simp only [Family.release]
  split <;> rfl

private theorem samples_retry {p : Public} (k : Nat) (L : Family.Local ep p) :
    L.node.ac.observations ⊆ (Family.retry k L).node.ac.observations := by
  classical
  induction k generalizing L with
  | zero => exact List.Subset.refl _
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact List.Subset.refl _
    · rename_i e _
      let U := {L with pending := L.pending.erase e}
      have h := observations_ingest U e.1 e.2
      apply List.Subset.trans _ (ih _)
      rw [samples_release (Family.ingest U e.1 e.2)]
      exact h

private theorem samples_ingest_release {p : Public} (L : Family.Local ep p) (o : Wire.Object p.n)
    (ds) : L.node.ac.observations ⊆
      (Family.release (Family.ingest L o ds)).node.ac.observations := by
  rw [samples_release]
  exact observations_ingest L o ds

set_option backward.isDefEq.respectTransparency false in
theorem samples_recordOwn {p : Public} (L : Family.Local ep p) (o : Wire.Object p.n) (ds) :
    L.node.ac.observations ⊆ (Family.recordOwn L o ds).node.ac.observations := by
  classical
  let L' := Family.noteProposals L [o] ds
  let U := Family.release (Family.ingest L' o ds)
  let R := Family.retry (if L.atTick then 0 else U.pending.length) U
  have h : L.node.ac.observations ⊆ R.node.ac.observations :=
    List.Subset.trans (samples_ingest_release L' o ds) (samples_retry _ U)
  exact h

/-- Locally offered bytes agree with the digest of the bid that advertised them. -/
def OfferedDigest {p : Public} (L : Family.Local ep p) : Prop :=
  ∀ x ∈ L.offered, x.2 = x.1.digest

theorem offered_ingest {p : Public} (L : Family.Local ep p) (o : Wire.Object p.n) (ds) :
    (Family.ingest L o ds).offered = L.offered := by
  unfold Family.ingest
  dsimp only
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split
  next => split <;> rfl
  next => split <;> rfl
  next => rfl
  next =>
    split
    next =>
      split
      · generalize hU : Family.publish _ _ _ = U
        have he : U.offered = L.offered := by rw [← hU]; rfl
        split <;> exact he
      · rfl
    next => rfl

theorem offered_release {p : Public} (L : Family.Local ep p) :
    (Family.release L).offered = L.offered := by
  simp only [Family.release]
  split <;> rfl

private theorem offered_retry {p : Public} (L : Family.Local ep p) (k : Nat) :
    (Family.retry k L).offered = L.offered := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    simp only [Family.retry]
    split
    · rfl
    · rw [ih, offered_release, offered_ingest]

theorem OfferedDigest.recordOwn {p : Public} {L : Family.Local ep p} (h : OfferedDigest L)
    (o : Wire.Object p.n) (ds) : OfferedDigest (Family.recordOwn L o ds) := by
  let R := Family.release (Family.ingest (Family.noteProposals L [o] ds) o ds)
  have hr : (Family.retry (if L.atTick then 0 else R.pending.length) R).offered = L.offered := by
    rw [offered_retry, offered_release, offered_ingest]
    rfl
  have he : (Family.recordOwn L o ds).offered = L.offered := by
    unfold Family.recordOwn
    dsimp only
    exact hr
  intro x hx
  exact h x (he ▸ hx)

/-- Observations, including those recorded on own release, persist through restarts. -/
theorem samples_mono (ρ : Run (epbsFamily ep) E) (v : V) {i j : Nat} (hij : i ≤ j) :
    Reads.samples (Reads.atCut ⟨E, ρ⟩ v i).node.ac ⊆
      Reads.samples (Reads.atCut ⟨E, ρ⟩ v j).node.ac := by
  induction j with
  | zero => exact (Nat.eq_zero_of_le_zero hij) ▸ List.Subset.refl _
  | succ j ih =>
    by_cases h : i ≤ j
    · refine List.Subset.trans (ih h) ?_
      simp only [Reads.samples, Reads.atCut]
      cases he : ρ.events[j]? with
      | none =>
        have hlen := List.getElem?_eq_none_iff.mp he
        have htake : ρ.events.take j = ρ.events.take (j + 1) :=
          (List.take_of_length_le hlen).trans
            (List.take_of_length_le (hlen.trans (Nat.le_succ j))).symm
        exact (congrArg (fun es => (es.foldl ρ.step ρ.initWorld v).st.node.ac.observations)
          htake) ▸
          List.Subset.refl _
      | some e =>
        let Q := fun L : Family.Local ep (pubOf E) =>
          (ρ.stateBefore j v).st.node.ac.observations ⊆ L.node.ac.observations
        rw [ρ.stateBefore_succ he]
        cases e with
        | tick w t =>
          by_cases hw : v = w
          · subst w
            rw [Run.step, Function.update_self]
            exact ρ.tick_invariant Q _ _ _
              (fun L d _ h => List.Subset.trans h (observations_act L d))
              (fun L o ds _ h => List.Subset.trans h (samples_recordOwn L o ds))
              (List.Subset.refl _)
          · rw [Run.step, Function.update_of_ne hw]
        | deliver w o t =>
          by_cases hw : v = w
          · subst w
            rw [Run.step, Function.update_self]
            exact ρ.deliver_invariant Q _ _ _ _
              (fun L d _ h => List.Subset.trans h (observations_act L d))
              (fun L o ds _ h => List.Subset.trans h (samples_recordOwn L o ds))
              (List.Subset.refl _)
          · rw [Run.step, Function.update_of_ne hw]
        | restart w t =>
          by_cases hw : v = w
          · subst w
            rw [Run.step, Function.update_self]; exact List.Subset.refl _
          · rw [Run.step, Function.update_of_ne hw]
    · exact (show i = j + 1 by omega) ▸ List.Subset.refl _

end Consensus.EpbsGoldilocks

end

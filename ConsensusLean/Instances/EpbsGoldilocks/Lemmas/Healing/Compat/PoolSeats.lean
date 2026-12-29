module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Inclusion
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Provenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Lemmas.Model.Credentials
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockMove
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields

/-! # HEAD pool ballots have assigned signers

Every HEAD ballot in an honest-run node's pool, at every cut and at every duty prefix of a tick,
is signed by a seat of its slot's committee: a received ballot by its authentic carrier
(`disclosed_head_assigned`), the node's own by its HEAD permission, which is its seat
(`Family.init`, kept by every call and restart). -/

public section

namespace Consensus.EpbsGoldilocks.Compat

open Goldilocks.AC (ACParams)

section AC

variable {sp : ACParams}

theorem receive_mayHead (A : State sp.n) (t : Time) (m : Message sp.n) :
    (AC.receive sp A t m).mayHead = A.mayHead := by
  cases m <;> simp only [AC.receive] <;> (try split) <;> rfl

theorem optimistic_mayHead (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    (AC.optimistic sp A Φ t).mayHead = A.mayHead := by
  classical
  unfold AC.optimistic AC.record
  dsimp only
  split <;> split_ifs <;> rfl

theorem tryHead_mayHead (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    (AC.tryHead sp A Φ t k).1.mayHead = A.mayHead := by
  unfold AC.tryHead
  dsimp only
  generalize hw : AC.walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  have hU : U.mayHead = A.mayHead := by
    rw [← show (AC.walk sp A Φ t false).1.mayHead = A.mayHead from rfl, hw]
  split
  · rfl
  split
  · rfl
  split
  · exact hU
  rw [optimistic_mayHead, receive_mayHead]
  exact hU

theorem tick_mayHead (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    (AC.tick sp A Φ t k).1.mayHead = A.mayHead := by
  classical
  have hreg : (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)).mayHead =
      A.mayHead := by
    split
    · rfl
    · unfold AC.regular
      dsimp only
      split
      · rfl
      · simp only [AC.record]
        split_ifs <;> rfl
  unfold AC.tick
  dsimp only
  split
  · rfl
  split
  · exact tryHead_mayHead A Φ t k
  split
  · generalize (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U at hreg
    split
    · exact (receive_mayHead _ _ _).trans hreg
    · exact hreg
  · rfl

/-- `tryHead` emits only the node's own HEAD, for a slot it may vote in. -/
theorem tryHead_emits (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    ∀ e ∈ (AC.tryHead sp A Φ t k).2, ∃ a, e.msg = .head a ∧ a.signer = k ∧
      A.mayHead a.slot = true := by
  classical
  intro e he
  unfold AC.tryHead at he
  dsimp only at he
  split at he
  · cases he
  split at he
  · cases he
  split at he
  · cases he
  rename_i hmay
  rw [List.mem_singleton] at he
  subst he
  exact ⟨_, rfl, rfl, by simpa using hmay⟩

end AC

end Consensus.EpbsGoldilocks.Compat

end

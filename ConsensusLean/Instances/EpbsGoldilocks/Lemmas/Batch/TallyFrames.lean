module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine

/-! # The frame of a call's tallies

Each read a call records (optimistic, regular, voter, PTC and proposer tallies) carries the erased
frame the call is given (`tallyFrames_step`), by the writes of a call (`callWrite_step`). A cast's
frame is therefore the erased frame of the voter's store at the call (`Batch.CastStore`). -/

public section

namespace Consensus.EpbsGoldilocks.AC

open Goldilocks.AC (ACParams)

variable {sp : ACParams} {t : Time}

/-- The tallies appended from `A` to `A'` all record `Φ`. -/
def TallyFrames (Φ : Frame sp.n) (A A' : State sp.n) : Prop :=
  ∃ qs, A'.tallies = qs ++ A.tallies ∧ ∀ q ∈ qs, q.frame = Φ

theorem tallyFrames_iff {Φ : Frame sp.n} {A A' : State sp.n} : TallyFrames Φ A A' ↔
    ∃ qs, A'.tallies = qs ++ A.tallies ∧ ∀ q ∈ qs, q.frame = Φ := Iff.rfl

/-- **Every AC call's new tallies record the erased frame it is given.** -/
theorem tallyFrames_step (A : State sp.n) (Ψ : Frame sp.n) (self : Fin sp.n)
    (c : (epbsAC sp).Call) :
    TallyFrames (eraseFrame Ψ) A ((epbsAC sp).step self A Ψ t c).1 := by
  by_cases hc : c = .restart
  · subst hc
    exact ⟨[], rfl, List.forall_mem_nil _⟩
  have hpath := callWrite_step (t := t) A Ψ self c hc
  generalize ((epbsAC sp).step self A Ψ t c).1 = A' at hpath ⊢
  induction hpath with
  | refl => exact ⟨[], rfl, List.forall_mem_nil _⟩
  | @tail B C _ hBC ih =>
  obtain ⟨qs, hqs, hf⟩ := ih
  obtain ⟨qs', hqs', hf'⟩ : ∃ qs', C.tallies = qs' ++ B.tallies ∧ ∀ q ∈ qs', q.frame = _ := by
    cases hBC with
    | other qs' h hr => exact ⟨qs', h, fun q hq => (hr q hq).1⟩
    | walk q h _ _ hf => exact ⟨[q], h, by simpa using hf⟩
    | ptc q h hf => exact ⟨[q], h, by simpa using hf⟩
  exact ⟨qs' ++ qs, by rw [hqs', hqs, List.append_assoc],
    List.forall_mem_append.mpr ⟨hf', hf⟩⟩

end Consensus.EpbsGoldilocks.AC

end

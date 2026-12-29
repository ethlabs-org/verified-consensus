module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FullParentSample
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.ProposalReady

public section

namespace Consensus.EpbsGoldilocks

/-- The target of an emitted HEAD, if FULL, is the walk's result or strictly above the finalized
root's PENDING node, and every FULL node at or below it is ready. -/
private theorem tryHead_full_target (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (k : Fin sp.n) (e : AC.Em sp) (he : e ∈ (AC.tryHead sp A Φ t k).2)
    {a : HeadVote sp.n} (ha : e.msg = .head a) (hf : a.target.status = .full) :
    (a.target = (AC.walk sp A Φ t false).2.1 ∨ Extends Φ ⟨Φ.F.root, .pending⟩ a.target) ∧
      ∀ C ∈ Φ.tree, Extends Φ ⟨C.root, .full⟩ a.target →
        ReadyPayload C A.holds (fun P => ∃ u < sp.ts (sp.slot t) + sp.Δ,
          (⟨P.slot, P.root, P.payload⟩, u) ∈ A.observations) id := by
  classical
  unfold AC.tryHead at he
  dsimp only at he
  split at he
  · cases he
  split at he
  · cases he
  split at he
  · cases he
  obtain rfl := List.mem_singleton.mp he
  obtain rfl := Message.head.inj ha
  dsimp only at hf ⊢
  split_ifs at hf ⊢ with hr
  · exact ⟨.inl rfl, hr⟩
  · rcases hd : Confirmation.deepest Φ _ with _ | x
    · rw [hd] at hf
      cases hf
    · obtain ⟨⟨h, -, hr⟩, -⟩ := Confirmation.deepest_spec hd
      exact ⟨.inr h, hr⟩

/-- A HEAD naming a FULL tip requires a verified envelope and a sample,
including when the walk retreats to an eligible ancestor. For a reflexive FULL vote
the wire presentation must also have preserved the chosen status. -/
theorem tryHead_full_ready (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (k : Fin sp.n) (e : AC.Em sp) (he : e ∈ (AC.tryHead sp A Φ t k).2)
    {a : HeadVote sp.n} (ha : e.msg = .head a) {B : Beacon sp.n} (hB : B ∈ Φ.tree)
    (ht : a.target = ⟨B.root, .full⟩) :
    ReadyPayload B A.holds (fun P => ∃ u < sp.ts (sp.slot t) + sp.Δ,
      (⟨P.slot, P.root, P.payload⟩, u) ∈ A.observations) id := by
  exact (tryHead_full_target sp A Φ t k e he ha (by rw [ht])).2 B hB (ht ▸ .refl)

/-- A HEAD naming a FULL tip carries evidence of a verified binding envelope. -/
theorem tryHead_full_envelope (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (k : Fin sp.n) (e : AC.Em sp) (he : e ∈ (AC.tryHead sp A Φ t k).2)
    {a : HeadVote sp.n} (ha : e.msg = .head a) {B : Beacon sp.n} (hB : B ∈ Φ.tree)
    (ht : a.target = ⟨B.root, .full⟩) : ∃ P, A.holds P ∧ P.Binds B id := by
  obtain ⟨P, hh, hb, _⟩ := tryHead_full_ready sp A Φ t k e he ha hB ht
  exact ⟨P, hh, hb⟩

end Consensus.EpbsGoldilocks

end

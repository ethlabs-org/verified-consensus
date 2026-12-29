module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Basic
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Views
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Chain

public section

/-! # Goldilocks: the confirmation of a slot is a block with a strict majority of its slot

`getConfirmation_eq_of_majority`: in a well-formed frame, a slot-`s` block `P` above `Σ.F` whose
confirmation score is a strict majority of the slot's voters is the result of the update of slot
`s`. Every block with a strict majority is on one chain with it (A0.3), and no block strictly
above it has a supporter among the slot-`s` votes resolved by the cutoff. It reads one AC state
and one frame; the majority is its users'. -/

namespace Consensus.Goldilocks.Compose

open AC (ACParams)

variable {sp : ACParams} {FGP : Type}

/-- A block in a well-formed frame with a strict majority is an ancestor of the confirmation;
the confirmation also has a strict majority. -/
theorem getConfirmation_extends_of_majority {A : AC.ACState sp.n} {Φ : AC.Frm sp.n FGP}
    (hΦ : FrameOK Φ) {P : AC.Blk sp.n FGP} {s : Nat} (hPt : P ∈ Φ.tree)
    (hFP : Φ.Anc Φ.F P)
    (hmaj : (AC.voters {v | v ∈ A.pool s}).ncard < 2 * AC.confirmationScore sp A Φ s P) :
    ∃ D, AC.getConfirmation sp A Φ s = some D ∧ Φ.Anc P D ∧
      (AC.voters {v | v ∈ A.pool s}).ncard < 2 * AC.confirmationScore sp A Φ s D := by
  set S := {B | B ∈ Φ.tree ∧ Φ.Anc Φ.F B ∧
    (AC.voters {v | v ∈ A.pool s}).ncard < 2 * AC.confirmationScore sp A Φ s B}
  have hS : S ⊆ Φ.tree := fun X hX => hX.1
  set V : AC.View sp.n := ⟨{v | v ∈ A.pool s}, {v | v ∈ A.pool s ∧
    AC.resolutionTime A Φ v < AC.ETime.of (sp.ts s + 2 * sp.Δ)}⟩
  have hcs : ∀ B, AC.confirmationScore sp A Φ s B = (AC.supporters Φ V s B).ncard :=
    fun _ => rfl
  have hsub : V.support ⊆ V.votes := fun _ hv => hv.1
  have hch : ∀ B ∈ S, ∀ C ∈ S, Compatible Φ.tree B C := fun B hB C hC =>
    AC.majority_chain sp _ Φ V s B C hΦ hsub hB.1 hC.1 (hcs B ▸ hB.2.2) (hcs C ▸ hC.2.2)
  obtain ⟨D, hD⟩ := AC.exists_deepest hΦ hS ⟨P, hPt, hFP, hmaj⟩
  exact ⟨D, hD, AC.anc_deepest hΦ hS hch hD P ⟨hPt, hFP, hmaj⟩, (AC.deepest_mem hD).1.2.2⟩

end Consensus.Goldilocks.Compose

end

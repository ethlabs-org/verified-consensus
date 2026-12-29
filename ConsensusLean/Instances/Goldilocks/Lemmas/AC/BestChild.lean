module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Chain
import ConsensusLean.ProtocolBlocks.Lemmas.Frame
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Locks

public section

/-! # Goldilocks AC: a best block exists

A nonempty set of blocks of a well-formed frame's tree has a best block, for any score. -/

namespace Consensus.Goldilocks.AC

variable {FGP : Type} {sp : ACParams}

/-- A nonempty set of blocks of a well-formed frame's tree has a best block for any score. -/
theorem exists_isBest {Φ : Frm sp.n FGP} (hΦ : FrameOK Φ) {S : Set (Blk sp.n FGP)}
    (hS : S ⊆ Φ.tree) (hne : S.Nonempty) (score : Blk sp.n FGP → Nat) :
    ∃ C, IsBest sp score S C := by
  have hfin : S.Finite := hΦ.finite.subset hS
  obtain ⟨D, hD, hmax⟩ := hfin.exists_maximalFor score S hne
  obtain ⟨D', ⟨hD'S, hD'd⟩, hmin⟩ :=
    (hfin.subset (Set.sep_subset S fun C => score C = score D)).exists_minimalFor
      Block.root _ ⟨D, hD, rfl⟩
  refine ⟨D', hD'S, fun C hC hne => ?_⟩
  rcases lt_or_ge (score C) (score D') with h | h
  · exact Or.inl h
  have hCd : score C = score D' := le_antisymm (hD'd ▸ hmax hC (hD'd ▸ h)) h
  refine Or.inr ⟨hCd, lt_of_le_of_ne ?_ fun hr => hne (hΦ.coherent.1 (hS hC) (hS hD'S) hr.symm)⟩
  exact le_of_not_gt fun hlt => (hmin ⟨hC, hCd.trans hD'd⟩ hlt.le).not_gt hlt

end Consensus.Goldilocks.AC

end

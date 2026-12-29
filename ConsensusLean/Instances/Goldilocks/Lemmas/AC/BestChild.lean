module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Chain
import ConsensusLean.ProtocolBlocks.Lemmas.Frame
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Locks

public section

/-! # Goldilocks AC: the best child carries over to another view

For two frames `Φp`, `Φy` with views `Vp`, `Vy` at times `tp`, `ty`, the best eligible child `C`
of a block `X` in a walked tree `Tp` of `Φp` is also the best eligible child of `X` in a walked
tree `Ty` of `Φy`, when `X` is a viable head of `Φp` (so a child of `X` is eligible there only by
its slot or by a strict majority), `C` is not of `Φp`'s current slot (so it is eligible by its
majority), the two views have the same voters and the same scores on the blocks of both trees,
`C ∈ Ty`, and every child of `X` in `Ty` is in `Tp` (`isBest_transfer`). Only the winner is
compared: a competitor eligible in `Φy` but not in `Φp` has no majority, so its score is below
`C`'s. When `X` is a viable head of neither frame, every child of `X` is eligible in both, and
the same holds with the same scores (`isBest_transfer_low`). The anchor of a
well-formed frame extends `F` (`fcRoot_anc_getAnchor`), and a nonempty set of tree blocks
has a best block (`exists_isBest`). -/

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

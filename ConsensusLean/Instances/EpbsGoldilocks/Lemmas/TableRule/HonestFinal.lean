module
public import ConsensusLean.Instances.EpbsGoldilocks.TableHost
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.AnchorWindow
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Requests
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Liveness
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Held
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Recent blocks of honest proposers are finalized, for ePBS

`HonestFinal`, which `requested` needs for ePBS, from `AnchorWindow`. -/

namespace Consensus.EpbsGoldilocks
open Model Blocks Goldilocks Goldilocks.TableRule

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **`HonestFinal` for ePBS**, from the final window and the leaders of the final pattern. -/
theorem epbs_honestFinal {E : Env V} (rho : Model.Run (epbsFamily ep) E) (hn : 1 ≤ (pubOf E).n)
    {X : ℕ+} {g : Time}
    (led : LedOn (epbsLeaders ep) (epbsAdvert ep) rho .final X (readyFrom (epbsAdvert ep) rho g)
      rho.horizon)
    (fin : AnchorWindow (ep := ep) ⟨E, rho⟩ g X) :
    HonestFinal (epbsAdvert ep) (epbsHost ep (pubOf E) hn) rho X g := by
  refine honestFinal_iff.mpr fun q t' hq hle hh v hv => ?_
  let r : (epbsSystem ep V).Run := ⟨E, rho⟩
  have hΔ := E.ΔAC_pos
  obtain ⟨h0, s, hslot, hgt, hlast, hgood⟩ := anchor_slot rho led hq (hle.trans hh)
  obtain ⟨i, B, -, -, ⟨hB, -⟩, hBs, -, -, -, hrB, -, hread⟩ :=
    anchorWindow_iff.1 fin s hslot (hq.trans_lt hgt) ((hlast.trans hle).trans hh) hgood
  have ht0 : 0 ≤ t' := (h0.trans (le_add_of_nonneg_right
    (mul_nonneg (Int.natCast_nonneg _) hΔ.le))).trans hle
  obtain ⟨status, hm⟩ := hread t' (hlast.trans hle) hh v ⟨ht0, hh, hv⟩
  obtain ⟨C, hC, he, ha⟩ := onChain_held hm
  obtain ⟨hr, -, -, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut (ep := ep) r v
    ((reads rho).endCut t'))
  have hpos : 0 < B.slot := hBs ▸ hslot
  have hCs : C.slot = B.slot := congrArg (·.slot) he
  have hCi : C.input = B.input := congrArg (·.input) he
  obtain ⟨A, -, -, hch⟩ := held_snoc hr hC (by
    intro h
    have h : C.slot = 0 := congrArg (·.slot) h
    omega)
  refine ⟨C.fgView, (held_anc_prefix hr ha).subset (by rw [hch]; simp), B.proposer,
    slotStart r s, hgt, ?_, hrB.2.2, ?_⟩
  · exact hrB.2.1
  · change Blocks.decodeTxs C.input = _
    rw [hCi, proposed_input hB hpos, proposed_time hB, hBs]
    rfl

end Consensus.EpbsGoldilocks

end

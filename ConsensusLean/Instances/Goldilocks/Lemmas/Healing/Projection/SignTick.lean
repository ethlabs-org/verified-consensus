module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Projection.Run
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.HandlerCuts
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The `ac_to_fg` cut of a signing tick

A tick that runs the FG update (`fgDue = true`) executes an `ac_to_fg` call at its own time, after
its AC tick and its proposal cuts (`toFG_call_of_signing_tick`). -/

namespace Consensus.Goldilocks.Healing

open Node

variable {P : Params} {A : NodeAC P} {dg : Digest (List (FG.Att P.n)) A.Payload}
  {tr : RunTrace A} {proposer : Nat → Fin P.n}

/-- A signing tick executes an `ac_to_fg` call at its own time (its proposal cuts may come
first). -/
theorem toFG_call_of_signing_tick {y : Fin P.n} {j : Nat} {t : Time} {x : Nat}
    (hg : tr.GroupAt proposer dg y j t (.tick x true)) :
    ∃ k ell, tr.projAC.CallAt y (j + k) ell ∧ ell.call = .toFG ∧ tr.time (j + k) = t := by
  obtain ⟨ell₀, pc, uc, _, hcuts, _, huc⟩ :=
    @Compose.tick_order P A proposer dg y (tr.state y j) t x true
  simp only [↓reduceIte] at huc
  obtain ⟨ell, hcall, huc⟩ := huc
  have hmem : Cut.ac ell ∈ (exec proposer dg y (tr.state y j) t (.tick x true)).2 := by
    simp only [exec]
    rw [hcuts]
    rcases huc with h | ⟨C, h⟩ | ⟨C, att, h⟩ <;> simp [h]
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hmem
  obtain ⟨hc, ht⟩ := Compose.group_cut hg hk
  exact ⟨k, ell, Compose.projAC_callAt.2 hc, hcall, ht⟩

end Consensus.Goldilocks.Healing

end

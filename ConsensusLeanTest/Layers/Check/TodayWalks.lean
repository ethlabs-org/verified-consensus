module
public import ConsensusLeanTest.Layers.Combined.TodayWalks

public section

/-! # What messages give for the steps of nodes

Not part of the design and not measured. -/

set_option linter.style.longLine false

namespace Consensus.Layers.TodayWalks
open Chain TodaySteps

theorem closeByMessages : CloseByMessages := by
  intro V B σ high r s up h sp v hv w hw t h1 h2
  have a1 := h.settled v s hv.2
  have a2 := h.grows v (4 * s) (4 * s + 2) (by omega)
  have a3 : high v (4 * s + 2) ≤ high w (4 * s + 3) := (sp 2 le_rfl (by omega) v (up 2 6 (by omega) hv.1) w (up 3 5 (by omega) hw)).1
  have a4 := h.grows w (4 * s + 3) t h1
  have a5 := (h.near w s t).2
  have b1 := h.later w s t (4 * s + 5) h2
  have b2 := (h.near w s (4 * s + 5)).1
  have b3 : high w (4 * s + 5) ≤ high v (4 * s + 6) := (sp 5 (by omega) le_rfl w hw v hv.1).1
  have b4 := (h.near v s (4 * s + 6)).2
  constructor <;> omega

theorem oneOfTwo : OneOfTwo := by
  intro V B σ high r s up sp p hp v hv h
  have a1 : σ.step v s (4 * s + 3) ≤ σ.step p s (4 * s + 4) := (sp 3 (by omega) (by omega) v (up 3 5 (by omega) hv) p hp).2
  have a2 : σ.step p s (4 * s + 4) ≤ σ.step v s (4 * s + 5) := (sp 4 (by omega) (by omega) p hp v hv).2
  omega

end Consensus.Layers.TodayWalks
end

module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs

public section

/-! # The higher-report escape

`HigherReportBy`: a node honest at its report and at `c_z` reports, by a horizon, a descendant
of a block at a strictly greater height. -/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams)

variable {sp : ACParams} {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {g : Time}

/-- **The higher-report escape by `T`**: a node honest at its report and at `c_z` reports, by
`T`, a descendant of `P` at a strictly greater height than `P` (in its store at the report). -/
def HigherReportBy (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n)) (g : Time)
    (P : AC.Blk sp.n (List (FG.Att sp.n))) (T : Time) : Prop :=
  ∃ x q e C, x ∈ H (max (cutZ sp.toParams g) (tr.time q)) ∧ AC.ToFGAt tr.projAC x q e C ∧
    tr.time q ≤ T ∧ Anc (tr.HonestBlocksAt H) P C ∧
    ((tr.state x q).fg.σ P.root).h < ((tr.state x q).fg.σ C.root).h

/-- `HigherReportBy` unfolded. -/
theorem higherReportBy_iff {P : AC.Blk sp.n (List (FG.Att sp.n))} {T : Time} :
    HigherReportBy tr H g P T ↔ ∃ x q e C, x ∈ H (max (cutZ sp.toParams g) (tr.time q)) ∧
      AC.ToFGAt tr.projAC x q e C ∧ tr.time q ≤ T ∧ Anc (tr.HonestBlocksAt H) P C ∧
      ((tr.state x q).fg.σ P.root).h < ((tr.state x q).fg.σ C.root).h :=
  Iff.rfl

/-- The escape persists to later horizons. -/
theorem HigherReportBy.mono {P : AC.Blk sp.n (List (FG.Att sp.n))} {T T' : Time}
    (h : HigherReportBy tr H g P T) (hT : T ≤ T') : HigherReportBy tr H g P T' :=
  let ⟨x, q, e, C, hx, hto, hq, hPC, hh⟩ := h
  ⟨x, q, e, C, hx, hto, hq.trans hT, hPC, hh⟩

end Consensus.Goldilocks.Healing.Growing

end

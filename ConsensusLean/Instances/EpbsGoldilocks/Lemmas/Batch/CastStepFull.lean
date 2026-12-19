module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStep

/-! # The FULL checks of a candidate at a cast

`CastReadyTop`: besides `CastReady`, a cast that walks through `⟨b, FULL⟩` needs `b`'s own FULL
checks: the sample, an early stamp of `⟨b, FULL⟩` (or a current-slot descendant), and the payload
observed before the HEAD deadline (`castBallot_above_full_of_viable`). -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks Goldilocks.AC

/-- `b`'s own FULL checks at the store `st` and the pre-cast state `A` of a cast at time `t`:
`b`'s payload sampled, `⟨b, FULL⟩` stamped before the freeze (or below a current-slot block),
and `b`'s payload observed before the HEAD deadline. -/
def CastReadyTop (sp : ACParams) (st : Goldilocks.Store sp.toParams (Header sp.n))
    (A : State sp.n) (t : Time) (b : Beacon sp.n) : Prop :=
  ReadyPayload b A.holds A.sampled id ∧
  (A.targetStamp ⟨b.root, .full⟩ < ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨
    ∃ C ∈ (eraseFrame st.toFrame).tree, C.slot = sp.slot t ∧
      Extends (eraseFrame st.toFrame) ⟨b.root, .full⟩ ⟨C.root, .pending⟩) ∧
  ReadyPayload b A.holds (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ,
    (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id

theorem castReadyTop_iff {sp : ACParams} {st : Goldilocks.Store sp.toParams (Header sp.n)}
    {A : State sp.n} {t : Time} {b : Beacon sp.n} : CastReadyTop sp st A t b ↔
  ReadyPayload b A.holds A.sampled id ∧
  (A.targetStamp ⟨b.root, .full⟩ < ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨
    ∃ C ∈ (eraseFrame st.toFrame).tree, C.slot = sp.slot t ∧
      Extends (eraseFrame st.toFrame) ⟨b.root, .full⟩ ⟨C.root, .pending⟩) ∧
  ReadyPayload b A.holds (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ,
    (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id := Iff.rfl

end Consensus.EpbsGoldilocks

end

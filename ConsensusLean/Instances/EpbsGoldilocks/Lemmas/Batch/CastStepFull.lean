module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStep

/-! # The checks of a candidate's line at a cast

`CastReady`: what the state of a cast must hold for the line of the candidate `⟨b, i⟩` to be walked
and presented. A cast that walks through `⟨b, FULL⟩` also needs `b`'s own FULL checks, which the
same conditions state for `i = FULL`. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks Goldilocks.AC

/-- **The line of `⟨b, i⟩` is ready** at the store `st` and the pre-cast state `A` of a cast at time
`t`: its blocks are stamped before the freeze; each FULL node of the line is sampled, stamped before
the freeze and passes the fresh gate; and its payload is observed before the HEAD deadline. -/
structure CastReady (sp : ACParams) (st : Goldilocks.Store sp.toParams (Header sp.n))
    (A : State sp.n) (t : Time) (b : Beacon sp.n) (i : Status) : Prop where
  line : ∀ B ∈ st.tree, st.Anc st.F B → st.Anc B b →
    A.targetStamp ⟨B.root, .pending⟩ < ETime.of (Goldilocks.AC.freeze sp (sp.slot t))
  full : ∀ B ∈ (eraseFrame st.toFrame).tree,
    Extends (eraseFrame st.toFrame) ⟨B.root, .full⟩ ⟨b.root, i⟩ →
    ReadyPayload B A.holds A.sampled id ∧
      A.targetStamp ⟨B.root, .full⟩ < ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∧
      AC.freshFullReady sp A (eraseFrame st.toFrame) (sp.slot t) ⟨B.root, .full⟩
  deadline : ∀ B ∈ (eraseFrame st.toFrame).tree,
    Extends (eraseFrame st.toFrame) ⟨B.root, .full⟩ ⟨b.root, i⟩ →
    ReadyPayload B A.holds (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ,
      (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id

end Consensus.EpbsGoldilocks

end

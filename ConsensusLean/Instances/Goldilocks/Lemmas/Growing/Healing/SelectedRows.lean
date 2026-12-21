module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.SelectedQuorum
import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingLeaves
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree

public section

/-! # Selected cache certificates and honest row supply

These leaves use the configuration retained by each counted certificate. Run-specific
signing provenance and exact report rows remain inputs; no stock replay is imported.
-/

namespace Consensus.Goldilocks.Healing.Growing

variable {P : Params} {A : NodeAC P} {ι : Type} {K : QuorumFamily ι P.n}
  {tr : RunTrace A} {H : Time → Set (Fin P.n)}

section HistoricalSafety

variable {law : OnBlockLaw P A.Payload} {labels : RunTrace.EventLabels A}
  {proposer : Nat → Fin P.n} {dg : Digest (List (FG.Att P.n)) A.Payload}
  {sg : A.Msg → Fin P.n} {ini : Fin P.n → A.State}
  {ownOrigin : Fin P.n → Nat → A.Blk → Prop}

end HistoricalSafety

end Consensus.Goldilocks.Healing.Growing
end

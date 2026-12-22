module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Lemmas.Model.Candidates

/-! # A proposal carries the envelopes its proposer holds

An honest proposer signs its item together with every authenticated object it has seen
(`Spec/Family.lean`, the `.propose` duty). Every envelope the proposer holds is backed by a
seen object (`Family.SeenFrom`), so the released proposal carries it as a part. This is how
the envelope of every FULL ancestor reaches a receiver of the proposal; stock Goldilocks has no
payload envelope and no such step. -/

public section

namespace Consensus.EpbsGoldilocks

open Model

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- The provenance of a seen object: a part of some released or received object. -/
def SeenOk (r : (epbsSystem ep V).Run) (x : Wire.Object (Fintype.card V)) :
    Prop :=
  ∃ w τ o, (r.2.releases w o τ ∨ r.2.receives w o τ) ∧ x ∈ o.parts

end Consensus.EpbsGoldilocks

end

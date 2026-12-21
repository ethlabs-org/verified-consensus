module
public import ConsensusLean.Lemmas.Model.Canonical.Inject
import all ConsensusLean.Lemmas.Model.Canonical.Inject

public section

/-! # Eager scheduling with release-derived injections

After the wake and tick phases, each awake honest recipient gets the due releases and
the unsigned objects derived from those releases. Nothing is delivered before GST.
Each batch is determined from a finite prefix, not from the finished execution.
-/

namespace Consensus.Model.Run

variable {V : Type} [Fintype V] [DecidableEq V] {O : OutputSchema} {F : ProtocolFamily O}
  {E : Env V} (base : Run F E)

variable (g : Time) (extra : (protoOf F E).Object → List (protoOf F E).Object)

end Consensus.Model.Run

end

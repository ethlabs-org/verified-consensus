module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.HeadsTarget

/-! # The window seed: one unanimous honest proposal near the window start

`EarlySeed r s₀`, the named seed input of the window suppliers: some honest proposal of the window's
first `k` slots has all of its own slot's honest HEADs targeting it. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

end Consensus.EpbsGoldilocks

end

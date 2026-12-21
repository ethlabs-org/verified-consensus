module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.CutBase

public section

/-! # Goldilocks FG store: the steps of G1.10 at the scope of C1.1

Store-local facts used by the growing-fault cut (`Growing/Compose/Cut`): one block of the state
transition (`step_fields`) and compatibility through an ancestor (`compatible_of_anc`). -/

namespace Consensus.Goldilocks.Store

variable {P : Params} {ACP : Type}

section Run

variable {acp₀ : ACP} {H : Set (Fin P.n)} {U : Set (NodeBlock P ACP)} {tr : FGTrace P ACP}

/-! ## The tree of an honest node -/

/-! ## The scope of C1.1 -/

end Run

end Consensus.Goldilocks.Store

end

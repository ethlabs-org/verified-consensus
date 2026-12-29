module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

/-! # Ancestry in a smaller store

Let one store hold the tree of another, both reachable. Between blocks of the smaller store, an
ancestor in the larger store is an ancestor in the smaller one too. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks Model Wire

section Store

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st st' : Goldilocks.Store P ACP}

/-- **Ancestry in a larger store between blocks of a reachable smaller store is ancestry in the
smaller store.** -/
theorem Store.anc_of_sub (hr : st.Reachable acp₀) (hr' : st'.Reachable acp₀)
    (hsub : st.tree ⊆ st'.tree) {X Y : NodeBlock P ACP} (hY : Y ∈ st.tree)
    (h : st'.Anc X Y) : st.Anc X Y := by
  have hcoh := (Store.accepted_tree P ACP acp₀ st' hr').2.1.1
  induction h with
  | refl => exact .refl
  | @tail W Z _ he ih =>
    obtain ⟨hW, -, hp⟩ := he
    obtain ⟨Q, hQ, hQr⟩ := Store.parent_held hr hY hp
    obtain rfl : Q = W := hcoh (hsub hQ) hW hQr
    exact (ih hQ).tail ⟨hQ, hY, hp⟩

end Store

namespace Family

variable {ep : EpbsParams} {p : Public}

variable {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

end Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

end Consensus.EpbsGoldilocks

end

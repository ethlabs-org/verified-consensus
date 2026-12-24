module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay

/-! # The voter of a ballot above the candidate holds the candidate

An honest ballot at or above a node of the candidate names a block that its voter holds after the
cast, so the voter holds the whole line down to the candidate. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The voter of a ballot above a node of `b` holds `b`** at the honest cut after its cast. -/
theorem voter_holds_candidate (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {b : Beacon (Fintype.card V)} (hb : b ∈ HonestBlocks r) {i : Status}
    {c : HeadVote (Fintype.card V)} {j : Nat} (hc : EmittedAt r c j)
    (hbc : RunExtends r ⟨b.root, i⟩ c.target) :
    r.2.point.HonestAt (r.2.key c.signer) (r.2.cutTime (j + 1)) ∧
      b ∈ (Reads.atCut r (r.2.key c.signer) (j + 1)).node.fg.tree := by
  obtain ⟨q, hq, he, hh⟩ := emittedAt_iff.mp hc
  have hx : r.2.point.HonestAt (r.2.key c.signer) (r.2.cutTime (j + 1)) :=
    show r.2.point.HonestAt _ (evtTime r j) from (head_cast_sends hv hq he).2.1 ▸ hh
  obtain ⟨T, hT, hTr⟩ := emitted_target_held hv hq he
  have hTH := store_subset_honestBlocks hv (emittedAt_lt_length hv hc) hx hT
  have hbT := honest_anc_of_runExtends hv hnc hbc hb rfl hTH hTr
  exact ⟨hx, anc_mem_left (store_anc_of_held_anc (heldBlocks_coherent hv hnc)
    (hbT.mono honestBlocks_subset_held) hT) hT⟩

end Consensus.EpbsGoldilocks

end

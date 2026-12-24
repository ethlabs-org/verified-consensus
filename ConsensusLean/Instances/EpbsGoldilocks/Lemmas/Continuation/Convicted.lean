module
public import ConsensusLean.Milestones.Continuation
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.HeldAgree
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Main
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Certificates
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Few convicted validators give agreeing certificates

`certsAgreeWith_of_convictedBelow`: while what two honest nodes have seen convicts fewer than a
third of the validators, the certificates of their stores agree (stock quorum rule). The finality
votes of a store are in the node's view, signed by their validators (`attestation_in_view`). -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks Model FGProjection FGProjection.RunCuts

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **The certificates of two honest stores agree** when fewer than a third is convicted. -/
theorem certsAgreeWith_of_convictedBelow [ep.Stock] (h : ConvictedBelow (1 / 3) r.2) {y z : V}
    {i j : Nat} (hy : HonestCut r y i) (hz : HonestCut r z j) :
    (Reads.atCut r y i).node.fg.CertsAgreeWith (Reads.atCut r z j).node.fg := by
  classical
  have hn : 0 < (pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨y⟩
  refine ProtocolBlocks.certsAgreeWith_of_convicted (reachable_atCut y i) (reachable_atCut z j)
    fun W hW => ?_
  let A := r.2.ViewIdx y i ∪ r.2.ViewIdx z j
  have hsub : W.map r.2.key.toEmbedding ⊆ Consensus.convicted r.2.Slashable A := by
    intro w hw
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨a, ⟨Y, hY, haY⟩, b, ⟨Z, hZ, hbZ⟩, rfl, hab⟩ := hW k hk
    obtain ⟨x, hx, hxs, hxm⟩ := attestation_in_view r.2 hn y i hY haY
    obtain ⟨u, hu, hus, hum⟩ := attestation_in_view r.2 hn z j hZ hbZ
    unfold Consensus.convicted
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, .inl hx, u, .inr hu, hxs, ?_, ?_⟩⟩
    · rw [← hab.1] at hus
      exact hus
    · simp only [protoOf, epbsFamily]
      erw [hxm, hum]
      exact @decide_eq_true _ (FG.instDecidableSlashable a b) hab
  have hcard : W.card ≤ (Consensus.convicted r.2.Slashable A).card :=
    (Finset.card_map _).ge.trans (Finset.card_le_card hsub)
  have hc := h y z i j hy.1 hz.1 hy.2 hz.2
  have hq : ((3 * W.card : Nat) : ℚ) < (Fintype.card V : ℚ) := by
    have : (W.card : ℚ) ≤ ((Consensus.convicted r.2.Slashable A).card : ℚ) := by
      exact_mod_cast hcard
    push_cast
    linarith
  exact_mod_cast hq

end Consensus.EpbsGoldilocks

end

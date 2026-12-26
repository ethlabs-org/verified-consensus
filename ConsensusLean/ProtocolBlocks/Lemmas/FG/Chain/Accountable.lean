module
public import ConsensusLean.ProtocolBlocks.Milestones.Statements.FGSafety
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Certificates
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Transition

public section

/-! # Accountable safety

If two chains finalize conflicting blocks, at least `2q − n` validators have cast a slashable
pair. -/

/-! ## Goldilocks FG: quorum intersection (G1.1)

Two sets of at least `q = ⌈2n/3⌉` validators meet in at least `2q − n ≥ n/3` of them. -/

namespace Consensus.Goldilocks.FG

/-- **G1.1.** -/
theorem quorum_intersection (gp : FGParams) : QuorumIntersection gp := by
  intro S₁ S₂ h₁ h₂
  have hq : gp.q = (2 * gp.n + 2) / 3 := rfl
  have hu : (S₁ ∪ S₂).card ≤ gp.n := card_finset_fin_le _
  have hi := Finset.card_union_add_card_inter S₁ S₂
  exact ⟨by omega, by omega⟩

end Consensus.Goldilocks.FG

/-! ## Goldilocks FG: accountable safety (G1.2, G1.3)

Take the chain with the lower finalized height `j ≥ 1` (neither finalized block is genesis, which
is on both chains). The other chain left height `j`, with an entry that is not the finalized block.
Each certificate has a quorum of signers with attestations on its chain (`Certificates`), and a
common signer of the two has a finality pair `(j, F)` and a height pair `(j, E)`, `E ≠ F`: E1.
Quorum intersection gives `2q − n` of them. -/

namespace Consensus.Goldilocks.FG

variable (gp : FGParams)

/-- **G1.2.** A finalization at `j ≥ 1` on one chain meets the crossing of `j` on a chain
without the finalized block in `2q − n` validators with an E1 pair. -/
theorem FGParams.finalization_meets_crossing [gp.StockRule] {c₁ c₂ : List (FGBlock gp.n)}
    {σ₁ σ₂ : ChainState gp.n} (h₁ : gp.chainState c₁ = some σ₁)
    (h₂ : gp.chainState c₂ = some σ₂) (hF : 1 ≤ σ₁.hF) (hlt : σ₁.hF < σ₂.h)
    (hnot : σ₁.F ∉ gp.roots c₂) :
    ∃ S : Finset (Fin gp.n), 2 * gp.q - gp.n ≤ S.card ∧
      ∀ v ∈ S, ∃ a ∈ gp.chainAtts c₁, ∃ b ∈ gp.chainAtts c₂, a.val = v ∧ slashable a b := by
  obtain ⟨d₁, D₁, S₁, hd₁, hS₁, -⟩ := (gp.certified h₁).final hF
  obtain ⟨d₂, D₂, x, S₂, hd₂, hS₂, hx, -⟩ := (gp.certified h₂).leaves _ hF hlt
  have hq₁ : gp.quorum.On (d₁ ++ [D₁]) S₁ := let ⟨_, _, _, _, h, _⟩ := hS₁; h
  have hq₂ : gp.quorum.On (d₂ ++ [D₂]) S₂ :=
    hS₂.elim (fun ⟨_, _, _, _, h, _⟩ => h) fun ⟨_, _, _, _, h, _⟩ => h
  refine ⟨S₁ ∩ S₂, (quorum_intersection gp S₁ S₂ (gp.on_iff.1 hq₁) (gp.on_iff.1 hq₂)).1,
    fun v hv => ?_⟩
  obtain ⟨a, ha, b, hb, h⟩ :=
    hS₁.slashable_of_leavesBy hS₂ (fun e => hnot (e ▸ hx)) v hv
  exact ⟨a, (hd₁.sublist.flatMap _).subset ha, b, (hd₂.sublist.flatMap _).subset hb, h⟩

/-- **G1.3** (with G1.2 as its core). -/
theorem accountable_safety [gp.StockRule] : AccountableSafety gp := by
  intro c₁ c₂ σ₁ σ₂ h₁ h₂ hn₁ hn₂
  obtain ⟨-, hFj₁, hjh₁, -, hg₁, -⟩ := chain_invariants gp c₁ σ₁ h₁
  obtain ⟨-, hFj₂, hjh₂, -, hg₂, -⟩ := chain_invariants gp c₂ σ₂ h₂
  have hgen : ∀ c, gp.genesis ∈ gp.roots c := fun c => List.mem_cons_self
  have hF₁ : 1 ≤ σ₁.hF := Nat.one_le_iff_ne_zero.2 fun h => hn₁ (hg₁ h ▸ hgen c₂)
  have hF₂ : 1 ≤ σ₂.hF := Nat.one_le_iff_ne_zero.2 fun h => hn₂ (hg₂ h ▸ hgen c₁)
  rcases le_total σ₁.hF σ₂.hF with hle | hle
  · obtain ⟨S, hS, hv⟩ := gp.finalization_meets_crossing h₁ h₂ hF₁ (by omega) hn₁
    exact ⟨S, hS, fun v h => let ⟨a, ha, b, hb, h⟩ := hv v h
      ⟨a, List.mem_append_left _ ha, b, List.mem_append_right _ hb, h⟩⟩
  · obtain ⟨S, hS, hv⟩ := gp.finalization_meets_crossing h₂ h₁ hF₂ (by omega) hn₂
    exact ⟨S, hS, fun v h => let ⟨a, ha, b, hb, h⟩ := hv v h
      ⟨a, List.mem_append_right _ ha, b, List.mem_append_left _ hb, h⟩⟩

end Consensus.Goldilocks.FG

end

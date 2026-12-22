module
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Finality
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Cache

/-! The cache of a reachable store under the held-attestation safety premise: equal cached
`h_j` give equal `Σ.J`, and `Σ.F` is below every block of state height above `h_j`. The Goldilocks
proofs use these declarations directly. -/

public section

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

section

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}

/-- **`Σ.F` below every block of state height `> h_j`** (store-level G1.2). -/
theorem F_anc_of_hj_lt_of_safe {st₁ st₂ : Store P ACP} (hR₁ : st₁.Reachable acp₀)
    (hR₂ : st₂.Reachable acp₀) {U : Set (NodeBlock P ACP)} (hU : Coherent U)
    (hsub₁ : st₁.tree ⊆ U) (hsub₂ : st₂.tree ⊆ U) (hA : st₁.CertsAgreeWith st₂)
    {B : NodeBlock P ACP} (hB : B ∈ st₂.tree) (hlt : st₁.hj < (st₂.σ B.root).h) :
    st₂.Anc st₁.F B := by
  have hcoh : Coherent st₁.tree := hU.mono hsub₁
  have hg := genesis_mem hR₁
  obtain ⟨hFm, -, hFJ, -, -, -, ⟨Bf, hBf, hBfF⟩⟩ :=
    Goldilocks.Store.cache_invariants _ _ _ _ hR₁
  have hgF : st₁.Anc (P.genesisBlock acp₀) st₁.F :=
    (Goldilocks.Store.accepted_tree _ _ _ _ hR₁).2.2.2 _ hFm
  have hgen : st₁.F.root = P.genesisRoot → st₂.Anc st₁.F B := fun he => by
    rw [hcoh.1 hFm hg he]
    exact (Goldilocks.Store.accepted_tree _ _ _ _ hR₂).2.2.2 B hB
  rcases fin_pair_self_entry hR₁ hBf with ⟨he, -⟩ | ⟨W, hW, hWr, hWh, -⟩
  · exact hgen (hBfF.symm.trans he)
  obtain rfl : W = st₁.F := hcoh.1 hW hFm (hWr.trans hBfF)
  rcases J_self_entry hR₁ with ⟨hEg, -⟩ | ⟨hEh, -⟩
  · rw [hEg] at hFJ
    exact hgen (congrArg Block.root (Anc.antisymm hcoh hFJ hgF))
  have h₁ := Goldilocks.Healing.h_le_of_store_anc hR₁ hFJ
  exact finalized_anc_of_safe hR₁ hR₂ hU hsub₁ hsub₂ hA hBf hFm
    hBfF.symm hB (by omega)

end


end Consensus.ProtocolBlocks

end

module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Common.Tree
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Certificates
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers
public import ConsensusLean.Instances.Goldilocks.Spec.Node.State
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Certificates
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants

public section

/-! # The stored finalized block

Stores with equal justified heights have the same justification, and the finalized block lies
strictly below the block that finalized it. -/

/-! The cache of a reachable store under the held-attestation safety premise: equal cached
`h_j` give equal `Σ.J`, and `Σ.F` is below every block of state height above `h_j`. The Goldilocks
proofs use these declarations directly. -/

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

/-! ## FG store: the finalized block is strictly below its finalizer

In a reachable store, `Σ.F` other than genesis is finalized by the state of a strict descendant in
the tree (`F_lt_finalizer`). `Σ.F = Σ.J` itself is possible away from genesis: a chain state can
finalize its latest justified pair, and `update_finality` then moves `Σ.F` onto `Σ.J`. -/

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

section

open Consensus.Goldilocks.Store

/-- **The finalizer of `Σ.F` strictly extends it**, for any quorum rule: the finalized block has the
height that its finalizer finalizes, which is below the finalizer's own height. -/
theorem F_lt_finalizer {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}
    {st : Store P ACP}
    (hr : st.Reachable acp₀) (hF : st.F ≠ P.genesisBlock acp₀) :
    ∃ B ∈ st.tree, (st.σ B.root).F = st.F.root ∧ st.Anc st.F B ∧ st.F ≠ B := by
  obtain ⟨hFt, -, -, -, -, -, W, hW, hWF⟩ := cache_invariants P ACP acp₀ st hr
  obtain ⟨-, ⟨hinj, -⟩, hg, -⟩ := accepted_tree P ACP acp₀ st hr
  obtain ⟨X, hX, hXr, hXW⟩ := (entry_state_of_source P ACP acp₀ st hr W hW).2.1
  obtain rfl := hinj hX hFt (hXr.trans hWF)
  refine ⟨W, hW, hWF, hXW, ?_⟩
  rintro rfl
  rcases fin_pair_self_entry hr hW with ⟨h0, -⟩ | ⟨E, hE, hEr, hEh, -⟩
  · exact hF (hinj hW hg (hWF.symm.trans h0))
  · obtain rfl := hinj hE hW (hEr.trans hWF)
    obtain ⟨-, h1, h2, -⟩ :=
      FG.chain_invariants P.fg _ _ (chain_state_of_chain P ACP acp₀ st hr _ hW).choose_spec.2.2.2
    omega

end

end Consensus.ProtocolBlocks

/-! ## How far the frame key of one node lags behind another

The key is `2·h_max + [h_max = h_j + 1]`. If one store holds the blocks that carry the maximal
height and the justification of an earlier one, its key is at least as large (`key_le_of_relay`). -/

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

section

variable {P : Goldilocks.Params} {A : NodeAC P}

private theorem mem_of_anc {st : Store P A.Payload} {X Y : NodeBlock P A.Payload}
    (h : st.Anc X Y) (hY : Y ∈ st.tree) : X ∈ st.tree := by
  induction h with
  | refl => exact hY
  | tail _ hp ih => exact ih hp.1

open Classical in
/-- **The key lag of a relay**, for the milestone key `2·h_max + [h_max = h_j + 1]`
(`Generic.frameKey`): only the maximum-height and `J` carriers are needed. -/
theorem key_le_of_relay {acp₀ : A.Payload} {stx stz : Store P A.Payload}
    (hRx : stx.Reachable acp₀) (hRz : stz.Reachable acp₀)
    {U : Set (NodeBlock P A.Payload)} (hU : Coherent U)
    (hsubx : stx.tree ⊆ U) (hsubz : stz.tree ⊆ U)
    (hagree : stz.CertsAgreeWith stx)
    (hancz : ∀ A C, Anc U A C → C ∈ stz.tree → stz.Anc A C)
    (hheld : ∀ B ∈ stx.tree, stz.hmax ≤ (stx.σ B.root).h → B ∈ stz.tree) :
    2 * stx.hmax + (if stx.hmax = stx.hj + 1 then 1 else 0) ≤
      2 * stz.hmax + (if stz.hmax = stz.hj + 1 then 1 else 0) := by
  classical
  obtain ⟨-, hJx, -, ⟨Bj, hBj, hBjJ, hBjhj⟩, -, ⟨Bh, hBh, hBhh⟩, -⟩ :=
    Store.cache_invariants _ _ _ _ hRx
  obtain ⟨-, -, -, -, hgez, -, -⟩ := Store.cache_invariants _ _ _ _ hRz
  by_cases hlt : stx.hmax < stz.hmax
  · split_ifs <;> omega
  have hσ : ∀ {B : NodeBlock P A.Payload}, B ∈ stz.tree → B ∈ stx.tree →
      stz.σ B.root = stx.σ B.root :=
    fun hBz hBx => σ_eq_of_mem hRz hRx hU.1 hsubz hsubx hBz hBx
  have hBhz := hheld Bh hBh (by omega)
  have heq : stz.hmax = stx.hmax := by
    have := hgez Bh hBhz
    rw [hσ hBhz hBh] at this
    omega
  have hjz := hj_lt_hmax_of_reachable hRz
  have htop : stx.hmax = stx.hj + 1 → stz.hmax = stz.hj + 1 := by
    intro htx
    have hBjh := hj_lt_h hRx hBj
    have hBjz := hheld Bj hBj (by omega)
    obtain ⟨E, hE, hEr, hEB, hentry⟩ := Goldilocks.Store.J_entry_hj P A.Payload hRx hBj
    obtain rfl : E = stx.J := hU.1 (hsubx hE) (hsubx hJx) (hEr.trans hBjJ)
    have hJz : stx.J ∈ stz.tree := mem_of_anc (hancz _ _ (hEB.mono hsubx) hBjz) hBjz
    by_contra hn
    have hJh : stz.hj < (stx.σ stx.J.root).h := by
      rcases hentry with ⟨-, hzero⟩ | ⟨hh, -⟩ <;> omega
    have hFJ := hancz _ _ 
      ((F_anc_of_hj_lt_of_safe hRz hRx hU hsubz hsubx hagree hJx hJh).mono hsubx) hJz
    have hσj := hσ hBjz hBj
    have := (jMax_iff _).mp (jMax_of_reachable hRz) Bj hBjz _ hJz (by rw [hσj, hBjJ]) hFJ
    rw [hσj] at this
    omega
  split_ifs <;> omega

end

end Consensus.ProtocolBlocks

end

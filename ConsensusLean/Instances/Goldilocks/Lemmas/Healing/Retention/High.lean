module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Defs
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Goldilocks Healing, HR.4: high blocks are accepted after the cut

A block whose state height is `≥ H_z + 1` is not held by an honest node
at a cut at or before `c_z` (`cutZ_lt_of_high`: the state before the first cut after `c_z` has
`Σ.h_max ≤ H_z`); every honest block above a high origin is high (`high_of_anc`), so its
acceptances are after `c_z`. With the store facts these need: heights do not decrease along
ancestry (`h_le_of_store_anc`, `Cut/Store`), ancestry below a held block is ancestry in the tree
(`anc_tree_of_anc`), and one state per block across honest stores (`σ_eq_run`). -/

namespace Consensus.Goldilocks.Healing

open AC (ACParams Vote Payload gbar)

variable {sp : ACParams}
  {tr : GoldilocksTrace sp} {K : AC.CommitteeDict sp.n} {H : Set (Fin sp.n)}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {g ΔF a : Time}
  {proposer : Nat → Fin sp.n}

namespace ResetPremisesUpTo

variable {b : Time} (hp : ResetPremisesUpTo tr H K proposer dg g ΔF a b)
include hp

/-- Coherence uses the valid run and collision freedom, not future awake times. -/
theorem honest_coherent : Coherent (tr.HonestBlocks H) :=
  Compose.honest_blocks_coherent hp.run.toLocalRun hp.noColl

/-- Honest held trees are ancestor-closed under finite health. -/
theorem anc_tree_of_anc {y : Fin sp.n} (hy : y ∈ H)
    {k : Nat} {A C : AC.Blk sp.n (List (FG.Att sp.n))} (h : Anc (tr.HonestBlocks H) A C)
    (hC : C ∈ (tr.state y k).fg.tree) : (tr.state y k).fg.Anc A C := by
  have hr := Compose.fg_reachable hp.run.toLocalRun hy k
  induction h with
  | refl => exact .refl
  | tail _ hYC ih =>
    rcases ((Store.accepted_tree _ _ _ _ hr).2.2.2 _ hC).cases_tail with hg | ⟨Z, -, hZ⟩
    · exact absurd hYC.2.2 (by rw [hg]; simp [Params.genesisBlock])
    obtain rfl : Z = _ := hp.honest_coherent.1 ⟨y, hy, k, hZ.1⟩ hYC.1
      (Option.some.inj (hZ.2.2.symm.trans hYC.2.2))
    exact (ih hZ.1).tail hZ

/-- An ancestor of a held block is held. -/
theorem mem_tree_of_anc {y : Fin sp.n} (hy : y ∈ H)
    {k : Nat} {A C : AC.Blk sp.n (List (FG.Att sp.n))} (h : Anc (tr.HonestBlocks H) A C)
    (hC : C ∈ (tr.state y k).fg.tree) : A ∈ (tr.state y k).fg.tree := by
  by_cases he : A = C
  · exact he ▸ hC
  · exact (Anc.mem (hp.anc_tree_of_anc hy h hC) he).1

end ResetPremisesUpTo

/-- The honest blocks of the run are coherent. -/
theorem honest_coherent (hp : ResetPremises tr H K proposer dg g ΔF a) :
    Coherent (tr.HonestBlocks H) :=
  (hp.toUpTo tr H (le_refl a)).honest_coherent

/-- **Ancestry below a held block is ancestry in the tree** (honest trees are parent-closed). -/
theorem anc_tree_of_anc (hp : ResetPremises tr H K proposer dg g ΔF a) {y : Fin sp.n} (hy : y ∈ H)
    {k : Nat} {A C : AC.Blk sp.n (List (FG.Att sp.n))} (h : Anc (tr.HonestBlocks H) A C)
    (hC : C ∈ (tr.state y k).fg.tree) : (tr.state y k).fg.Anc A C :=
  (hp.toUpTo tr H (le_refl a)).anc_tree_of_anc hy h hC

/-- A block below a held block is held. -/
theorem mem_tree_of_anc (hp : ResetPremises tr H K proposer dg g ΔF a) {y : Fin sp.n} (hy : y ∈ H)
    {k : Nat} {A C : AC.Blk sp.n (List (FG.Att sp.n))} (h : Anc (tr.HonestBlocks H) A C)
    (hC : C ∈ (tr.state y k).fg.tree) : A ∈ (tr.state y k).fg.tree :=
  (hp.toUpTo tr H (le_refl a)).mem_tree_of_anc hy h hC

/-- The block a fast lock selects is in the frame of the writing call. -/
theorem fastLock_mem {x : Fin sp.n} {i s : Nat} {D : AC.Blk sp.n (List (FG.Att sp.n))}
    {CV : Set (Vote sp.n)} (hfl : AC.FastLockAt tr.projAC x i s D CV) :
    ∃ ℓ, tr.projAC.CallAt x i ℓ ∧ D ∈ ℓ.frame.tree := by
  rcases hfl with ⟨ℓ, C, ⟨hc, -⟩, -, hsel, -⟩ | ⟨ℓ, A, hpt, -, hsel, -⟩
  · exact ⟨ℓ, hc, (AC.deepest_mem hsel).1.1.1⟩
  · exact ⟨ℓ, hpt.1, AC.optimisticSelect_mem_tree hsel⟩

namespace ResetPremisesUpTo

variable {b : Time} (hp : ResetPremisesUpTo tr H K proposer dg g ΔF a b)
include hp

/-- An actual AC frame is contained in its node's held tree. -/
theorem frame_tree_subset {y : Fin sp.n} (hy : y ∈ H)
    {k : Nat} {ℓ : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y k ℓ) :
    ℓ.frame.tree ⊆ (tr.state y k).fg.tree := by
  rw [Compose.frame_of_projAC hp.run hy hc]
  exact fun B hB => hB.1

end ResetPremisesUpTo

/-- The frame of an honest AC call is inside the node's FG tree. -/
theorem frame_tree_subset (hp : ResetPremises tr H K proposer dg g ΔF a) {y : Fin sp.n} (hy : y ∈ H)
    {k : Nat} {ℓ : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y k ℓ) :
    ℓ.frame.tree ⊆ (tr.state y k).fg.tree :=
  (hp.toUpTo tr H (le_refl a)).frame_tree_subset hy hc

end Consensus.Goldilocks.Healing

end

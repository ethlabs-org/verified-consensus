module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryRun
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.StoreCache
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant

/-! # The voter's finalized tip after an event, from the locks before it

`voterFinalized_comparable_before`: `voterFinalized_comparable` at cut `j + 1` with the high-lock
lines only up to cut `j`. Shared by the one- and two-slot forms of the finalized tip below a
candidate (`finalized_anc_candidate_before`, `finalized_anc_candidate_before_two`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

open FGProjection.RunCuts

/-- `voterFinalized_comparable` at cut `j + 1` with the locks only up to cut `j`: the honest
attestation of the justification was released before event `j` (`held_att_released_before`). -/
theorem voterFinalized_comparable_before (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {Q : Lock → Nat → Prop}
    (hA : AttSourcedByLock r Q (resetHeight r g)) {P : Beacon (Fintype.card V)} {x : V}
    {i : Nat} (hi : i ≤ r.2.events.length) (hx : r.2.point.HonestAt x (r.2.cutTime i))
    (hPx : P ∈ (Reads.atCut r x i).node.fg.tree)
    (hPh : resetHeight r g < ((Reads.atCut r x i).node.fg.σ P.root).h) {y : V} {j : Nat}
    (hj : j + 1 ≤ r.2.events.length) (hy : r.2.point.HonestAt y (r.2.cutTime (j + 1)))
    (hlines : ∀ l n, n ≤ j → Q l n → RootsComparable r l.target.root P.root) :
    Goldilocks.Anc (HonestBlocks r) P (Reads.atCut r y (j + 1)).node.fg.F ∨
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y (j + 1)).node.fg.F P := by
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨y⟩
  have hcoh := heldBlocks_coherent hv hnc
  have hR₁ := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (j + 1))).1
  have hR₂ := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r x i)).1
  have hheld : ∀ (w : V) (k : Nat), (Reads.atCut r w k).node.fg.tree ⊆ HeldBlocks r :=
    fun w k _ h => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨w, k, h⟩
  have hH₁ := store_subset_honestBlocks hv hj hy
  have hH₂ := store_subset_honestBlocks hv hi hx
  have hFm : (Reads.atCut r y (j + 1)).node.fg.F ∈ (Reads.atCut r y (j + 1)).node.fg.tree :=
    (Goldilocks.Store.cache_invariants _ _ _ _ hR₁).1
  -- fewer than `2q − n`, so fewer than `q`, validators are faulty at the horizon
  let Hs : Set (Fin (Fintype.card V)) := {k | r.2.point.HonestAt (r.2.key k) r.2.horizon}
  have hf' : 3 * r.2.point.faultCount r.2.horizon < Fintype.card V := by
    have hf : (r.2.point.faultCount r.2.horizon : ℚ) < 1 / 3 * Fintype.card V :=
      hD.2.2.1.2.1.1
    exact_mod_cast (show (3 : ℚ) * r.2.point.faultCount r.2.horizon < Fintype.card V by
      linarith only [hf])
  have hc : Hsᶜ.ncard = r.2.point.faultCount r.2.horizon := by
    have he : Hsᶜ = r.2.key ⁻¹' (↑(r.2.point.faultyAt r.2.horizon) : Set V) := by
      ext k
      simp [Hs, EnvPoint.HonestAt]
    rw [he, Set.ncard_preimage_of_injective_subset_range r.2.key.injective,
      Set.ncard_coe_finset]
    · rfl
    · rw [r.2.key.surjective.range_eq]
      exact Set.subset_univ _
  have hV : Hsᶜ.ncard < 2 * (Family.params (Reads.atCut r y (j + 1))).toParams.fg.q -
      (Family.params (Reads.atCut r y (j + 1))).toParams.n := by
    rw [hc]
    change r.2.point.faultCount r.2.horizon <
      2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V
    omega
  have hq : Hsᶜ.ncard < (Family.params (Reads.atCut r y (j + 1))).toParams.fg.q := by
    rw [hc]
    change r.2.point.faultCount r.2.horizon < (2 * Fintype.card V + 2) / 3
    omega
  by_cases hhigh : resetHeight r g + 1 ≤ (Reads.atCut r y (j + 1)).node.fg.hj
  · -- the justification is honestly attested above `H`, by a lock on `P`'s line
    obtain ⟨Y, hY, a, ha, haH, hah, haT⟩ := ProtocolBlocks.J_honest_att hR₁ hq hhigh
    obtain ⟨j', hj', t, o, hs, ho, hom⟩ := held_att_released_before hv hn hY ha haH
    obtain ⟨l, hl, T, hT, hTr, L, hL, hLr, hTL⟩ :=
      attSourcedByLock_iff.mp hA j' _ t o hs ho haH a hom hah
    have hJm : (Reads.atCut r y (j + 1)).node.fg.J ∈ (Reads.atCut r y (j + 1)).node.fg.tree :=
      (Goldilocks.Store.cache_invariants _ _ _ _ hR₁).2.1
    obtain rfl : T = (Reads.atCut r y (j + 1)).node.fg.J :=
      hcoh.1 hT (hheld y (j + 1) hJm) (hTr.trans haT)
    have hJP := comparable_of_anc_comparable hcoh.1 hTL
      (rootsComparable_iff.mp (hlines l (j' + 1) hj' hl) L hL hLr P
        (honestBlocks_subset_held (hH₂ hPx)) rfl)
    have hFJ : Goldilocks.Anc (HeldBlocks r) (Reads.atCut r y (j + 1)).node.fg.F
        (Reads.atCut r y (j + 1)).node.fg.J :=
      Goldilocks.Anc.mono (hheld y (j + 1)) (Goldilocks.Store.cache_invariants _ _ _ _ hR₁).2.2.1
    rcases comparable_of_anc_comparable hcoh.1 hFJ hJP with h | h
    · exact Or.inr (Goldilocks.Anc.mono hH₂ (store_anc_of_held_anc hcoh h hPx))
    · exact Or.inl (Goldilocks.Anc.mono hH₁ (store_anc_of_held_anc hcoh h hFm))
  · -- a low justification: `F` is finalized at most at `H`, below `P` (G1.2)
    refine Or.inr (Goldilocks.Anc.mono hH₂ ?_)
    exact ProtocolBlocks.F_anc_of_hj_lt_of_safe hR₁ hR₂ hcoh (hheld y (j + 1)) (hheld x i) hV
      (fun a b ha hb hav => FGProjection.RunCuts.held_atts_not_slashable r hv (S := HeldBlocks r)
        (fun _ h => h) (let ⟨Y, hY, h⟩ := ha; ⟨Y, hheld y (j + 1) hY, h⟩)
        (let ⟨Y, hY, h⟩ := hb; ⟨Y, hheld x i hY, h⟩) hav) hPx (by omega)

end Consensus.EpbsGoldilocks

end

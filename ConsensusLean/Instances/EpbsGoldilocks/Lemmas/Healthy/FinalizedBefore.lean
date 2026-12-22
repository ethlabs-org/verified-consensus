module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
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
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGBudget

/-! # The voter's finalized tip after an event, from the locks before it

`voterFinalized_comparable_before`: `voterFinalized_comparable` at cut `j + 1` with the high-lock
lines only up to cut `j`. Shared by the one- and two-slot forms of the finalized tip below a
candidate (`finalized_anc_candidate_before`, `finalized_anc_candidate_before_two`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

open FGProjection.RunCuts

/-- `voterFinalized_comparable` at cut `j + 1` with the locks only up to cut `j`: the honest
attestation of the justification was released before event `j` (`held_att_released_before`). -/
theorem voterFinalized_comparable_before [ep.Stock] (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedFrom r g rh aR u z) {Q : Lock → Nat → Prop}
    (hA : AttSourcedByLock r (resetCut r g) Q rh) {P : Beacon (Fintype.card V)} {x : V}
    {i : Nat} (hi : i ≤ r.2.events.length) (hx : r.2.point.HonestAt x (r.2.cutTime i))
    (hPx : P ∈ (Reads.atCut r x i).node.fg.tree)
    (hPh : rh < ((Reads.atCut r x i).node.fg.σ P.root).h) {y : V} {j : Nat}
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
  have hV : ({k | r.2.point.HonestAt (r.2.key k) r.2.horizon} : Set (Fin (Fintype.card V)))ᶜ.ncard <
      2 * (Family.params (Reads.atCut r y (j + 1))).toParams.fg.q -
        (Family.params (Reads.atCut r y (j + 1))).toParams.n :=
    (fgShareBudget_of_faultCount hD.few).honestKeys
  have hq : ({k | r.2.point.HonestAt (r.2.key k) r.2.horizon} : Set (Fin (Fintype.card V)))ᶜ.ncard <
      (Family.params (Reads.atCut r y (j + 1))).toParams.fg.q :=
    (fgShareBudget_of_faultCount hD.few).meet.honestKeys
  by_cases hhigh : rh + 1 ≤ (Reads.atCut r y (j + 1)).node.fg.hj
  · -- the justification is honestly attested above `H`, by a lock on `P`'s line
    obtain ⟨Y, hY, a, ha, haH, hah, haT⟩ := ProtocolBlocks.J_honest_att hR₁
        (ProtocolBlocks.certRows_of_card hR₁ hq) hhigh
    obtain ⟨j', hj', t, o, hs, ho, hom⟩ := held_att_released_before hv hn hY ha haH
    obtain ⟨l, hl, T, hT, hTr, L, hL, hLr, hTL⟩ :=
      attSourcedByLock_iff.mp hA j' _ t o hs ho
        (honestAt_max_of_horizon hv (resetCut_le_horizon hD) hs haH) a hom hah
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
    exact ProtocolBlocks.F_anc_of_hj_lt_of_safe hR₁ hR₂ hcoh (hheld y (j + 1)) (hheld x i)
        (FGProjection.RunCuts.certsAgreeWith_of_held r hv hR₁ hR₂ (hheld y (j + 1)) (hheld x i) hV)
          hPx (by omega)

end Consensus.EpbsGoldilocks

end

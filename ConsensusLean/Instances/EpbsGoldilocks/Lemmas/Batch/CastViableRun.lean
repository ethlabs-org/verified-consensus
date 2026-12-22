module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.ViableFullBranch
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.NextSlotLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.FullDomain
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The viability witness at an honest store two slots after a FULL candidate

`releasedTarget_fullSide`: an honest high attestation released before a cut names a block below
`b` or above a child of `b` binding its payload, in every store holding both. It is sourced by a
high joint lock (`attSourcedByLock_high`) whose counted honest ballot (`countedBallot_joint`) is
above the lock: a ballot of slot after `b` extends `⟨b, FULL⟩` (the premise `hBal`), so a lock
above `b` passes through `b`'s FULL child; an older ballot is of slot at most `b.slot`, so its
lock is below `b` by the lines of the high locks (`hlines`).

`castStore_viableWitnessFull`: at a reachable bound sub-store of an honest store holding blocks of
slot at most `b.slot + 2`, `b` is viable or a child of `b` binding its payload has a viable
descendant below a block of slot `b.slot + 2` (FullDomain's `viable_or_child`, with its
hypothesis from `releasedTarget_fullSide` for the attestations of the store, released before the
cut by `held_att_released_before`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

open Goldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

open FGProjection.RunCuts in
/-- **An honest high attestation released before cut `N` names a block below `b` or above `b`'s
FULL child**, in every store holding both: it is sourced by a high joint lock
(`attSourcedByLock_high`) with a counted honest ballot above it (`countedBallot_joint`); a
ballot of slot after `b` emitted before `N` extends `⟨b, FULL⟩` (`hBal`), and the lock of an
older one is below `b` (`hlines`). -/
theorem releasedTarget_fullSide (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedFrom r g rh aR u z)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    {b : Beacon (Fintype.card V)} (hbH : b ∈ HonestBlocks r) {N : Nat}
    (hBal : ∀ d jd, jd < N → EmittedAt r d jd →
      r.2.point.HonestAt (r.2.key d.signer) r.2.horizon → b.slot + 1 ≤ d.slot →
      RunExtends r ⟨b.root, .full⟩ d.target)
    (hlines : ∀ l n, n ≤ N → HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) rh l n →
      RootsComparable r l.target.root b.root)
    {j' : Nat} (hj' : j' < N) {w : V} {t : Time} {o : Wire.Object (Fintype.card V)}
    (hs : r.2.SendsAt w j' t) (ho : o ∈ r.2.releasesAt j')
    (hw : r.2.point.HonestAt w r.2.horizon) {a : Goldilocks.FG.Att (Fintype.card V)}
    (hm : o.msg = .data (.fg a)) (hH : rh < a.h)
    {y : V} {i : Nat} {X : Beacon (Fintype.card V)} (hX : X ∈ (Reads.atCut r y i).node.fg.tree)
    (hXr : X.root = a.T) (hb : b ∈ (Reads.atCut r y i).node.fg.tree) :
    (Reads.atCut r y i).node.fg.Anc X b ∨ ∃ C ∈ (Reads.atCut r y i).node.fg.tree,
      ChildBinds b C .full ∧ (Reads.atCut r y i).node.fg.Anc C X := by
  have hcoh := heldBlocks_coherent hv hnc
  have hinjH : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono honestBlocks_subset_held
  have hXh : X ∈ HeldBlocks r := FGProjection.RunCuts.mem_heldBlocks.mpr ⟨y, i, hX⟩
  have hA := attSourcedByLock_high hv hnc (highSourceFloor_of hv hnc hD hF)
  obtain ⟨l, hl, T, hT, hTr, Lb, hL, hLr, hTL⟩ :=
    attSourcedByLock_iff.mp hA j' w t o hs ho
      (honestAt_max_of_horizon hv (resetCut_le_horizon hD) hs hw) a hm hH
  obtain rfl : T = X := hcoh.1 hT hXh (hTr.trans hXr.symm)
  obtain ⟨d, jd, hjd, hd, hds, hdA, hdH⟩ := countedBallot_joint hv hF (highLock_iff.mp hl).1
  obtain ⟨R, hR, hRr, T', hT', hT'r, hRT'⟩ := ballotAbove_iff.mp hdA
  obtain rfl : R = Lb := hcoh.1 (honestBlocks_subset_held hR) hL (hRr.trans hLr.symm)
  have hRT'h := hRT'.mono honestBlocks_subset_held
  have hET' : Goldilocks.Anc (HeldBlocks r) T T' := hTL.trans hRT'h
  by_cases hdsl : b.slot + 1 ≤ d.slot
  · have hext := hBal d jd (by omega) hd hdH hdsl
    obtain ⟨B₀, -, hextΦ⟩ := runExtends_iff.mp hext
    by_cases hdb : d.target.root = b.root
    · obtain rfl : T' = b := hinjH hT' hbH (hT'r.trans hdb)
      exact Or.inl (store_anc_of_held_anc hcoh hET' hb)
    obtain ⟨st', c, hc, hbind, hst', hcd⟩ :=
      extends_child (Φ := ⟨HonestBlocks r, B₀, ∅⟩) hinjH hbH hextΦ hdb
    have hstf : st' = .full := by
      rcases hst' with h | h
      · cases h
      · exact h.symm
    subst hstf
    obtain ⟨T₃, hT₃, hT₃r, hcT₃⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, B₀, ∅⟩) hinjH hc hcd
    obtain rfl : T₃ = T' := hinjH hT₃ hT' (hT₃r.trans hT'r.symm)
    rcases anc_comparable_of_common hcoh.1 (hcT₃.mono honestBlocks_subset_held) hET' with
      hcT | hTc
    · have hcSt := store_anc_of_held_anc hcoh hcT hX
      have hcm : c ∈ (Reads.atCut r y i).node.fg.tree := by
        rcases Relation.ReflTransGen.cases_head hcSt with h | ⟨_, hp, _⟩
        · exact h ▸ hX
        · exact hp.1
      exact Or.inr ⟨c, hcm, hbind, hcSt⟩
    · rcases Relation.ReflTransGen.cases_tail hTc with rfl | ⟨P', hTP, hPc⟩
      · exact Or.inr ⟨_, hX, hbind, .refl⟩
      · obtain rfl : P' = b := hcoh.1 hPc.1 (honestBlocks_subset_held hbH)
          (Option.some.inj (hPc.2.2.symm.trans hbind.1))
        exact Or.inl (store_anc_of_held_anc hcoh hTP hb)
  · rcases rootsComparable_iff.mp (hlines l (j' + 1) (by omega) hl) R hL hLr b
      (honestBlocks_subset_held hbH) rfl with hLb | hbL
    · exact Or.inl (store_anc_of_held_anc hcoh (hTL.trans hLb) hb)
    · obtain ⟨T₄, hT₄, hT₄r, hT₄s⟩ := emitted_target_slot_le hv hd
      obtain ⟨-, hBd4, -, -⟩ :=
        AC.nodeChain_iff.mp (Family.nodeChain_atCut r (r.2.key d.signer) (jd + 1))
      obtain rfl : T₄ = T' := hcoh.1 (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨_, _, hT₄⟩)
        (honestBlocks_subset_held hT') (hT₄r.trans hT'r.symm)
      have hbT := store_anc_of_held_anc hcoh (hbL.trans hRT'h) hT₄
      rcases AC.slot_lt_of_store_anc hBd4 hbT with heq | hlt
      · subst heq
        exact Or.inl (store_anc_of_held_anc hcoh (hTL.trans hRT'h) hb)
      · omega

open FGProjection.RunCuts in
/-- **The viability witness on `⟨b, FULL⟩`'s side at a store two slots on.** Let `v`, at cut
`j + 1` of a run drained from `g`, hold only blocks of slot at most
`b.slot + 2`, with `b`'s state above the reset height there, the high joint locks held by cut
`j` on `b`'s line, and the horizon-honest ballots of slot after `b` emitted before event `j`
extending `⟨b, FULL⟩`. Every reachable bound sub-store holding `b` with `b`'s state has a
`ViableWitnessFull` for the slot `b.slot + 2`. -/
theorem castStore_viableWitnessFull [ep.Stock] (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedFrom r g rh aR u z)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    {b : Beacon (Fintype.card V)} (hbH : b ∈ HonestBlocks r) {v : V} {j : Nat}
    (hBal : ∀ d jd, jd < j → EmittedAt r d jd →
      r.2.point.HonestAt (r.2.key d.signer) r.2.horizon → b.slot + 1 ≤ d.slot →
      RunExtends r ⟨b.root, .full⟩ d.target)
    (hlines : ∀ l n, n ≤ j → HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) rh l n →
      RootsComparable r l.target.root b.root)
    (hHigh : rh + 1 ≤ ((Reads.atCut r v (j + 1)).node.fg.σ b.root).h)
    (hslot : ∀ B ∈ (Reads.atCut r v (j + 1)).node.fg.tree, B.slot ≤ b.slot + 2)
    {L : Family.Local ep (Model.pubOf r.1)}
    {st : Goldilocks.Store (Family.params L).toParams (Header (Fintype.card V))}
    {acp₀ : Header (Fintype.card V)} (hr : st.Reachable acp₀) (hB : BoundTree st.tree)
    (hsub : st.tree ⊆ (Reads.atCut r v (j + 1)).node.fg.tree)
    (hσ : st.σ b.root = (Reads.atCut r v (j + 1)).node.fg.σ b.root) (hb : b ∈ st.tree) :
    AC.ViableWitnessFull st b (b.slot + 2) := by
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨v⟩
  have hcoh := heldBlocks_coherent hv hnc
  have hheld : st.tree ⊆ HeldBlocks r := fun B hB =>
    FGProjection.RunCuts.mem_heldBlocks.mpr ⟨v, j + 1, hsub hB⟩
  have toSt : ∀ {X Y : Beacon (Fintype.card V)}, Goldilocks.Anc (HeldBlocks r) X Y →
      Y ∈ st.tree → st.Anc X Y := by
    intro X Y h hY
    induction h with
    | refl => exact .refl
    | tail _ hYC ih =>
      rcases ((Goldilocks.Store.accepted_tree _ _ _ _ hr).2.2.2 _ hY).cases_tail with
        hg | ⟨Z, -, hZ⟩
      · exact absurd hYC.2.2 (by rw [hg]; simp [Goldilocks.Params.genesisBlock])
      · obtain rfl : Z = _ := hcoh.1 (hheld hZ.1) hYC.1
          (Option.some.inj (hZ.2.2.symm.trans hYC.2.2))
        exact (ih hZ.1).tail hZ
  have memSt : ∀ {X Y : Beacon (Fintype.card V)}, st.Anc X Y → Y ∈ st.tree → X ∈ st.tree := by
    intro X Y h hY
    rcases Relation.ReflTransGen.cases_head h with rfl | ⟨_, hp, _⟩
    · exact hY
    · exact hp.1
  have hheldK : (Reads.atCut r v (j + 1)).node.fg.tree ⊆ HeldBlocks r := fun B hB =>
    FGProjection.RunCuts.mem_heldBlocks.mpr ⟨v, j + 1, hB⟩
  have hcases := viable_or_child hr
    (ProtocolBlocks.certRows_of_card hr (drained_faulty_lt_q hD L)) rh (st₀ := .full)
    (by
      intro Y hY a ha haH hah E hE hEr
      obtain ⟨j', hj', t, o, hs, ho, hom⟩ := held_att_released_before hv hn (hsub hY) ha haH
      rcases releasedTarget_fullSide hv hnc hD hF hbH hBal hlines hj' hs ho haH hom hah
        (hsub hE) hEr (hsub hb) with h | ⟨C, -, hbind, hCE⟩
      · exact Or.inl (toSt (h.mono hheldK) hb)
      · have hCSt := toSt (hCE.mono hheldK) hE
        exact Or.inr ⟨C, memSt hCSt hE, hbind, hCSt⟩)
    hb (hσ ▸ hHigh)
  rcases hcases with h | ⟨c, hc, hbind, W, hW, hcW, -, hWv, D, hD, hWD, hWne⟩
  · exact AC.viableWitnessFull_iff.mpr (Or.inl h)
  · have hbc : st.Anc b c := .single ⟨hb, hc, hbind.1⟩
    have h₁ := hbind.2.1
    have h₂ : c.slot ≤ W.slot := by
      rcases AC.slot_lt_of_store_anc hB hcW with h | h
      · rw [h]
      · exact h.le
    have h₃ : W.slot < D.slot := (AC.slot_lt_of_store_anc hB hWD).resolve_left hWne
    exact AC.viableWitnessFull_iff.mpr (Or.inr ⟨c, hc, hbind, hbc, W, hW, hcW, hWv, D, hD, hWD,
      le_antisymm (hslot D (hsub hD)) (by omega)⟩)

end Consensus.EpbsGoldilocks

end

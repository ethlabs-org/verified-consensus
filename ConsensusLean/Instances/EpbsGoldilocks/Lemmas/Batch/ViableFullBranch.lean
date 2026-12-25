module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStepFull
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.NextSlotLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastViableRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomainFull
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.FullDomain

/-! # The walk domain of a cast two slots after a FULL candidate

Two slots after `b` the high left entries above `b` may lie on branches through different
children of `b`, so no single block need be above all of them. By FullDomain's `viable_or_child`,
with its hypothesis from `releasedTarget_fullSide` for the attestations of the store, `b` is viable
or a child of `b` binding its payload has a viable descendant below a block of the cast's slot. Both
put the line up to `⟨b, FULL⟩` in the walk domain. -/

public section

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

open Goldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The line of a ready FULL candidate is in the walk domain two slots on.** Let the cast of `v`
at event `j` of a run drained from `g`, in slot `b.slot + 2`, read the store `st` and the state `A`,
with `v`'s store after the event holding only blocks of slot at most `b.slot + 2` and `b`'s state
above the reset height. When the high joint locks held by cut `j` are on `b`'s line and the
horizon-honest ballots of slot after `b` emitted before event `j` extend `⟨b, FULL⟩`, the walk
domain holds the line up to `⟨b, FULL⟩`. -/
theorem CastRead.lineWalked_full (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedFrom r g rh aR u z)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    {b : Beacon (Fintype.card V)} (hbH : b ∈ HonestBlocks r) {v : V} {j : Nat}
    (hvj : HonestCut r v (j + 1))
    (hBal : ∀ d jd, jd < j → EmittedAt r d jd →
      r.2.point.HonestAt (r.2.key d.signer) r.2.horizon → b.slot + 1 ≤ d.slot →
      RunExtends r ⟨b.root, .full⟩ d.target)
    (hlines : ∀ l n, n ≤ j → HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) rh l n →
      RootsComparable r l.target.root b.root)
    (hHigh : rh + 1 ≤ ((Reads.atCut r v (j + 1)).node.fg.σ b.root).h)
    (hslot : ∀ B ∈ (Reads.atCut r v (j + 1)).node.fg.tree, B.slot ≤ b.slot + 2)
    {q : Tally (Fintype.card V)}
    {st : Goldilocks.Store (Family.params (Reads.atCut r v j)).toParams (Header (Fintype.card V))}
    {A : State (Fintype.card V)} (hR : CastRead r v j q st A)
    (hq : (Family.params (Reads.atCut r v j)).slot q.time = b.slot + 2) (hb : b ∈ st.tree)
    (hFb : st.Anc st.F b) (h : CastReady (Family.params (Reads.atCut r v j)) st A q.time b .full) :
    AC.LineWalked (Family.params (Reads.atCut r v j)) A (eraseFrame st.toFrame) q.time
      ⟨b.root, .full⟩ := by
  have hr := hR.reachable
  have hcoh := heldBlocks_coherent hv hnc
  have hheld : (Reads.atCut r v (j + 1)).node.fg.tree ⊆ FGProjection.RunCuts.HeldBlocks r :=
    fun B hB => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨v, j + 1, hB⟩
  have toSt {X Y : Beacon (Fintype.card V)} (h : (Reads.atCut r v (j + 1)).node.fg.Anc X Y)
      (hY : Y ∈ st.tree) : st.Anc X Y :=
    Store.anc_of_honest hcoh hr (hR.upper.trans hheld) (h.mono hheld) hY
  have hbS : eraseBlock b ∈
      AC.walkSet (Family.params (Reads.atCut r v j)) A (eraseFrame st.toFrame) q.time :=
    ⟨⟨b, ⟨hb, hFb⟩, rfl⟩, Or.inl (h.line b hb hFb .refl)⟩
  have hFbΦ : (eraseFrame st.toFrame).Anc (eraseFrame st.toFrame).F (eraseBlock b) :=
    anc_erase (Goldilocks.Anc.restrict .refl hFb)
  rcases viable_or_child hr (hD.bound.certRows_before hv hvj.1 hvj.2 hr hR.upper) rh (st₀ := .full)
      (fun Y hY a ha hGa hah E hE hEr => by
        obtain ⟨j', hj', t, o, hs, ho, hom, hw⟩ := hGa hah
        rcases releasedTarget_fullSide hv hnc hD hF hbH hBal hlines hj' hs ho hw hom hah
          (hR.upper hE) hEr (hR.upper hb) with h | ⟨C, -, hbind, hCE⟩
        · exact Or.inl (toSt h hb)
        · exact Or.inr ⟨C, anc_mem_left (toSt hCE hE) hE, hbind, toSt hCE hE⟩)
      hb (hR.state b hb ▸ hHigh) with hv | ⟨c, hc, hbind, W, hW, hcW, -, hWv, D, hD, hWD, hWne⟩
  · have hbv : eraseBlock b ∈ (eraseFrame st.toFrame).viableHeads := ⟨b, ⟨hb, hFb, hv⟩, rfl⟩
    exact h.lineWalked hr hb ⟨hbS, hFbΦ, _, hbS, hbv, .refl⟩ fun _ => Or.inl hbv
  · -- `D` is a block of the cast's slot, so the walk set holds the blocks below it
    have hbc : st.Anc b c := .single ⟨hb, hc, hbind.1⟩
    have hDs : D.slot = b.slot + 2 := by
      have h₁ := hbind.2.1
      have h₂ := (AC.slot_lt_of_store_anc hR.bound hWD).resolve_left hWne
      have h₃ : c.slot ≤ W.slot := (AC.slot_lt_of_store_anc hR.bound hcW).elim
        (fun h => h ▸ le_rfl) le_of_lt
      have h₄ := hslot D (hR.upper hD)
      omega
    have inS {X : Beacon (Fintype.card V)} (hFX : st.Anc st.F X) (hXD : st.Anc X D) :
        eraseBlock X ∈
          AC.walkSet (Family.params (Reads.atCut r v j)) A (eraseFrame st.toFrame) q.time :=
      ⟨⟨X, ⟨anc_mem_left hXD hD, hFX⟩, rfl⟩, Or.inr ⟨eraseBlock D,
        ⟨D, ⟨hD, hFX.trans hXD⟩, rfl⟩, hDs.trans hq.symm,
        anc_erase (Goldilocks.Anc.restrict hFX hXD)⟩⟩
    have hFc := hFb.trans hbc
    have hWS := inS (hFc.trans hcW) hWD
    have hWΦ : eraseBlock W ∈ (eraseFrame st.toFrame).viableHeads :=
      ⟨W, ⟨hW, hFc.trans hcW, hWv⟩, rfl⟩
    exact h.lineWalked hr hb ⟨hbS, hFbΦ, _, hWS, hWΦ,
        anc_erase (Goldilocks.Anc.restrict hFb (hbc.trans hcW))⟩ fun _ =>
      Or.inr ⟨eraseBlock c, ⟨inS hFc (hcW.trans hWD), anc_erase (Goldilocks.Anc.restrict .refl hFc),
        _, hWS, hWΦ, anc_erase (Goldilocks.Anc.restrict hFc hcW)⟩, hbind⟩

end Consensus.EpbsGoldilocks

end

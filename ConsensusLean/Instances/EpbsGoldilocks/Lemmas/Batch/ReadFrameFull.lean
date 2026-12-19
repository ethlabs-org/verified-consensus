module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.NextSlotLine
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RefinedAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.FullDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticFull
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticFullRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FinalizedTwo
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastPayload
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FirstTransfer
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastRows
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The read frame of the regular FULL read

At the regular read `T = ts(b.slot + 2) + 2Δ` of a reader ready there, with the honest ballots of
slots `b.slot + 1` and `b.slot + 2` above `⟨b, FULL⟩` (`nextSlotBallot_above_full`):
the reader's finalized block is below `b` at its cuts up to `T`
(`finalized_anc_candidate_run_two`), the reader holds `b` above its finalized block before its
tick at `T` (`line_stored_before_freeze_call`), and at the read `⟨b, FULL⟩` is in the domain of
the node's frame (`status_domain_at_store`, FullDomain.lean): every honest attestation since the
reset names a block below `b` or above a child of `b` binding its payload
(`releasedTarget_fullSide`), and `b`'s payload is ready (`payload_ready_at_read`). -/

public section

namespace Consensus.EpbsGoldilocks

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
    (hD : DrainedAt ep r g aR u z)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    {b : Beacon (Fintype.card V)} (hbH : b ∈ HonestBlocks r) {N : Nat}
    (hBal : ∀ d jd, jd < N → EmittedAt r d jd →
      r.2.point.HonestAt (r.2.key d.signer) r.2.horizon → b.slot + 1 ≤ d.slot →
      RunExtends r ⟨b.root, .full⟩ d.target)
    (hlines : ∀ l n, n ≤ N → HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n →
      RootsComparable r l.target.root b.root)
    {j' : Nat} (hj' : j' < N) {w : V} {t : Time} {o : Wire.Object (Fintype.card V)}
    (hs : r.2.SendsAt w j' t) (ho : o ∈ r.2.releasesAt j')
    (hw : r.2.point.HonestAt w r.2.horizon) {a : Goldilocks.FG.Att (Fintype.card V)}
    (hm : o.msg = .data (.fg a)) (hH : resetHeight r g < a.h)
    {y : V} {i : Nat} {X : Beacon (Fintype.card V)} (hX : X ∈ (Reads.atCut r y i).node.fg.tree)
    (hXr : X.root = a.T) (hb : b ∈ (Reads.atCut r y i).node.fg.tree) :
    (Reads.atCut r y i).node.fg.Anc X b ∨ ∃ C ∈ (Reads.atCut r y i).node.fg.tree,
      ChildBinds b C .full ∧ (Reads.atCut r y i).node.fg.Anc C X := by
  have hcoh := heldBlocks_coherent hv hnc
  have hinjH : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono honestBlocks_subset_held
  have hXh : X ∈ HeldBlocks r := FGProjection.RunCuts.mem_heldBlocks.mpr ⟨y, i, hX⟩
  have hA := attSourcedByLock_high hv hnc (resetCut_le_horizon hD) (highSourceFloor_of hv hnc hD hF)
  obtain ⟨l, hl, T, hT, hTr, Lb, hL, hLr, hTL⟩ :=
    attSourcedByLock_iff.mp hA j' w t o hs ho hw a hm hH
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

/-- Store ancestry from the finalized tip is ancestry in the store's frame. -/
private theorem anc_toFrame' {y : V} {K : Nat} {X : Beacon (Fintype.card V)}
    (h : (Reads.atCut r y K).node.fg.Anc (Reads.atCut r y K).node.fg.F X) :
    (Goldilocks.Node.frame (Reads.atCut r y K).node).Anc
      (Goldilocks.Node.frame (Reads.atCut r y K).node).F X := by
  induction h with
  | refl => exact .refl
  | @tail P Q hFP hp ih => exact ih.tail ⟨⟨hp.1, hFP⟩, ⟨hp.2.1, hFP.tail hp⟩, hp.2.2⟩

/-- **The read frame of the regular FULL read.** In a run drained at `σ = b.slot + 1` to the
read `T = ts(b.slot) + 10Δ`, with HeadFaultBound (3) and PromptHeads for `⟨b, FULL⟩` at `σ`, `b`
honest and promptly released, and the horizon-honest seated ballots of slots `σ` and `σ + 1`
above `⟨b, FULL⟩`, a reader ready at `T` has: its finalized block below `b` at its cuts up to
`T`; `b` above its finalized block before its tick at `T`; and at the read, `⟨b, FULL⟩` in the
domain of its frame. -/
theorem readFrame_full (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {g aR : Time} {b : Beacon (Fintype.card V)}
    (hD : DrainedAt ep r g aR (b.slot + 1) (4 * r.1.ΔAC * b.slot + 10 * r.1.ΔAC))
    (hfb : HeadFaultBound ep r (b.slot + 1) 3 r.2.horizon)
    {full : Option (Beacon (Fintype.card V))}
    (hPH : PromptHeads ep r (b.slot + 1) ⟨b.root, .full⟩ full)
    (hbH : b ∈ HonestBlocks r) (hPR : PromptRelease ep r b) (hgb : b.root ≠ ep.genesisRoot)
    (hNextF : ∀ a j, EmittedAt r a j → r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      a.signer ∈ r.2.sel (.c1 a.slot) → b.slot + 1 ≤ a.slot → a.slot ≤ b.slot + 2 →
      RunExtends r ⟨b.root, .full⟩ a.target)
    {v : V} (hRR : ReadyRead ep r v (4 * r.1.ΔAC * b.slot + 10 * r.1.ΔAC)) :
    (∀ k ≤ r.2.events.length, r.2.point.HonestAt v (r.2.cutTime k) →
      r.2.cutTime k ≤ 4 * r.1.ΔAC * b.slot + 10 * r.1.ΔAC →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v k).node.fg.F b) ∧
    (∀ jT, r.2.events[jT]? = some (.tick v (4 * r.1.ΔAC * b.slot + 10 * r.1.ΔAC)) →
      b ∈ (Reads.atCut r v jT).node.fg.tree ∧
        (Reads.atCut r v jT).node.fg.Anc (Reads.atCut r v jT).node.fg.F b) ∧
    (let L := localAt ep r v (4 * r.1.ΔAC * b.slot + 10 * r.1.ΔAC)
      let Ψ := Goldilocks.Node.frame L.node
      Ψ.F ∈ Ψ.tree ∧ b ∈ Ψ.tree ∧ Extends Ψ ⟨Ψ.F.root, .pending⟩ ⟨b.root, .full⟩ ∧
        AC.domain (Family.params L) L.node.ac Ψ Ψ.tree ⟨b.root, .full⟩) := by
  classical
  set T : Time := 4 * r.1.ΔAC * b.slot + 10 * r.1.ΔAC with hTdef
  have : Nonempty V := ⟨v⟩
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have h4 : 0 < 4 * r.1.ΔAC := by linarith
  have hcoh := heldBlocks_coherent hv hnc
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono honestBlocks_subset_held
  have hF := committeeHonestHalf_of_healthy_gst hv hD.2.2.1 (g_le_floor g _ h4)
  have hK := jointCarryStep_of_rowSources hv hnc (g := g)
    (fun _ _ _ hD _ => castRowSources_of_drained hv hnc hD)
  have hA := attSourcedByLock_high hv hnc (resetCut_le_horizon hD)
    (highSourceFloor_of hv hnc hD hF)
  have hgt : g ≤ 4 * r.1.ΔAC * b.slot := by simpa using gst_le_prevSlot_of_drained hD
  have ht0 : (0 : Time) ≤ 4 * r.1.ΔAC * b.slot := by positivity
  have hTH : T ≤ r.2.horizon := hRR.2.1
  have hvT : r.2.point.HonestAt v T := hRR.2.2.1
  have honest_le : ∀ τ, τ ≤ T → r.2.point.HonestAt v τ := fun τ hτ hf =>
    hvT (r.2.point.faultyAt_mono hτ hf)
  have hts1 : 4 * r.1.ΔAC * ((b.slot + 1 : Nat) : Int) = 4 * r.1.ΔAC * b.slot + 4 * r.1.ΔAC := by
    push_cast; ring
  have hH : 4 * r.1.ΔAC * ((b.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC ≤ r.2.horizon := by linarith
  -- a seed ballot of slot `σ` above `⟨b, FULL⟩`, its voter holding `b` high
  obtain ⟨c₀, j₀, hc₀, hc₀s, hc₀h, hc₀x⟩ := exists_promptBallot hv (by decide : 1 ≤ 3) hfb hPH hH
  have hc₀z : r.2.cutTime (j₀ + 1) ≤ 4 * r.1.ΔAC * ((b.slot + 1 : Nat) : Int) + r.1.ΔAC := by
    have := (emittedAt_time hv hc₀).2
    rw [hc₀s] at this
    exact this
  have hc₀z' : r.2.cutTime (j₀ + 1) ≤ T := hc₀z.trans (by linarith)
  obtain ⟨q₀, hq₀, he₀, hh₀⟩ := emittedAt_iff.mp hc₀
  obtain ⟨T₀, hT₀, hT₀r⟩ := emitted_target_held hv hq₀ he₀
  have hx₀ : r.2.point.HonestAt (r.2.key c₀.signer) (r.2.cutTime (j₀ + 1)) := by
    obtain ⟨e₀, hev₀, het₀⟩ := cast_event r hv hq₀ he₀
    have : r.2.cutTime (j₀ + 1) = q₀.time := by simpa only [Model.Run.cutTime, hev₀] using het₀
    exact this ▸ hh₀
  have hj₀l : j₀ + 1 ≤ r.2.events.length := emittedAt_lt_length hv hc₀
  have hsub₀ := store_subset_honestBlocks hv hj₀l hx₀
  have hb₀ : b ∈ (Reads.atCut r (r.2.key c₀.signer) (j₀ + 1)).node.fg.tree := by
    obtain ⟨R, hR, hRr, T₁, hT₁, hT₁r, hRT⟩ :=
      ballotAbove_iff.mp (ballotAbove_of_runExtends_honest hv hnc hbH hc₀x)
    rw [hinj hR hbH hRr, hinj hT₁ (hsub₀ hT₀) (hT₁r.trans hT₀r.symm)] at hRT
    have hbT := store_anc_of_held_anc hcoh (hRT.mono honestBlocks_subset_held) hT₀
    rcases Relation.ReflTransGen.cases_head hbT with h | ⟨_, hp, _⟩
    · exact h ▸ hT₀
    · exact hp.1
  have hbh : ∀ {y : V} {k : Nat}, b ∈ (Reads.atCut r y k).node.fg.tree →
      resetHeight r g + 1 ≤ ((Reads.atCut r y k).node.fg.σ b.root).h := fun hbk =>
    hHigh_of_drained_ext hv hnc hD hF hK hc₀ hc₀z' hc₀s.ge hbH hc₀x le_rfl hbk
  -- the stores up to `T` hold blocks of slot at most `b.slot + 2`
  have slotK : ∀ k ≤ r.2.events.length, r.2.cutTime k ≤ T →
      ∀ B ∈ (Reads.atCut r v k).node.fg.tree, B.slot ≤ b.slot + 2 := by
    intro k hk hkT
    have hb := Family.lockSlot_atCut r hv v hk (b.slot + 2) fun j hj e he _ _ => by
      have hjt : r.2.cutTime (j + 1) = e.time := by simp only [Model.Run.cutTime, he]
      have := cutTime_le hv (show j + 1 ≤ k by omega) hk
      rw [hjt] at this
      push_cast
      linarith
    exact (AC.lockSlot_iff.mp hb).1
  -- the ballots emitted before a cut up to `T` are of slot at most `b.slot + 2`
  have balSlot : ∀ c jc n, EmittedAt r c jc → jc < n → n ≤ r.2.events.length →
      r.2.cutTime n ≤ T → c.slot ≤ b.slot + 2 := by
    intro c jc n hc hjc hn hnT
    have h1 := (emittedAt_time hv hc).1
    have h2 := cutTime_le hv (show jc + 1 ≤ n by omega) hn
    by_contra hcon
    have hle : ((b.slot + 3 : Nat) : Int) ≤ c.slot := by
      exact_mod_cast (by omega : b.slot + 3 ≤ c.slot)
    have := mul_le_mul_of_nonneg_left hle h4.le
    push_cast at this
    linarith
  have hBalN : ∀ N ≤ r.2.events.length, r.2.cutTime N ≤ T → ∀ d jd, jd < N → EmittedAt r d jd →
      r.2.point.HonestAt (r.2.key d.signer) r.2.horizon → b.slot + 1 ≤ d.slot →
      RunExtends r ⟨b.root, .full⟩ d.target := fun N hN hNT d jd hjd hd hdH hds =>
    hNextF d jd hd hdH (emittedAt_seated hv hd) hds (balSlot d jd N hd hjd hN hNT)
  have hlinesN : ∀ N ≤ r.2.events.length, r.2.cutTime N ≤ T → ∀ l n, n ≤ N →
      HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n →
      RootsComparable r l.target.root b.root := by
    intro N hN hNT l n hn hl
    refine rootsComparable_high_next hv hnc hD hbH hF hK
      ⟨c₀, j₀, hc₀, hc₀z', hc₀s.ge, ballotAbove_of_runExtends_honest hv hnc hbH hc₀x⟩ hl
      (hn.trans hN) ((cutTime_le hv hn hN).trans hNT) fun c jc hc hcH hjc hcs T₁ hT₁ hT₁r => ?_
    obtain ⟨R, hR, hRr, T', hT', hT'r, hRT⟩ := ballotAbove_iff.mp
      (ballotAbove_of_runExtends_honest hv hnc hbH (hBalN N hN hNT c jc (by omega) hc hcH hcs))
    rw [hinj hR hbH hRr, hinj hT' hT₁ (hT'r.trans hT₁r.symm)] at hRT
    exact Or.inr hRT
  -- (a) the finalized block below `b`
  have hfin : ∀ k ≤ r.2.events.length, r.2.point.HonestAt v (r.2.cutTime k) →
      r.2.cutTime k ≤ T → Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v k).node.fg.F b :=
    fun k hk hvk hkT => finalized_anc_candidate_run_two hv hnc hD hA hj₀l hx₀ hb₀ (hbh hb₀) hk hvk
      (hlinesN k hk hkT) (slotK k hk hkT)
  -- restarts are by the GST
  have hrs : ∀ i, RestartAt r v i → evtTime r i ≤ T → evtTime r i ≤ 4 * r.1.ΔAC * b.slot := by
    intro i hrst hiT
    have hre := hD.2.2.2.1.2.2.2.2.2 v i (honest_le _ hiT) hrst hiT
    have hg0 : max g 0 ≤ 4 * r.1.ΔAC * b.slot := max_le hgt ht0
    linarith
  -- (b) `b` held above the finalized block before the tick at `T`
  have htick : ∀ jT, r.2.events[jT]? = some (.tick v T) →
      b ∈ (Reads.atCut r v jT).node.fg.tree ∧
        (Reads.atCut r v jT).node.fg.Anc (Reads.atCut r v jT).node.fg.F b := by
    intro jT hjT
    have hjTl : jT < r.2.events.length := (List.getElem?_eq_some_iff.mp hjT).1
    have hev : evtTime r jT = T := Family.evtTime_of hjT
    have hjT1 : r.2.cutTime jT ≤ T :=
      (cutTime_le hv (Nat.le_succ jT) hjTl).trans (le_of_eq hev)
    have hFj := hfin jT hjTl.le (honest_le _ hjT1) hjT1
    obtain ⟨k, hkj, hbk, -⟩ := line_stored_before_freeze_call hv hD.2.2.2.1.1
      (hev ▸ hvT) hev.le (Family.tick_isCall hv hjT) (s := b.slot + 1) (by push_cast; linarith)
      (by rw [hev]; push_cast; linarith)
      (fun i hi hrst => by
        have hit := Family.evtTime_le_evtTime hv hi hjTl
        have := hrs i hrst (hit.trans hev.le)
        push_cast
        linarith)
      le_rfl ⟨_, _, hj₀l, hx₀, hb₀, hc₀z⟩ hFj
    have hbj := Family.fg_blocks_mono hv v hkj hbk
    exact ⟨hbj, store_anc_of_held_anc hcoh (hFj.mono honestBlocks_subset_held) hbj⟩
  refine ⟨hfin, htick, ?_⟩
  -- (c) the read
  set K := ((epbsSystem ep V).trace r).endCut T with hKdef
  have hKl : K ≤ r.2.events.length := Nat.findGreatest_le _
  have hKT : r.2.cutTime K ≤ T := by
    have hle : r.2.cutTime K ≤ max T 0 := by
      by_cases h : K = 0
      · rw [h]; exact le_max_right _ _
      · exact (Nat.findGreatest_of_ne_zero rfl h).trans (le_max_left _ _)
    exact hle.trans (max_le le_rfl (by linarith))
  have hc : (epbsSystem ep V).cDur (epbsContract ep) r = 19 * r.1.ΔAC := rfl
  obtain ⟨jT, hjT⟩ := List.mem_iff_getElem?.mp (hv.tick_total v T (by linarith) hTH hvT
    (hRR.2.2.2 T (max_le (by linarith) (by rw [hc]; linarith)) le_rfl))
  have hjTl : jT < r.2.events.length := (List.getElem?_eq_some_iff.mp hjT).1
  have hjT1 : r.2.cutTime (jT + 1) = T := Family.evtTime_of hjT
  have hjK : jT + 1 ≤ K := Nat.le_findGreatest hjTl (le_of_eq hjT1)
  obtain ⟨hbjT, -⟩ := htick jT hjT
  have hbK : b ∈ (Reads.atCut r v K).node.fg.tree := Family.fg_blocks_mono hv v (by omega) hbjT
  have hFbK : (Reads.atCut r v K).node.fg.Anc (Reads.atCut r v K).node.fg.F b :=
    store_anc_of_held_anc hcoh ((hfin K hKl (honest_le _ hKT) hKT).mono honestBlocks_subset_held)
      hbK
  -- `b`'s payload is ready at the read
  obtain ⟨kc, hkc, hkct⟩ := ReadyRead.exists_call_at hv hRR
  have hmax : max (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) =
      4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC := max_self _
  have hR : ReadyPayload b (Reads.atCut r v K).node.ac.holds (Reads.atCut r v K).node.ac.sampled
      id :=
    payload_ready_at_read hv hD.2.2.2.1.1 hPR hgb (by linarith) (y := v) (k := kc)
      (hkct ▸ hvT) hkc hkct.le
      (fun j hj hrst => by
        have hjk : evtTime r j ≤ evtTime r kc := Family.evtTime_le_evtTime hv hj hkc.1
        have := hrs j hrst (hjk.trans hkct.le)
        linarith)
      (by rw [hkct]; linarith) (w := 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) (by linarith)
      (by rw [hmax]; linarith) (by rw [hmax]; exact honest_le _ (by linarith))
      (by
        rw [hmax]
        intro d hd₀ hd₁
        exact hRR.2.2.2 d (max_le (by linarith) (by rw [hc]; linarith)) (by linarith))
      (by rw [hmax]; linarith)
  have hdom := status_domain_at_store hv hD (st₀ := .full)
    (fun j hj w t o hs ho hw a hm hH X hX hXr =>
      releasedTarget_fullSide hv hnc hD hF hbH (hBalN K hKl hKT) (hlinesN K hKl hKT) hj hs ho hw
        hm hH hX hXr hbK) hbK hFbK (hbh hbK) (fun _ => hR)
  obtain ⟨hr, hBound, -, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r v K)
  have hFmem : (Reads.atCut r v K).node.fg.F ∈ (Reads.atCut r v K).node.fg.tree :=
    (Goldilocks.Store.cache_invariants _ _ _ _ hr).1
  have hbΨ : b ∈ (Goldilocks.Node.frame (Reads.atCut r v K).node).tree := ⟨hbK, hFbK⟩
  refine ⟨⟨hFmem, .refl⟩, hbΨ, ?_, hdom⟩
  refine (extends_pending_of_anc (fun hp => ?_) (anc_toFrame' hFbK)).trans
    (split_extends hbΨ .pending .full (fun h => absurd rfl h))
  obtain ⟨st, hs⟩ := boundTree_iff.mp hBound _ hp.2.1.1 _ hp.1.1 hp.2.2
  refine ⟨hs.2.1, ?_⟩
  cases st with
  | pending => exact hs.2.2.elim
  | full => exact Or.inr hs.2.2
  | empty => exact Or.inl hs.2.2

end Consensus.EpbsGoldilocks

end

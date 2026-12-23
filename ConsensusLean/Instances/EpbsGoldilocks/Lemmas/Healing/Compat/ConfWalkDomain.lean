module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastDomain
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.NextSlotLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FirstTransfer
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastRows
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SlotStartOwn
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastPayload
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusDomain

/-! # The recorded walk domain on a confirmation's line

A frozen viable witness at a cast for a candidate of any height, given a high frozen descendant
of the candidate: when every high left entry is below the candidate, the high descendant is
viable by height or by the justified entry; otherwise the left-entry premise supplies the
witness. -/

public section

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

open Goldilocks

variable {sp : Goldilocks.AC.ACParams}

open Family Goldilocks.AC FGProjection.RunCuts

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- A confirmation pseudo-lock's event, after the base `b`, is by `ts(l.slot) + 6Δ`. -/
theorem confLock_base_lt (hv : (epbsSystem ep V).Valid r) {z b : Time} {P : Node → Nat → Prop}
    {l : Lock} {n : Nat} (hl : ConfLock r b z P l n) :
    b < 4 * r.1.ΔAC * l.slot + 6 * r.1.ΔAC := by
  obtain ⟨v, e, p, -, hx, hbe, -⟩ := confLock_iff.mp hl
  obtain ⟨hi, q, hq, hqm, hc⟩ := hx.read hv
  have T := tallyRead_timing hv hi hq
  rw [hqm] at T
  rcases Compat.confirms_iff.mp hc with ⟨hk, -⟩ | ⟨hk, -⟩
  · linarith [(T.1 hk).1]
  · linarith [(T.2 hk).2, r.1.ΔAC_pos]

/-- A confirmation pseudo-lock after `b ≥ 4Δ·u - 1` is of a slot at least `u - 1`. -/
theorem confLock_slot_ge_drain (hv : (epbsSystem ep V).Valid r) {z b : Time} {u : Nat}
    (hbu : 4 * r.1.ΔAC * u ≤ b + 1) {P : Node → Nat → Prop} {l : Lock} {n : Nat}
    (hl : ConfLock r b z P l n) : u ≤ l.slot + 1 := by
  have hΔ := r.1.ΔAC_pos
  have hle := confLock_base_lt hv hl
  have h1 : (1 : Time) ≤ r.1.ΔAC := hΔ
  have hlt : (4 * r.1.ΔAC) * (u : Int) < (4 * r.1.ΔAC) * ((l.slot + 2 : Nat) : Int) := by
    push_cast; linarith
  have hu : (u : Int) < ((l.slot + 2 : Nat) : Int) := lt_of_mul_lt_mul_left hlt (by positivity)
  omega

/-- A confirmation pseudo-lock after `b ≥ max g 0 + 10Δ` is of a slot starting after `g`. -/
theorem confLock_gst_le (hv : (epbsSystem ep V).Valid r) {g z b : Time}
    (hb : max g 0 + 10 * r.1.ΔAC ≤ b) {P : Node → Nat → Prop} {l : Lock} {n : Nat}
    (hl : ConfLock r b z P l n) : g ≤ 4 * r.1.ΔAC * l.slot := by
  have := confLock_base_lt hv hl
  linarith [le_max_left g 0, r.1.ΔAC_pos]

/-- **A confirmation has a high descendant held early.** The target of the honest supporter of a
confirmation's slot is above the confirmation, held by the supporter at its cast, and above the
reset height by the drain's seed. -/
private theorem confLock_high_descendant (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z b : Time} {u : Nat}
    (hD : DrainedFrom r g rh aR u z)
    (hb : max g 0 + 10 * r.1.ΔAC ≤ b) (hbu : 4 * r.1.ΔAC * u ≤ b + 1)
    {L : Lock} {n : Nat} (hL : ConfLock r b z (fun _ _ => True) L n) :
    ∃ (Y : Beacon (Fintype.card V)) (w : V) (i : Nat) (st : Status),
      i ≤ r.2.events.length ∧ r.2.point.HonestAt w (r.2.cutTime i) ∧
      Y ∈ (Reads.atCut r w i).node.fg.tree ∧ r.2.cutTime i ≤ 4 * r.1.ΔAC * L.slot + r.1.ΔAC ∧
      HighAt r rh Y.root ∧ RunExtends r L.target ⟨Y.root, st⟩ := by
  have hΔ := r.1.ΔAC_pos
  obtain ⟨v₀, e, p, rfl, hxe, hbe, hez, hon, -⟩ := confLock_iff.mp hL
  obtain ⟨c, j, -, hc, hcs, hje, hxc⟩ := confirmation_honestSupporter hv hD hb hxe hbe hez hon
  obtain ⟨q, hq, hqc, hqh⟩ := emittedAt_iff.mp hc
  have hjl := emittedAt_lt_length hv hc
  have hwh : r.2.point.HonestAt (r.2.key c.signer) (r.2.cutTime (j + 1)) := by
    change r.2.point.HonestAt _ (evtTime r j)
    rwa [(head_cast_sends hv hq hqc).2.1]
  obtain ⟨Y, hY, hYr⟩ := emitted_target_held hv hq hqc
  have hF3 := committeeHonestHalf_of_healthy_gst hv hD.healthy (g_le_floor g _ (by positivity))
  obtain ⟨ls, ns, hls, hns, hnsz, hlsa, -⟩ := highSeed_of_drained_held hv hnc hD hF3
  have hsu := confLock_slot_ge_drain hv hbu hL
  have hdr := hD.drain
  unfold drainTime at hdr
  have hH := hHigh_of_seed hv hnc hD hF3 (jointCarryStep_of_rowSources hv hnc (g := g) (rh := rh)
    (fun _ _ _ hD' _ => castRowSources_of_drained hv hnc hD')) hls hns hnsz hc (hje.trans hez)
    (by omega) (store_subset_honestBlocks hv hjl hwh hY) hYr.symm hY
  exact ⟨Y, _, j + 1, c.target.status, hjl, hwh, hY, hcs ▸ (emittedAt_time hv hc).2,
    highAt_iff.mpr ⟨_, j + 1, hjl, hwh, Y, hY, rfl, by omega⟩, hYr ▸ hxc⟩

/-- A reset-family lock source has an honest block and a counted honest ballot of its slot. -/
private theorem highLock_counted [Nonempty V] (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedFrom r g rh aR u z) {K : Lock} {m : Nat} (hm : m ≤ r.2.events.length)
    (hmz : r.2.cutTime m ≤ z) (hK : HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) rh K m) :
    ResetSources r g rh z K m ∧ (∃ P ∈ HonestBlocks r, P.root = K.target.root) ∧
      ∃ a j, j < m ∧ EmittedAt r a j ∧ a.slot = K.slot ∧ RunExtends r K.target a.target := by
  have hΔ := r.1.ΔAC_pos
  have hRS := HighLock.resetSource hK hm hmz
  obtain ⟨h₁, h₂, h₃⟩ := resetSources_iff.mp hRS
  have hF := committeeHonestHalf_of_healthy_gst hv hD.healthy
    ((g_lt_slot_start g _ (by positivity)).le.trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ _) (by positivity)))
  obtain ⟨hP, a, j, hj, ha, hs, hx, -⟩ := boundedHighSource_counted hv hnc hD hF h₁ h₂ h₃
  exact ⟨hRS, hP, a, j, hj, ha, hs, hx⟩

set_option backward.isDefEq.respectTransparency false in
/-- **The walk domain on a confirmation's pending line, from earlier ballots** (P2 for the lock
carry). For a confirmation pseudo-lock `l` after the base and an honest HEAD `a` of a later slot
cast by `z`, given that every earlier honest ballot of a later slot than `l` is above `l`'s beacon,
every node of the cast frame between `⟨F, PENDING⟩` and `⟨l.target.root, PENDING⟩` is in the
recorded walk domain. The frozen witness is the target `T` of the output's honest supporter of
its slot, above the reset height by the drain's seed, unless a high left entry needs its row's
source; the reset-family lock sources are comparable with the output by the confirmation's slot
(`confirmation_resetSource_comparable`) or, for later slots, through their counted ballot and the
earlier-ballot premise. -/
theorem confLineDomain_confLock_of_prior (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z b : Time} {u : Nat}
    (hD : DrainedFrom r g rh aR u z)
    (hb : max g 0 + 10 * r.1.ΔAC ≤ b) (hbu : 4 * r.1.ΔAC * u ≤ b + 1)
    {l : Lock} {n : Nat} (hl : ConfLock r b z (fun _ _ => True) l n)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    (hjz : r.2.cutTime (j + 1) ≤ z) (hlt : l.slot < a.slot)
    (hprior : ∀ c j', j' < j → EmittedAt r c j' → l.slot < c.slot →
      BallotAbove r l.target.root c)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) {aq : Node} {dq : Node → Prop}
    (hqd : q.walkDomain = some (aq, dq)) {x : Node}
    (hFx : Extends q.frame ⟨q.frame.F.root, .pending⟩ x)
    (hxl : Extends q.frame x ⟨l.target.root, .pending⟩) : dq x := by
  classical
  have hΔ := r.1.ΔAC_pos
  set v := r.2.key a.signer with hv_def
  have hcoh := heldBlocks_coherent hv hnc
  have hinjH : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono honestBlocks_subset_held
  have hjl := emittedAt_lt_length hv ha
  obtain ⟨p0, hp0, hpe, hph⟩ := emittedAt_iff.mp ha
  have htime := (head_cast_sends hv hq hqa).2.1
  have hvh : r.2.point.HonestAt v (evtTime r j) := by rwa [(head_cast_sends hv hp0 hpe).2.1]
  have hqh : r.2.point.HonestAt v q.time := htime ▸ hvh
  have hjz' : evtTime r j ≤ z := hjz
  obtain ⟨st, hr, -, hf, hlo, hhi, -⟩ := Family.castStore_of_cast hq hqa
  obtain ⟨A, hA⟩ := castState_of_tally hv hq hqa
  obtain ⟨-, hKeep, hEnv, hObs⟩ := castState_keeps hA
  obtain ⟨-, -, -, -, -, -, hWI, -⟩ := castState_iff.mp hA
  have hStore := store_subset_honestBlocks hv hjl hvh
  have hHon : st.tree ⊆ HonestBlocks r := fun _ h => hStore (hhi h)
  have hheldS : ∀ B ∈ st.tree, B ∈ HeldBlocks r := fun _ h => mem_heldBlocks.mpr ⟨v, j + 1, hhi h⟩
  -- the output's block in the cast frame
  obtain ⟨-, -, -, -, -, hRootq, hFq, -⟩ := castFrame_facts hv hq hqa
  obtain ⟨B, hB, hBr, -⟩ := anc_of_extends hRootq hFq (hFx.trans hxl)
  obtain ⟨P, ⟨hP, hFP⟩, hPB⟩ := hf ▸ hB
  have hPr : P.root = l.target.root := (congrArg (fun X : Beacon _ => X.root) hPB).trans hBr
  have hFpre : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v j).node.fg.F P :=
    Goldilocks.Anc.mono hStore ((cast_pre_finalized_anc hv hq hqa (st := st) hr hf hhi).trans
      (hFP.mono hhi))
  obtain ⟨Y, w, i, _, hi, hwh, hTw, hcut, hYhigh, hxc⟩ :=
    confLock_high_descendant hv hnc hD hb hbu hl
  have hTH : Y ∈ HonestBlocks r := store_subset_honestBlocks hv hi hwh hTw
  obtain ⟨Y', hY, hYr, hPY⟩ := anc_of_runExtends hv hnc (hHon hP) hPr hxc
  obtain rfl : Y' = Y := hinjH hY hTH hYr
  have hPw : P ∈ (Reads.atCut r w i).node.fg.tree := by
    by_cases h : P = Y'
    · exact h ▸ hTw
    · exact ((store_anc_of_held_anc hcoh (hPY.mono honestBlocks_subset_held) hTw).mem h).1
  have hx : ∃ x i, i ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime i) ∧
      P ∈ (Reads.atCut r x i).node.fg.tree ∧ r.2.cutTime i ≤ 4 * r.1.ΔAC * l.slot + r.1.ΔAC :=
    ⟨w, i, hi, hwh, hPw, hcut⟩
  have hTx : ∃ x i, i ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime i) ∧
      Y' ∈ (Reads.atCut r x i).node.fg.tree ∧ r.2.cutTime i ≤ 4 * r.1.ΔAC * l.slot + r.1.ΔAC :=
    ⟨w, i, hi, hwh, hTw, hcut⟩
  -- the family facts
  have hg : g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat) := (confLock_gst_le hv hb hl).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast (show l.slot ≤ a.slot - 1 by omega))
      (by positivity))
  have hnet := hD.reset.net
  have hFY := hFpre.trans hPY
  obtain ⟨kT, hkTj, hTk, -⟩ := line_stored_before_cast_freeze hv hnet hvh hjz' hq hqa hg hlt hTx hFY
  have hTst : Y' ∈ st.tree := hlo (fg_blocks_mono hv v hkTj hTk)
  have hPTst : st.Anc P Y' := storeAnc_of_held_anc hcoh hr hheldS
    (hPY.mono honestBlocks_subset_held) hTst
  have hF3 := committeeHonestHalf_of_healthy_gst hv hD.healthy (g_le_floor g _ (by positivity))
  have hTh := cast_high_of_highAt hv hnc (j := j) hr hhi hTst hYhigh
  -- the rows' lock sources are comparable with the output
  have hlines : ∀ L m, m ≤ j →
      HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) rh L m →
      RootsComparable r L.target.root P.root := by
    intro l' n' hn' hl'
    obtain ⟨hRS, ⟨R', hR', hR'r⟩, c', jc', hjc', hc', hcs', hlc'⟩ := highLock_counted hv hnc hD
      (by omega) ((cutTime_le hv (show n' ≤ j + 1 by omega) hjl).trans hjz) hl'
    rw [hPr]
    by_cases hsl : l'.slot ≤ l.slot
    · obtain ⟨v₀, e, p, rfl, hxe, hbe, hez, hon, -⟩ := confLock_iff.mp hl
      exact rootsComparable_of_nodesComparable hv hnc ⟨R', hR', hR'r⟩ ⟨P, hHon hP, hPr⟩
        (confirmation_resetSource_comparable hv hnc hD hb hxe hbe hez hon hRS hsl)
    · obtain ⟨Z, hZ, hZr, hRZ⟩ := anc_of_runExtends hv hnc hR' hR'r hlc'
      exact rootsComparable_of_common_ballot hcoh
        (ballotAbove_iff.mpr ⟨R', hR', hR'r, Z, hZ, hZr, hRZ⟩)
        (hprior c' jc' (by omega) hc' (by omega))
  have hA := attSourcedByLock_high hv hnc
    (highSourceFloor_of hv hnc hD hF3)
  have hrows := cast_rows_of_slot_start_proposal hv hnc hD (slotStart_block_own hv)
    (countedHonest_iff.mp (countedHonest_high hv hF3)) hA hq hqa hqh hjz' (by omega) hg hr hf
    hlo hhi hP hFP hlines
  have hW : (AC.walk (params (Reads.atCut r v j)) A q.frame q.time false).1.tallies.head?.bind
      Tally.walkDomain = some (aq, dq) := by
    rw [hWI]
    simp only [List.head?_cons, Option.bind_some]
    exact hqd
  exact cast_walk_domain_of_rows_supported hv hnc hnet hq hqa hvh hjz' hg hr hf hlo hhi hP hFP
    hFpre hlt hx hTst hPTst hFY hlt hTx hTh
    (hD.bound.certRows_before hv hjl hvh hr hhi) (countedBefore_high hv hF3)
    (fun Y hY att hatt h hH => hrows Y hY att hatt (h hH) hH) hlines hKeep hEnv hObs aq dq hW x hFx
    (show Extends q.frame x ⟨(eraseBlock P).root, .pending⟩ from hPr ▸ hxl)

set_option backward.isDefEq.respectTransparency false in
/-- **The recorded domain at a carried FULL or EMPTY confirmation output** (P2 for the status
carry, `StatusDomainInput` for the confirmation pseudo-locks in a drained run). Given that every
honest ballot of a later slot than a pseudo-lock, emitted by `z`, is above its beacon (`hBA`), and
the status carry of the earlier ballots (`StatusPrior`), the output `⟨P, st⟩` is in the recorded
walk domain of every later honest cast holding `P`: the frozen witness is the output's honest
supporter's target (high by the drain seed), above `P`'s child binding `st`, unless a high left
entry needs its row's reset-lock source, which then lies above that child too. -/
theorem statusDomainInput_confLock (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z b : Time} {u : Nat}
    (hD : DrainedFrom r g rh aR u z)
    (hb : max g 0 + 10 * r.1.ΔAC ≤ b) (hbu : 4 * r.1.ΔAC * u ≤ b + 1)
    (hBA : ∀ L n, ConfLock r b z (fun _ _ => True) L n → ∀ c j', EmittedAt r c j' →
      r.2.cutTime (j' + 1) ≤ z → L.slot < c.slot → BallotAbove r L.target.root c) :
    StatusDomainInput r (ConfLock r b z fun _ _ => True) z := by
  have hΔ := r.1.ΔAC_pos
  have hF3 := committeeHonestHalf_of_healthy_gst hv hD.healthy (g_le_floor g _ (by positivity))
  refine statusDomainInput_iff.mpr fun L n hL hst c j hc hjz hlt _ hprior q hq hqe hBf _ _ hd =>
    statusDomain_of_high_descendant hv hnc hD (refinedCountedBefore_confLock hv hnc hD hb)
      (fun _ _ hl => confLock_gst_le hv hb hl) (countedHonest_high hv hF3)
      (attSourcedByLock_high hv hnc (highSourceFloor_of hv hnc hD hF3)).byTime hL hst hc hjz hlt
      (fun K m hm hK => ?_) (confLock_high_descendant hv hnc hD hb hbu hL) hq hqe hBf hd
  have hjl := emittedAt_lt_length hv hc
  obtain ⟨hRS, hO, c', j', hj', hc', hcs', hKc⟩ := highLock_counted hv hnc hD (by omega)
    ((cutTime_le hv (show m ≤ j + 1 by omega) hjl).trans hjz) hK
  refine ⟨hO, ?_⟩
  by_cases hsl : K.slot ≤ L.slot
  · obtain ⟨v, e, p, rfl, hxe, hbe, hez, hon, -⟩ := confLock_iff.mp hL
    exact nodesComparable_iff.mpr (nodesComparable_iff.mp
      (confirmation_resetSource_comparable hv hnc hD hb hxe hbe hez hon hRS hsl)).symm
  · have hz' : r.2.cutTime (j' + 1) ≤ z := (cutTime_le hv (by omega) hjl).trans hjz
    exact nodesComparable_of_common hv hnc (statusPrior_iff.mp hprior L _ hL hst c' j' (by omega)
      hc' hz' (by omega) (hBA L _ hL c' j' hc' hz' (by omega))) hKc

end Consensus.EpbsGoldilocks

end

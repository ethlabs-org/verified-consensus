module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.OpeningProtection
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.SlottedConfirmation
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.ReadFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastRows
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PreDrainLow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FirstTransfer
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockExpiry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold

/-! # The opening batch's evidence on the healed path

`OpeningBatchInputHeads` is the `input` of `protectedPrefixAt_batch_targets`
(Healthy/ReadProtection) for one ready reader: at the reader's regular call at
`d = ts(B.slot) + 6Δ`, each pre-call lock live at the call has an indexed origin satisfying
`BatchOriginRulesHeads` or a target comparable with the opening, and the opening's line is
viable in the end-cut frame. `openingBatchInputHeads_of_drained` supplies it in a run drained at
the opening's slot:

* every live lock is comparable with the opening (`LiveLockOrigins`), which
  `liveLockOrigins_of_drained` reads off `locks_comparable_opening`: from the slotted lock tracer,
  the confirmation carry (`opening_confirmations_comparable`) and `preDrain_lock_below_opening`;
* the opening's line is viable, or the floor covers the opening, by `opening_viable_at_cut`. -/

public section

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

open Goldilocks Goldilocks.AC

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **Named input: the reader's live locks at the opening's regular call are comparable with it.**
At the reader's tick at `d = ts(B.slot) + 6Δ`, the target of every pre-call lock live at the call
is comparable with the opening. -/
def LiveLockOrigins (r : (epbsSystem ep V).Run) (B : Beacon (Fintype.card V)) (y : V) : Prop :=
  let t := slotStart r B.slot + 6 * r.1.ΔAC
  ∀ j, r.2.events[j]? = some (.tick y t) →
    ∀ l ∈ (Reads.atCut r y j).node.ac.locks,
      (Family.params (Reads.atCut r y j)).slot t ≤ l.expiry →
      CompatibleNodes r ⟨B.root, .pending⟩ l.target

/-- **The opening batch call's evidence, consumer form** (the `input` of
`protectedPrefixAt_batch_targets` for reader `y`): the floor at the deadline's end cut covers the
opening, or at the reader's regular call each live pre-call lock has an indexed origin satisfying
`BatchOriginRulesHeads`, and the opening's line is viable in the end-cut frame. -/
def OpeningBatchInputHeads (r : (epbsSystem ep V).Run) (g z : Time)
    (B : Beacon (Fintype.card V)) (y : V) : Prop :=
  let s := B.slot
  let x : Node := ⟨B.root, .pending⟩
  let t := slotStart r s + 6 * r.1.ΔAC
  let k := ((epbsSystem ep V).trace r).endCut t
  let L := Reads.atCut r y k
  let Ψ := Goldilocks.Node.frame L.node
  RunExtends r x ⟨Ψ.F.root, .pending⟩ ∨
  (∀ j e ℓ, r.2.events[j]? = some (.tick y t) →
    e.acPre = {(Reads.atCut r y j).node.ac with
      input := Blocks.encodeTxs (Model.mempool r.2.inbox y t)} →
    ℓ.frame = Goldilocks.Node.frame (Reads.atCut r y j).node →
    evtTime r j = t → (eventLog r y j)[0]? = some e →
    e.cut = .ac ℓ → ℓ.call = .tick →
    (∀ l ∈ (Reads.atCut r y j).node.ac.locks,
      (Family.params (Reads.atCut r y j)).slot t ≤ l.expiry →
      (∃ w, EventWithin r j w ∧ RunExtends r l.target w ∧
        BatchOriginRulesHeads r g z j s x w) ∨ CompatibleNodes r x l.target) ∧
    (B ∈ Ψ.tree ∧ ∀ C ∈ L.node.fg.tree, Ψ.Anc Ψ.F C → Ψ.Anc C B →
      C ∈ Ψ.viableTree L.node.fg.tree))

/-- **The batch half of opening protection, consumer form** (`protectedPrefixAt_batch_targets`). -/
theorem healed_opening_batch_heads (hclean : CleanRun r) {g aR z : Time} {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (margin : max g 0 + 4 * r.1.ΔAC ≤ evtTime r i)
    (deadline : evtTime r i + 6 * r.1.ΔAC ≤ z)
    (hD : DrainedFrom r g rh aR B.slot z)
    (unanimous : OpeningHeadUnanimous r B z)
    (input : ∀ y, ReadyRead ep r y (slotStart r B.slot + 6 * r.1.ΔAC) →
      OpeningBatchInputHeads r g z B y) :
    let d := slotStart r B.slot + 6 * r.1.ΔAC
    let x : Node := ⟨B.root, .pending⟩
    let tr := (epbsSystem ep V).trace r
    ∀ y, ReadyRead ep r y d → ProtectedPrefixAt r y (tr.endCut d) x := by
  intro d x tr y ready
  have htime := proposed_evtTime hB.1
  exact protectedPrefixAt_batch_targets hclean.1 hclean.2 hD.healthy (htime ▸ margin) ready
    (input y ready) hD.reset.net (htime ▸ deadline) hD.le_horizon hB.1
    (honestProposal_mem_honestBlocks hclean.1 hclean.2 hB (proposed_slot_pos hB.1))
    ((openingHeadUnanimous_iff r B z).mp unanimous)

/-- A target below a node comparable with `x` is comparable with `x`. -/
theorem compatible_of_below (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {x a b : Node} (h : CompatibleNodes r x b)
    (hab : RunExtends r a b) : CompatibleNodes r x a := by
  rcases h with hxb | hbx
  · exact nodesComparable_iff.mp (nodesComparable_of_common hv hnc hxb hab)
  · exact Or.inr (hab.trans hbx)

/-- **The reader's unexpired locks after the opening's deadline are comparable with the
opening.** At an honest cut `j` of `y` by `z`, every stored lock with expiry past the opening's
slot has its target comparable with `⟨B, PENDING⟩` in the run: its slotted origin
(`lockOrigin_slotted_held_atCut`) is comparable since the drain time
(`opening_confirmations_comparable`), and before it the lock is below the opening
(`preDrain_lock_below_opening`). -/
theorem locks_comparable_opening (hclean : CleanRun r) {g aR z : Time} {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (margin : max g 0 + 4 * r.1.ΔAC ≤ evtTime r i)
    (deadline : evtTime r i + 6 * r.1.ΔAC ≤ z)
    (hD : DrainedFrom r g rh aR B.slot z) (unanimous : OpeningHeadUnanimous r B z)
    {y : V} {j : Nat} (hjc : HonestCut r y j) (hjz : r.2.cutTime j ≤ z)
    {l : Lock} (hl : l ∈ (Reads.atCut r y j).node.ac.locks) (hexp : B.slot + 1 ≤ l.expiry) :
    CompatibleNodes r ⟨B.root, .pending⟩ l.target := by
  have hv := hclean.1
  have hnc := hclean.2
  have hL : (0 : Time) < 4 * r.1.ΔAC := by linarith [r.1.ΔAC_pos]
  obtain ⟨i', hi', p, w, hsc, L, hL', hLs, hlL, hLw⟩ := lockOrigin_slotted_held_atCut hv j hjc l hl
  have hij : evtTime r i' ≤ r.2.cutTime j := cutTime_le hv (Nat.succ_le_of_lt hi') hjc.1
  have hon : r.2.point.HonestAt y (evtTime r i') :=
    fun hf => hjc.2 (r.2.point.faultyAt_mono hij hf)
  refine compatible_of_below hv hnc ?_ hlL
  rcases lt_or_ge (evtTime r i') (slotStart r (drainTime ep r aR)) with hpre | hpost
  · have hts := (slottedConfirmation_time hv hsc).1
    have hlt : l.slot < B.slot := by
      have h := lt_of_mul_lt_mul_left (hts.trans_lt hpre) hL.le
      exact (Int.ofNat_lt.mp h).trans_le hD.drain
    have hlo : B.slot + 1 ≤ l.slot + ep.k := hexp.trans (Family.lockExpiry_atCut r y j l hl)
    have hgk := gstSlot_add_le_of_drained hD
    have hcut : resetCut r g < evtTime r i' := (mul_lt_mul_of_pos_left (Int.ofNat_lt.mpr
      (show (max g 0 / (4 * r.1.ΔAC)).toNat + 3 < l.slot by omega)) hL).trans_le hts
    obtain ⟨F, hF, -⟩ := id hLw
    exact Or.inr (preDrain_lock_below_opening hclean hB margin deadline hD unanimous (l := L) hon
      hcut hpre.le (hLs ▸ hlo) (hLs ▸ hlt) (hLs ▸ hsc) rfl hL' ⟨F, hF, .refl⟩ hLw)
  · exact compatible_of_below hv hnc (opening_confirmations_comparable hclean hB margin deadline hD
      unanimous y i' p w l.slot hsc.confirmedEventAt hpost (hij.trans hjz) hon) hLw

/-- **`LiveLockOrigins` in a drained run**: a lock live at `d` expires past the opening's slot, so
it is comparable with the opening (`locks_comparable_opening`). -/
theorem liveLockOrigins_of_drained (hclean : CleanRun r) {g aR z : Time} {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (margin : max g 0 + 4 * r.1.ΔAC ≤ evtTime r i)
    (deadline : evtTime r i + 6 * r.1.ΔAC ≤ z)
    (hD : DrainedFrom r g rh aR B.slot z) (unanimous : OpeningHeadUnanimous r B z)
    {y : V} (ready : ReadyRead ep r y (slotStart r B.slot + 6 * r.1.ΔAC)) :
    LiveLockOrigins r B y := by
  intro j hev l hl hexp
  have hv := hclean.1
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
  have hjt : evtTime r j = slotStart r B.slot + 6 * r.1.ΔAC := evtTime_of_getElem hev
  rw [(batch_regularPhase (r := r) y j B.slot).1] at hexp
  have hyj : r.2.point.HonestAt y (evtTime r j) := hjt ▸ ready.2.2.1
  exact locks_comparable_opening hclean hB margin deadline hD unanimous
    (honestCut_of_le hv (Nat.le_succ j) ⟨hjl, hyj⟩)
    ((cutTime_le hv (Nat.le_succ j) hjl).trans
      (hjt.trans_le (proposed_evtTime hB.1 ▸ deadline))) hl hexp

/-- **The opening's line is viable after its deadline.** At an honest cut `k` by `z` of a reader
that ticked at or after `d = ts(B.slot) + 6Δ` before `k`, the floor covers the opening, or it is
below the opening, which is a viable block of the reader's frame. The reader's finalized tip is
comparable with `B` (`voterFinalized_comparable`), since every high lock is on `B`'s line: every
horizon-honest ballot from the opening's slot on extends it (`opening_carried`). When it is below
`B`, the block row relays `B` from its proposer to the reader's tick, and `B`'s line is viable
(`fg_line_viable_step`, `honestTargetsOnLine_of_drained'`, `hHigh_of_drained`). -/
theorem opening_viable_at_cut (hclean : CleanRun r) {g aR z : Time} {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (margin : max g 0 + 4 * r.1.ΔAC ≤ evtTime r i)
    (deadline : evtTime r i + 6 * r.1.ΔAC ≤ z)
    (hD : DrainedFrom r g rh aR B.slot z) (unanimous : OpeningHeadUnanimous r B z)
    {y : V} {k : Nat} (hk : HonestCut r y k) (hkz : r.2.cutTime k ≤ z) {jt : Nat} {t : Time}
    (hjt : r.2.events[jt]? = some (.tick y t)) (hjtk : jt < k)
    (ht : slotStart r B.slot + 6 * r.1.ΔAC ≤ t) :
    let Φ := Goldilocks.Node.frame (Reads.atCut r y k).node
    RunExtends r ⟨B.root, .pending⟩ ⟨Φ.F.root, .pending⟩ ∨
      Goldilocks.Anc (HonestBlocks r) Φ.F B ∧ B ∈ Φ.viableTree Φ.tree := by
  intro Φ
  have hv := hclean.1
  have hnc := hclean.2
  have : Nonempty V := ⟨y⟩
  have hΔ := r.1.ΔAC_pos
  have htime := proposed_evtTime hB.1
  have hs := proposed_slot_pos hB.1
  have hBH := honestProposal_mem_honestBlocks hv hnc hB hs
  -- a ballot of the opening's slot on `B`, and every later horizon-honest ballot on its line
  obtain ⟨a, j₀, ha, has, hat, hak⟩ := opening_cast_of_drained hclean hB (htime ▸ margin)
    (htime ▸ deadline) hD unanimous
  have haz : r.2.cutTime (j₀ + 1) ≤ z := by
    rw [htime] at deadline
    exact hak.trans (show slotStart r B.slot + r.1.ΔAC ≤ z by linarith)
  have hVoted : LineVotedBy r B z := lineVotedBy_iff.mpr ⟨a, j₀, ha, haz, has.ge,
    ballotAbove_iff.mpr ⟨B, hBH, rfl, B, hBH, (congrArg Node.root hat).symm, .refl⟩⟩
  have hLine : LineKeptByHonest r B z := lineKeptByHonest_iff.mpr
    fun c j hc _ hjz hle T hT hTr => Or.inr (honest_anc_of_runExtends hv hnc
      (opening_carried hclean hB margin deadline hD unanimous c j hc hle hjz) hBH rfl hT hTr)
  have hF := committeeHonestHalf_of_healthy_gst hv hD.healthy (g_le_floor g (4 * r.1.ΔAC)
    (by linarith))
  have hK := jointCarryStep_of_rowSources hv hnc (g := g) (rh := rh)
    (fun _ _ _ hdr _ => castRowSources_of_drained hv hnc hdr)
  have hHigh {w K} (hbk : B ∈ (Reads.atCut r w K).node.fg.tree) :
      rh + 1 ≤ ((Reads.atCut r w K).node.fg.σ B.root).h :=
    hHigh_of_drained hv hnc hD hF hK ha haz has.ge hBH (congrArg Node.root hat) hbk
  -- the proposer accepts `B` at the opening
  have hi : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hB.1.1).1
  have hx : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i) := fun hf =>
    hB.2 (r.2.point.faultyAt_mono (by rw [htime]; linarith) hf)
  have hBx := proposal_held_after hv hnc hB hs
  rcases voterFinalized_comparable hv hnc hD
      (attSourcedByLock_high hv hnc (highSourceFloor_of hv hnc hD hF)) hi hx hBx
      (Nat.lt_of_succ_le (hHigh hBx)) hk.1 hk.2 (fun l n hn hl => by
        have hnz := (cutTime_le hv hn hk.1).trans hkz
        exact rootsComparable_high hv hnc hD hBH hF hK hVoted hl (hn.trans hk.1) hnz
          fun c jc hc hcH hjc => lineKeptByHonest_iff.mp hLine c jc hc hcH
            ((cutTime_le hv hjc (hn.trans hk.1)).trans hnz)) with hBF | hFB
  · exact Or.inl (runExtends_pending_of_anc (honestChildBinds hv hnc) hBH hBF .pending)
  -- the block row relays `B` to the reader's tick
  have hjtt : evtTime r jt = t := evtTime_of_getElem hjt
  have hjtc : evtTime r jt ≤ r.2.cutTime k := cutTime_le hv hjtk hk.1
  have hdl : EpbsGoldilocks.deadline r y jt (max (evtTime r i) g) r.1.ΔAC ≤ evtTime r jt := by
    refine (Family.deadline_le (S := max g 0) fun j hj hR => ?_).trans ?_
    · have hjk : evtTime r j ≤ r.2.cutTime k := cutTime_le hv (hj.trans_lt hjtk) hk.1
      exact hD.reset.restart y j (fun hf => hk.2 (r.2.point.faultyAt_mono hjk hf)) hR
        (hjk.trans hkz)
    · rw [max_eq_left ((le_max_left g 0).trans (by linarith)), max_eq_left (by linarith), hjtt]
      linarith
  obtain ⟨k', hk', hacc, -⟩ := hD.reset.net.block _ i B hx
    (Or.inl (proposal_own_accept hv hnc hB hs).1) y jt
    (fun hf => hk.2 (r.2.point.faultyAt_mono hjtc hf)) (Family.tick_isCall hv hjt)
    (hjtc.trans hkz) hdl
    (((Family.F_anc_le hv y hjtk.le).mono (store_subset_honestBlocks hv hk.1 hk.2)).trans hFB)
  have hBk : B ∈ (Reads.atCut r y k).node.fg.tree :=
    Family.fg_blocks_mono hv y (hk'.trans_lt hjtk) (Family.accept_tree hv hacc)
  have hFBk := store_anc_of_held_anc (heldBlocks_coherent hv hnc)
    (hFB.mono honestBlocks_subset_held) hBk
  obtain ⟨-, -, W, -, hWv, hBW⟩ := fg_line_viable_step hv hD hBH k hk.1
    (honestTargetsOnLine_of_drained' hv hnc hD hBH hF hK hVoted hLine hk.1 hkz) y hk.2 B hBk hFBk
    .refl (hHigh hBk)
  exact Or.inr ⟨hFB, ⟨hBk, hFBk⟩, anc_toFrame hFBk, W, ⟨hWv.1, hWv.2.1⟩, hWv, hBW⟩

/-- **The opening batch's evidence in a drained run.** For a ready reader at the opening's regular
deadline, the consumer-form batch evidence holds, given the opening's HEAD unanimity and the
named input `LiveLockOrigins`: the opening's line is viable by `opening_viable_at_cut`. -/
theorem openingBatchInputHeads_of_drained (hclean : CleanRun r) {g aR z : Time} {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (margin : max g 0 + 4 * r.1.ΔAC ≤ evtTime r i)
    (deadline : evtTime r i + 6 * r.1.ΔAC ≤ z)
    (hD : DrainedFrom r g rh aR B.slot z) (unanimous : OpeningHeadUnanimous r B z)
    {y : V} (ready : ReadyRead ep r y (slotStart r B.slot + 6 * r.1.ΔAC))
    (origins : LiveLockOrigins r B y) :
    OpeningBatchInputHeads r g z B y := by
  have hv := hclean.1
  obtain ⟨j, -, -, hj, -, -, -, -, hev, -⟩ := batch_regularCall_at_endCut hv ready
  rcases opening_viable_at_cut hclean hB margin deadline hD unanimous
      (honestCut_endCut_of_readyRead ready).1
      ((ready.readyCut_endCut hv).1.trans_le (proposed_evtTime hB.1 ▸ deadline)) hev
      (event_lt_endCut (List.getElem?_eq_some_iff.mp hev).1 hj.le) le_rfl with
    hcover | ⟨-, hBt, -, W, hW, hWv, hBW⟩
  · exact Or.inl hcover
  exact Or.inr fun j _ _ hev _ _ _ _ _ _ => ⟨fun l hl hexp => Or.inr (origins j hev l hl hexp),
    hBt, fun C hC hFC hCB => ⟨hC, hFC, W, hW.1, hWv, hCB.trans hBW⟩⟩

end Consensus.EpbsGoldilocks

end

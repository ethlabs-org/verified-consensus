module
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Batch
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ViableLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusHonestCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusNoSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FirstTransfer
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastRows
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RegularSource
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.OldOrigin
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FastLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadReceipt
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold

/-! # The optimistic FULL read: the run side

G4(b) conjunct 3 reads `⟨b, FULL⟩` in the slot-`(b.slot + 1)` batch of a run drained at that slot.
The batch's prompt HEADs (`PromptHeads` for `⟨b, FULL⟩`) make every honest ballot of the slot
extend `⟨b, FULL⟩` (`promptBallot_runExtends`). One such ballot, cast by a seat honest at the
horizon (`exists_promptBallot`), carries every lock an honest node holds before the slot and that
is unexpired at it, at the level of nodes: high locks by the status carry
(`honestCarry_of_boundedHighSource`), slow locks by the slow-source carry
(`honestCarry_of_slow_drained_resetHigh`), and fast locks that are not high through the reset
seed, which every later honest ballot extends. Two refined ancestors of the ballot's target are
comparable, so these locks are comparable with every node the ballot's target extends
(`lock_comparable_of_ballot`), in particular `⟨b, FULL⟩`. The high joint locks held before the
end of the batch window are root-comparable with `b` (`rootsComparable_of_ballots`): older ones
through the beacon carry to the same ballot, those of the slot through their counted honest
ballot. Stock Goldilocks has no FULL status and no analogue. -/

public section

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The reset cut's slot is at least three slots before the reset signature's**: the reset
signature is after the reset cut (`ResetBound.cut_lt_reset`), which is three slots after the
GST's slot. -/
theorem drained_gstSlot_le {g aR : Time} {u : Nat} {z : Time} (hD : DrainedFrom r g rh aR u z) :
    (g / (4 * r.1.ΔAC)).toNat + 3 ≤ (aR / (4 * r.1.ΔAC)).toNat := by
  have ha := hD.bound.cut_lt_reset hD.reset.isReset
  have hΔ : 0 < 4 * r.1.ΔAC := by linarith [r.1.ΔAC_pos]
  have hq := Int.toNat_le_toNat (Int.ediv_le_ediv hΔ (le_max_left g 0))
  change 4 * r.1.ΔAC * ((((max g 0) / (4 * r.1.ΔAC)).toNat + 3 : Nat) : Time) < aR at ha
  have hb := (Int.le_ediv_iff_mul_le hΔ).mpr ((mul_comm _ _).trans_le ha.le)
  have hd := Int.toNat_le_toNat hb
  rw [Int.toNat_natCast] at hd
  omega

/-- **The drain slot is `2k + 5` slots after the reset signature's.** -/
theorem drained_resetSlot_le {g aR : Time} {u : Nat} {z : Time} (hD : DrainedFrom r g rh aR u z) :
    (aR / (4 * r.1.ΔAC)).toNat + 2 * ep.k + 5 ≤ u :=
  hD.drain

/-- **The GST of a drained run is before the previous slot's start.** -/
theorem gst_le_prevSlot_of_drained {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedFrom r g rh aR u z) : g ≤ 4 * r.1.ΔAC * ((u - 1 : Nat) : Int) := by
  have h4 : 0 < 4 * r.1.ΔAC := by linarith [r.1.ΔAC_pos]
  have h1 := drained_gstSlot_le hD
  have h2 := drained_resetSlot_le hD
  exact (g_lt_slot_start g _ h4).le.trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast (show (g / (4 * r.1.ΔAC)).toNat + 1 ≤ u - 1 by omega)) h4.le)

/-- **A ballot whose target extends a node of an honest block is above that block.** -/
theorem ballotAbove_of_runExtends_honest (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {b : Beacon (Fintype.card V)} (hb : b ∈ HonestBlocks r)
    {st : Status} {c : HeadVote (Fintype.card V)} (h : RunExtends r ⟨b.root, st⟩ c.target) :
    BallotAbove r b.root c := by
  obtain ⟨B₀, -, hext⟩ := runExtends_iff.mp h
  obtain ⟨C, hC, hCr, hbC⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, B₀, ∅⟩)
    ((heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held) hb hext
  exact ballotAbove_iff.mpr ⟨b, hb, rfl, C, hC, hCr, hbC⟩

/-- **Every honest ballot of a prompt batch's slot extends its candidate.** Under `PromptHeads`
for `x` at slot `s`, a ballot of slot `s` emitted by a seat honest at the horizon is the seat's
prompt vote (`honestEmitsOnce_of_run`), whose cast frame extends `x` to its target. -/
theorem promptBallot_runExtends (hv : (epbsSystem ep V).Valid r) {s : Nat} {x : Node}
    {requireArrival : Bool} (hPH : PromptHeads ep r s x requireArrival)
    (hH : 4 * r.1.ΔAC * s + 2 * r.1.ΔAC ≤ r.2.horizon)
    {c : HeadVote (Fintype.card V)} {j : Nat} (hc : EmittedAt r c j) (hcs : c.slot = s)
    (hch : r.2.point.HonestAt (r.2.key c.signer) r.2.horizon) : RunExtends r x c.target := by
  have hΔ := r.1.ΔAC_pos
  have hseat : c.signer ∈ r.2.sel (.c1 s) := hcs ▸ emittedAt_seated hv hc
  obtain ⟨i, u', o, a, -, hu', hsend, -, -, -, hka, has, q, hq, -, he, hqu, hext, -⟩ :=
    hPH c.signer hseat (fun hf => hch (r.2.point.faultyAt_mono hH hf))
  have hhq : r.2.point.HonestAt (r.2.key a.signer) q.time := by
    rw [hka, hqu]
    exact fun hf => hch (r.2.point.faultyAt_mono (by linarith) hf)
  have ha : EmittedAt r a i := emittedAt_iff.mpr ⟨q, hka ▸ hq, he, hhq⟩
  obtain rfl : c = a := honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) c a j i hc ha
    hka.symm (hcs.trans has.symm)
  have hev : ∃ ev : Model.Event V (Model.protoOf (epbsFamily ep) r.1).Object,
      r.2.events[i]? = some ev ∧ ev.time = u' := by
    rcases hsend with h | ⟨o', h⟩
    · exact ⟨_, h, rfl⟩
    · exact ⟨_, h, rfl⟩
  obtain ⟨ev, hev, hevt⟩ := hev
  have hi : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
  have htime : r.2.cutTime (i + 1) = u' := by
    have := evtTime_of_getElem hev
    rw [hevt] at this
    exact this
  have hvi : r.2.point.HonestAt (r.2.key c.signer) (r.2.cutTime (i + 1)) :=
    fun hf => hch (r.2.point.faultyAt_mono (by rw [htime]; linarith) hf)
  exact runExtends_of_tally hv hi hvi hq hext

open Classical in
/-- **A prompt batch has an honest ballot of its slot extending its candidate**, cast by a seat
honest at the horizon (one exists under the batch's fault bound) by the slot's first delay. -/
theorem exists_promptBallot (hv : (epbsSystem ep V).Valid r) {s den : Nat} (hden : 1 ≤ den)
    (hfb : HeadFaultBound ep r s den r.2.horizon) {x : Node}
    {requireArrival : Bool} (hPH : PromptHeads ep r s x requireArrival)
    (hH : 4 * r.1.ΔAC * s + 2 * r.1.ΔAC ≤ r.2.horizon) :
    ∃ c j, EmittedAt r c j ∧ c.slot = s ∧
      r.2.point.HonestAt (r.2.key c.signer) r.2.horizon ∧ RunExtends r x c.target := by
  have hΔ := r.1.ΔAC_pos
  let seats := (r.2.sel (.c1 s)).map r.2.key.toEmbedding
  have hne : (seats \ r.2.point.faultyAt r.2.horizon).Nonempty := by
    by_contra! h
    have hfb' : den * (seats ∩ r.2.point.faultyAt r.2.horizon).card < seats.card := hfb
    rw [Finset.inter_eq_left.mpr (Finset.sdiff_eq_empty_iff_subset.mp h)] at hfb'
    exact (not_lt_of_ge (Nat.le_mul_of_pos_left _ hden)) hfb'
  obtain ⟨w, hw⟩ := hne
  obtain ⟨hk, hhon⟩ := Finset.mem_sdiff.mp hw
  obtain ⟨k, hks, rfl⟩ := Finset.mem_map.mp hk
  obtain ⟨j, _, _, a, -, hu, -, -, -, -, hka, has, q, hq, -, he, hqu, -⟩ :=
    hPH k hks (fun hf => hhon (r.2.point.faultyAt_mono hH hf))
  have hhonq : r.2.point.HonestAt (r.2.key k) q.time := by
    rw [hqu]
    exact fun hf => hhon (r.2.point.faultyAt_mono (by linarith) hf)
  have ha : EmittedAt r a j := emittedAt_iff.mpr ⟨q, hka ▸ hq, he, hka ▸ hhonq⟩
  exact ⟨a, j, ha, has, hka ▸ hhon, promptBallot_runExtends hv hPH hH ha has (hka ▸ hhon)⟩

/-- **A recent lock of an earlier slot is carried by every honest ballot of a drained slot.** In a
run drained at `s`, a lock of a slot in `[s - k, s)` held at an honest cut of time at most `z` is
extended by the target of every ballot of slot `s` emitted by a seat honest at the horizon. A
high lock is carried by the status carry (`honestCarry_of_boundedHighSource`), a slow one by the
slow-source carry (`honestCarry_of_slow_drained_resetHigh`). A fast lock that is not high is below
the reset seed `⟨R, PENDING⟩`, `R` the target of the high lock behind the reset signature
(`highLock_of_signAt`), which every later honest ballot extends (`highCarry_of_drained`): its
counted honest ballot extends both, and the seed is not below the lock's target, which would then
be high (`highAt_of_runExtends`). -/
theorem lock_carried_of_drained_held (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {s : Nat}
    (hD : DrainedFrom r g rh aR s z) (hz : 4 * r.1.ΔAC * s + r.1.ΔAC ≤ z)
    {v : V} {n : Nat} (hn : n ≤ r.2.events.length) (hvn : r.2.point.HonestAt v (r.2.cutTime n))
    (hnz : r.2.cutTime n ≤ z) {l : Lock} (hl : l ∈ (Reads.atCut r v n).node.ac.locks)
    (hk : s - ep.k ≤ l.slot) (hls : l.slot < s) {c : HeadVote (Fintype.card V)} {j : Nat}
    (hc : EmittedAt r c j) (hcs : c.slot = s)
    (hch : r.2.point.HonestAt (r.2.key c.signer) r.2.horizon) :
    RunExtends r l.target c.target := by
  have hΔ := r.1.ΔAC_pos
  have h4 : 0 < 4 * r.1.ΔAC := by linarith
  have hfl := drained_gstSlot_le hD
  have hdr := drained_resetSlot_le hD
  have hjz : ∀ c j, EmittedAt r c j → c.slot = s → r.2.cutTime (j + 1) ≤ z :=
    fun c j hc hcs => (emittedAt_time hv hc).2.trans (by rw [hcs]; exact hz)
  by_cases hf : l.fast = true
  · by_cases hH : HighAt r rh l.target.root
    · have hL : HighSourceLock r ((g / (4 * r.1.ΔAC)).toNat + 2) rh l n :=
        highSourceLock_iff.mpr ⟨sourceLock_iff.mpr (Or.inr ⟨hn, v, hvn, hl, by omega⟩), hH⟩
      exact honestCarry_of_boundedHighSource hv hnc hD hL hn hnz hls hjz c j hc hcs hch
    -- the reset seed
    have hF3 := committeeHonestHalf_of_healthy_gst hv hD.healthy (g_le_floor g _ h4)
    have hK := jointCarryStep_of_rowSources hv hnc (g := g) (rh := rh)
      (fun _ _ _ hD _ => castRowSources_of_drained hv hnc hD)
    obtain ⟨y, i, att, hy, hs, hah, hia⟩ := hD.reset.isReset.1
    obtain ⟨l₀, hL₀, hl₀s, -⟩ := highLock_of_signAt hv hnc hD hF3 hs hy (by omega)
    have hi : i < r.2.events.length := by obtain ⟨_, hi, _⟩ := hs; exact hi
    have hiz : evtTime r i ≤ z := hia ▸ hD.reset.le
    rw [hia] at hl₀s
    have hcarry := highCarry_of_drained hv hnc hD hF3 hK l₀ (i + 1) hL₀ hi hiz
    have hbind := honestChildBinds hv hnc
    have seed : ∀ d e, EmittedAt r d e → r.2.cutTime (e + 1) ≤ z → l₀.slot < d.slot →
        RunExtends r ⟨l₀.target.root, .pending⟩ d.target := by
      intro d e hd hdz hlt
      obtain ⟨P, hP, hPr, U, _, hUr, hPU⟩ := ballotAbove_iff.mp (hcarry d e hd hdz hlt)
      have h := runExtends_pending_of_anc hbind hP hPU d.target.status
      rw [hPr, hUr] at h
      exact h
    -- the lock's counted honest ballot
    have hFk : CommitteeHonestHalf r (s - ep.k) :=
      committeeHonestHalf_of_healthy_gst hv hD.healthy ((g_lt_slot_start g _ h4).le.trans
        (mul_le_mul_of_nonneg_left
          (by exact_mod_cast (show (g / (4 * r.1.ΔAC)).toNat + 1 ≤ s - ep.k by omega)) h4.le))
    have hJ : JointLock r (s - ep.k) l n :=
      jointLock_iff.mpr (Or.inl (honestFastLock_iff.mpr ⟨hn, v, hvn, hl, hf, hk⟩))
    obtain ⟨-, a, e, he, ha, has, hext, -, -⟩ := refinedCountedBefore_of_run_horizon hv hFk l n hJ
    have hSa := seed a e ha ((cutTime_le hv (by omega) hn).trans hnz) (by omega)
    rcases nodesComparable_iff.mp (nodesComparable_of_common hv hnc hext hSa) with h | h
    · exact runExtends_trans h (seed c j hc (hjz c j hc hcs) (by omega))
    · exfalso
      obtain ⟨R₀, hRl, hRr⟩ := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v n)).2.2.1 l hl
      exact hH (highAt_of_runExtends hv hnc (highLock_iff.mp hL₀).2 (s := .pending) h hn hvn
        ⟨R₀, hRl, hRr⟩)
  · exact honestCarry_of_slow_drained_resetHigh hv hnc hD (σ := s - ep.k) (by omega)
      (sourceLock_iff.mpr (Or.inr ⟨hn, v, hvn, hl, hk⟩)) hnz (Bool.eq_false_of_not_eq_true hf)
      hls hjz c j hc hcs hch

/-- **A lock held before a drained slot is carried by every honest ballot of the slot**
(`lock_carried_of_drained_held` at a cut before `ts(s)`, where every lock is of a slot below `s`,
`lock_slot_lt_of_cut`). -/
theorem lock_carried_of_drained (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {s : Nat}
    (hD : DrainedFrom r g rh aR s z) (hz : 4 * r.1.ΔAC * s + r.1.ΔAC ≤ z)
    {v : V} {n : Nat} (hn : n ≤ r.2.events.length) (hvn : r.2.point.HonestAt v (r.2.cutTime n))
    (hts : r.2.cutTime n < slotStart r s) {l : Lock} (hl : l ∈ (Reads.atCut r v n).node.ac.locks)
    (hk : s - ep.k ≤ l.slot) {c : HeadVote (Fintype.card V)} {j : Nat} (hc : EmittedAt r c j)
    (hcs : c.slot = s) (hch : r.2.point.HonestAt (r.2.key c.signer) r.2.horizon) :
    RunExtends r l.target c.target :=
  lock_carried_of_drained_held hv hnc hD hz hn hvn
    (hts.le.trans (by have := r.1.ΔAC_pos; unfold slotStart; linarith)) hl hk
    (lock_slot_lt_of_cut hv hn hts hl) hc hcs hch

/-- **The high joint locks held by a cut before the slot after a drained slot are root-comparable
with a block that the slot's honest ballots are above.** In a run drained at `s`, let `c` be an
honest ballot of slot `s` emitted by `z`, above `P`, and let every ballot of slot `s` emitted
before cut `k` by a seat honest at the horizon be above `P`. A high joint lock of a slot below `s`
is carried to `c` (`highCarry_of_drained`); one of slot `s` or later is of slot `s` (it is held
before `ts(s + 1)`), and its counted honest ballot is above `P` (`countedBallot_joint`). -/
theorem rootsComparable_of_ballots (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {s : Nat}
    (hD : DrainedFrom r g rh aR s z) {P : Beacon (Fintype.card V)}
    {c : HeadVote (Fintype.card V)} {j : Nat} (hc : EmittedAt r c j) (hcs : c.slot = s)
    (hcz : r.2.cutTime (j + 1) ≤ z) (hcP : BallotAbove r P.root c) {k : Nat}
    (hkept : ∀ d e, EmittedAt r d e → r.2.point.HonestAt (r.2.key d.signer) r.2.horizon →
      d.slot = s → e < k → BallotAbove r P.root d)
    (hk : k ≤ r.2.events.length) (hkz : r.2.cutTime k ≤ z)
    (hks : r.2.cutTime k < slotStart r (s + 1)) :
    ∀ l n, n ≤ k → HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) rh l n →
      RootsComparable r l.target.root P.root := by
  have hΔ := r.1.ΔAC_pos
  have h4 : 0 < 4 * r.1.ΔAC := by linarith
  have hcoh := heldBlocks_coherent hv hnc
  have hF := committeeHonestHalf_of_healthy_gst hv hD.healthy (g_le_floor g _ h4)
  have hK := jointCarryStep_of_rowSources hv hnc (g := g) (rh := rh)
    (fun _ _ _ hD _ => castRowSources_of_drained hv hnc hD)
  intro l n hn hl
  by_cases hls : l.slot < s
  · exact rootsComparable_of_common_ballot hcoh (highCarry_of_drained hv hnc hD hF hK l n hl
      (hn.trans hk) ((cutTime_le hv hn hk).trans hkz) c j hc hcz (hcs ▸ hls)) hcP
  obtain ⟨d, e, he, hd, hds, hdl, hdH⟩ := countedBallot_joint hv hF (highLock_iff.mp hl).1
  have hlt : 4 * r.1.ΔAC * (d.slot : Int) < 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) :=
    (emittedAt_time hv hd).1.trans_lt ((cutTime_le hv (by omega) hk).trans_lt hks)
  have hds' : d.slot < s + 1 := by exact_mod_cast Int.lt_of_mul_lt_mul_left hlt h4.le
  exact rootsComparable_of_common_ballot hcoh hdl (hkept d e hd hdH (by omega) (by omega))

/-- **The prompt votes of a batch arrive in the window and extend its candidate.** Under
`PromptHeads` for `x` at slot `s`, the prompt vote of each seat of `Hn` (honest at
`ts(s) + 2Δ`) is in the full view of a reader ready at `ts(s) + 2Δ` at some time of
`[ts(s), ts(s) + 2Δ)`, and its target extends `x` (`runExtends_of_tally`). -/
theorem window_arrivals_extend (hv : (epbsSystem ep V).Valid r) {s : Nat} {x : Node}
    (hPH : PromptHeads ep r s x) {v : V}
    (hRR : ReadyRead ep r v (4 * r.1.ΔAC * s + 2 * r.1.ΔAC))
    (Hn : Finset (Fin (Fintype.card V))) (hHs : Hn ⊆ r.2.sel (.c1 s))
    (hHn : ∀ k ∈ Hn, r.2.point.HonestAt (r.2.key k) (4 * r.1.ΔAC * s + 2 * r.1.ΔAC)) :
    ∀ k ∈ Hn, ∃ a : HeadVote (Fintype.card V), a.signer = k ∧ RunExtends r x a.target ∧
      ∃ z, 4 * r.1.ΔAC * s ≤ z ∧ z < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC ∧
        a ∈ ((localAt ep r v z).node.ac.headView
          (Goldilocks.Node.frame (localAt ep r v z).node) s ⊤).support := by
  intro k hk
  have hΔ := r.1.ΔAC_pos
  obtain ⟨i, u', o, a, -, hu', hsend, -, -, -, hka, -, q, hq, -, -, -, hext, harr⟩ :=
    hPH k (hHs hk) (hHn k hk)
  obtain ⟨z, hz₀, hz₁, hsup⟩ := harr rfl v hRR
  refine ⟨a, hka, ?_, z, hz₀, hz₁, hsup⟩
  have hev : ∃ ev : Model.Event V (Model.protoOf (epbsFamily ep) r.1).Object,
      r.2.events[i]? = some ev ∧ ev.time = u' := by
    rcases hsend with h | ⟨o', h⟩
    · exact ⟨_, h, rfl⟩
    · exact ⟨_, h, rfl⟩
  obtain ⟨ev, hev, hevt⟩ := hev
  have hi : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
  have htime : r.2.cutTime (i + 1) = u' := by
    have := evtTime_of_getElem hev
    rw [hevt] at this
    exact this
  have hvi : r.2.point.HonestAt (r.2.key k) (r.2.cutTime (i + 1)) :=
    fun hf => hHn k hk (r.2.point.faultyAt_mono (by rw [htime]; linarith) hf)
  exact runExtends_of_tally hv hi hvi hq hext

/-- **⟨b, FULL⟩ is in the domain of every sub-store of an honest read store, in the store's own
frame**, with `b`'s payload ready: the frame form of `full_domain_of_line` (OptimisticFull.lean),
for the domain premise of `onChain_of_window`. -/
theorem full_domain_frame_of_line (hv : (epbsSystem ep V).Valid r) {g a : Time} {u : Nat}
    {z : Time} (hD : DrainedFrom r g rh a u z) {b : Beacon (Fintype.card V)} {v : V} {k : Nat}
    (hvk : HonestCut r v k) (hTL : HonestTargetsOnLineBefore r (resetCut r g) rh b k)
    (hbk : b ∈ (Reads.atCut r v k).node.fg.tree)
    (hh : rh + 1 ≤ ((Reads.atCut r v k).node.fg.σ b.root).h)
    (hslot : ∀ Y ∈ (Reads.atCut r v k).node.fg.tree, Y.slot ≤ b.slot + 1)
    (L : Family.Local ep (Model.pubOf r.1))
    (st : Goldilocks.Store (Family.params L).toParams (Header (Fintype.card V)))
    (hst : st.Reachable (epbsAC (Family.params L)).genesisPayload)
    (hT : st.tree ⊆ (Reads.atCut r v k).node.fg.tree)
    (hx : ∃ X ∈ st.tree, X.root = b.root ∧ st.Anc st.F X)
    (A' : State (Fintype.card V)) (hR : ReadyPayload b A'.holds A'.sampled id) :
    AC.domain (Family.params L) A' st.toFrame st.toFrame.tree ⟨b.root, .full⟩ := by
  obtain ⟨hX, hFX, hXh, -⟩ := viableHead_of_line hv hD hvk hTL hbk hh hslot L st hst hT hx
  have frame_anc : ∀ {Y : Beacon (Fintype.card V)}, st.Anc st.F Y →
      st.toFrame.Anc st.toFrame.F Y := by
    intro Y h
    induction h with
    | refl => exact .refl
    | @tail Y C hFY hYC ih =>
      exact ih.tail ⟨⟨hYC.1, hFY⟩, ⟨hYC.2.1, hFY.tail hYC⟩, hYC.2.2⟩
  have hbt : b ∈ st.toFrame.tree := ⟨hX, hFX⟩
  exact ⟨b, ⟨hbt, frame_anc hFX, b, hbt, hXh, .refl⟩, rfl, Or.inr ⟨fun _ => hR, Or.inl hXh⟩⟩

end Consensus.EpbsGoldilocks

end

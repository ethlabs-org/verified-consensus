module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Inputs
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.TickRun
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReaderBatch
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RegularTallyNative
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadMajority
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadClock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.WalkDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Read
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.HeadReach
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadHeadWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net

/-! # A regular update adopts the block of the start

In a run that is sleepy from a start, let a reader be ready at `u`, at most four delays after its
update tick of a slot `m` at or after the start's (`t_m + 6Δ`). Then every read of it between the
tick and `u` covers the block of the start (`start_le_read_of_window`):

* every honest HEAD from the slot of the start on extends that block (`start_le_vote`), and every
  node confirmed from the start on is compatible with it (`SleepyFrom.compatible`);
* the reader's finalized block at the read is at or below such a node (`finalized_atCut`), so it is
  comparable with the block of the start, and covers that block if it is above;
* otherwise the update reads a strict honest majority above the block, so its result is above it
  (`ReadyUpdate.confirms_above`, stock `update_confirms_extended_from`). The result is not vetoed
  (`regular_not_vetoed`), so it is recorded (`tick_regular`), and later confirmations only move the
  record along the same line (`recordOrF_mono_of_compat`);
* the read's score view covers the block (`UpdateWindow.cover`), so the block is at or below the
  output head (`WalkTarget.head_of_cover`), and hence the confirmed read. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

variable {r : (epbsSystem ep V).Run} {st : Start}

/-- **The label of a confirmation event is at most its slot.** -/
theorem event_label_le (hv : (epbsSystem ep V).Valid r) {y : V} {j p ℓ : Nat} {x : Node}
    (hx : SlottedConfirmation r y j p ℓ x) : 4 * r.1.ΔAC * ℓ ≤ evtTime r j :=
  (slottedConfirmation_time hv hx).1

/-- **An honest regular result is not vetoed**: every live lock target is below a node confirmed
from the start on, and these agree. -/
theorem regular_not_vetoed (sleepy : SleepyFrom r st) (svc : ACService r st.gst r.2.horizon)
    {y : V} {k p m : Nat} {c : Node} (hσ : st.slot ≤ m) (hy : r.2.point.HonestAt y (evtTime r k))
    (ht : evtTime r k = updateTime r m)
    (hc : SlottedConfirmation r y k p m c) (hcΦ : ∃ X ∈
      (eraseFrame (Goldilocks.Node.frame (Reads.atCut r y k).node)).tree, X.root = c.root) :
    ¬ AC.veto (Family.params (Reads.atCut r y k)) (eraseState (Reads.atCut r y k).node.ac)
      (eraseFrame (Goldilocks.Node.frame (Reads.atCut r y k).node)) (evtTime r k) c := by
  have hkl := hc.event_lt_length
  have hcut : HonestCut r y k := honestCut_of_le sleepy.clean.1 (Nat.le_succ k) ⟨hkl, hy⟩
  obtain ⟨hT, hR, hFmem, hanch, -⟩ := Family.frame_wellFormed_atCut r y k
  have hpast : st.Past r (evtTime r k) := Start.past_iff.mpr (.inr (by
    have h1 := slotStart_le (E := r.1) (Nat.succ_le_succ hσ)
    rw [ht]
    unfold updateTime
    push_cast at h1 ⊢
    linarith [r.1.ΔAC_pos]))
  have hcmp := AC.anchor_comparable (sp := Family.params (Reads.atCut r y k))
    (A := eraseState (Reads.atCut r y k).node.ac) (t := evtTime r k) (hanch c hcΦ)
    (fun l hl => AC.live_comparable hR (fun l hl hlive hlΦ => by
      obtain ⟨x, hx, hlx⟩ := sleepy.live_lock_from hcut hpast hl hlive
      exact (sleepy.compatible_of_le svc hcut hx hlx (eventFrom_iff.mpr
        (.inr ⟨y, k, p, m, Nat.lt_succ_self k, hy, hσ, hc⟩))).imp
        (extends_frame_of_run sleepy.clean hcut hcΦ hlΦ)
        (extends_frame_of_run sleepy.clean hcut hlΦ hcΦ)) hl)
  exact fun hv' => hcmp.elim hv'.1 hv'.2

/-- **A reader ready within four delays after an update time ticks there and has joined.** -/
theorem update_tick (hv : (epbsSystem ep V).Valid r) {y : V} {u : Time} {m : Nat}
    (hy : ReadyRead ep r y u) (hdu : updateTime r m ≤ u)
    (hud : u ≤ updateTime r m + 4 * r.1.ΔAC) :
    ∃ k, r.2.events[k]? = some (.tick y (updateTime r m)) ∧
      AC.joined (Family.params (Reads.atCut r y k)) (eraseState (Reads.atCut r y k).node.ac)
        (updateTime r m) := by
  have hΔ := r.1.ΔAC_pos
  let d := updateTime r m
  have hd0 : 0 ≤ d := by unfold d updateTime; positivity
  have hc : (epbsSystem ep V).cDur (epbsContract ep) r = 19 * r.1.ΔAC := rfl
  have hawake : r.1.awake y d = true := hy.2.2.2 d (max_le hd0 (by rw [hc]; linarith)) hdu
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp
    (hv.tick_total y d hd0 (hdu.trans hy.2.1) (honestAt_of_le hdu hy.2.2.1) hawake)
  refine ⟨k, hk, ?_⟩
  have hkl := (List.getElem?_eq_some_iff.mp hk).1
  change (Reads.atCut r y k).node.ac.restartTime ≤ (((Family.params (Reads.atCut r y k)).ts
    (((Family.params (Reads.atCut r y k)).slot d : Nat) - 1 : Int) : Time) : WithBot Time)
  rw [slot_updateTime]
  refine (ready_restartTime hv hy hkl.le ((cutTime_le hv (Nat.le_succ k) hkl).trans
    ((time_of_tick hk).trans_le hdu))).trans (WithBot.coe_le_coe.mpr (max_le ?_ ?_))
  · change (0 : Int) ≤ 4 * r.1.ΔAC * (((m + 1 : Nat) : Int) - 1)
    push_cast; ring_nf; positivity
  · change u - 19 * r.1.ΔAC ≤ 4 * r.1.ΔAC * (((m + 1 : Nat) : Int) - 1)
    unfold updateTime at hud
    push_cast; linarith

/-- **The reader's update adopts the block of the start**, if its finalized block is below. -/
theorem update_adopts_start (sleepy : SleepyFrom r st) (svc : ACService r st.gst r.2.horizon)
    {y : V} {u : Time} {m : Nat} (hσ : st.slot ≤ m) (hy : ReadyRead ep r y u)
    (hdu : updateTime r m ≤ u) (hud : u ≤ updateTime r m + 4 * r.1.ΔAC) {k : Nat}
    (hk : r.2.events[k]? = some (.tick y (updateTime r m)))
    (hjoin : AC.joined (Family.params (Reads.atCut r y k)) (eraseState (Reads.atCut r y k).node.ac)
      (updateTime r m))
    (hFb : RunExtends r ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ st.node) :
    RunExtends r st.node (Reads.atCut r y (k + 1)).node.ac.latestConfirmed := by
  have U : ReadyUpdate r st y k m u := ⟨sleepy, svc, hσ, hk, hy, hdu, hud, hjoin⟩
  have hheads : ∀ a j, EmittedAt r a j → a.slot = m → RunExtends r st.node a.target :=
    fun a j hE ham => sleepy.start_le_vote svc hE (hσ.trans ham.ge)
  have hF := fun a j hE ham => hFb.trans (hheads a j hE ham)
  have hhon := frame_honest sleepy.clean.1 U.cut
  obtain ⟨-, -, hFm, -, -⟩ := Family.frame_wellFormed_atCut r y k
  -- the frame holds the block, since it holds an honest target above it
  obtain ⟨B, hB, hBr⟩ : ∃ B ∈ U.frame.tree, B.root = st.node.root := by
    obtain ⟨a, j, hE, ham, hv⟩ := honest_vote_exists sleepy y hσ (hdu.trans hy.2.1)
    obtain ⟨_, ⟨Z, hZ, rfl⟩, hZr⟩ := U.rooted (U.vote_arrives hE ham hv (hF a j hE ham))
    obtain ⟨-, X⟩ := extends_store_of_run sleepy.clean U.cut ⟨eraseBlock Z,
      by rw [storeFrame_tree]; exact ⟨Z, hZ.1, rfl⟩, hZr⟩ (hheads a j hE ham)
    exact (extends_frame_of_store sleepy.clean U.cut ⟨_, hFm, rfl⟩
      (extends_store_of_run sleepy.clean U.cut X hFb).1).2
  have hBF : U.frame.Anc U.frame.F B := by
    obtain ⟨C, ⟨hC, hFC⟩, rfl⟩ := hB
    exact anc_erase (Φ := (Reads.atCut r y k).node.fg.toFrame) (Goldilocks.Anc.restrict .refl hFC)
  obtain ⟨c, hc, hbc⟩ := U.confirms_above hF ⟨B, hB, hBF, hBr, Or.inl rfl⟩ fun a j hE ham ha =>
    extends_frame_of_run sleepy.clean U.cut ⟨B, hB, hBr⟩ (U.rooted ha) (hheads a j hE ham)
  have hbc' : RunExtends r st.node c :=
    ⟨B, hhon B hB, extends_mono (Ψ := ⟨HonestBlocks r, B, ∅⟩) hhon hbc⟩
  obtain ⟨⟨p, hp⟩, hrec⟩ := tick_regular r sleepy.clean.1 hk hjoin hc
  refine hbc'.trans (hrec ?_)
  rw [← U.time_eq]
  exact regular_not_vetoed sleepy svc hσ U.honest U.time_eq hp
    (root_of_extends ⟨B, hB, hBr⟩ hbc)

/-- **Every read in the window of an update from the slot of the start on covers the block of the
start.** -/
theorem start_le_read_of_window (sleepy : SleepyFrom r st) (svc : ACService r st.gst r.2.horizon)
    {y : V} {u : Time} {m g k : Nat} (hσ : st.slot ≤ m) (hy : ReadyRead ep r y u)
    (hdu : updateTime r m ≤ u) (hud : u ≤ updateTime r m + 4 * r.1.ΔAC)
    (hg : r.2.events[g]? = some (.tick y (updateTime r m)))
    (hjoin : AC.joined (Family.params (Reads.atCut r y g)) (eraseState (Reads.atCut r y g).node.ac)
      (updateTime r m)) (hgk : g < k) (hkl : k ≤ r.2.events.length) (hku : r.2.cutTime k ≤ u)
    (htime : updateTime r m ≤ (Reads.atCut r y k).time ∧
      (Reads.atCut r y k).time < updateTime r m + 4 * r.1.ΔAC) :
    RunExtends r st.node (confirmedReadAtCut r y k) := by
  have ⟨hv, hnc⟩ := sleepy.clean
  have hΔ := r.1.ΔAC_pos
  have W : UpdateWindow r y g m k u :=
    ⟨hg, hy, hdu, hud, hjoin, hgk, hkl, hku, htime.1, htime.2⟩
  have hcut := W.cut
  have hP : ∀ c, EventFrom r st k c → CompatibleNodes r c st.node :=
    fun c hc => sleepy.compatible svc hcut hc (.start (n := k))
  obtain ⟨c, hc, hFc⟩ := sleepy.finalized_atCut hcut
  have hself : RunExtends r st.node st.node := by
    rcases sleepy.compatible svc hcut (.start (n := k)) (.start (n := k)) with h | h <;> exact h
  rcases CompatibleNodes.below sleepy.clean (hP c hc).symm hFc with hbF | hFb
  · exact read_extends_of_cover hv hcut (readCoversAt_iff.mpr (.inl hbF))
  have hFg := (finalized_pending_runExtends hv hnc hgk.le hcut).trans hFb
  have hrec := update_adopts_start sleepy svc hσ hy hdu hud hg hjoin hFg
  -- the update happens after the slot of the start
  have hmT : 4 * r.1.ΔAC * (st.slot + 1 : Nat) ≤ updateTime r m := by
    have h1 := slotStart_le (E := r.1) (Nat.succ_le_succ hσ)
    unfold updateTime
    push_cast at h1 ⊢
    linarith
  -- later confirmations keep the block below the record, or finality passes it
  rcases recordOrF_mono_of_compat hv hnc (Nat.succ_le_of_lt hgk) hcut (Or.inl hrec)
      (fun k' hk' hk'k p x hx => nodesComparable_iff.mpr (hP x (EventFrom.of_past hv hk'k
        (honestCut_of_le hv hk'k hcut).2 hx (Start.past_iff.mpr (.inr (hmT.trans
          (time_of_tick hg ▸ evtTime_mono hv (Nat.le_of_succ_le hk') (hk'k.trans_le hkl))))))).symm)
    with hrecj | hfinj
  swap
  · exact read_extends_of_cover hv hcut (readCoversAt_iff.mpr (.inl hfinj))
  rcases recordCover_frame hv hnc hcut (Or.inr hrecj) (nodesComparable_iff.mpr (Or.inr hFb))
      (record_held_atCut hv y k) with hbF | ⟨hFb', hbrec⟩
  · exact read_extends_of_cover hv hcut (readCoversAt_iff.mpr (.inl hbF))
  obtain ⟨-, -, hFm, -⟩ := rawFrame_wellFormed r y k
  have hbΦ := root_of_extends ⟨_, hFm, rfl⟩ hFb'
  obtain ⟨X, hX, hXr⟩ := id hbΦ
  have T : WalkTarget r st y k st.node := ⟨sleepy, hcut,
    Start.past_iff.mpr (.inr (hmT.trans htime.1)), hself, hP,
    ⟨X, sleepy.viable_atCut hcut hX hXr hP hself, hXr, .inl rfl⟩, (absurd rfl ·)⟩
  exact read_extends_of_cover hv hcut (readCoversAt_iff.mpr (.inr ⟨hFb', hbrec, T.head_of_cover
    (W.cover sleepy svc (hσ.trans (Nat.le_succ m)) hFg hbΦ fun a j hE ham =>
      sleepy.start_le_vote svc hE (by omega))⟩))

/-- **Every ready read from the update of the start's slot on covers the block of the start.** -/
theorem start_le_confirmedRead (sleepy : SleepyFrom r st) (svc : ACService r st.gst r.2.horizon)
    {y : V} {u : Time} (hu : updateTime r st.slot ≤ u) (hy : ReadyRead ep r y u) :
    RunExtends r st.node (confirmedRead r y u) := by
  have hv := sleepy.clean.1
  have hΔ := r.1.ΔAC_pos
  have h4 : 0 < 4 * r.1.ΔAC := by linarith
  -- the latest update up to `u`: slot `m = slot(u − 6Δ)`
  let m : Nat := ((u - 6 * r.1.ΔAC) / (4 * r.1.ΔAC)).toNat
  have hu' : 4 * r.1.ΔAC * st.slot + 6 * r.1.ΔAC ≤ u := hu
  have hu6 : 0 ≤ u - 6 * r.1.ΔAC := by
    have : (0 : Time) ≤ 4 * r.1.ΔAC * st.slot := by positivity
    linarith
  have hm : (m : Int) = (u - 6 * r.1.ΔAC) / (4 * r.1.ΔAC) :=
    Int.toNat_of_nonneg (Int.ediv_nonneg hu6 h4.le)
  have hlo : 4 * r.1.ΔAC * m ≤ u - 6 * r.1.ΔAC := by
    rw [hm]; exact Int.mul_ediv_self_le h4.ne'
  have hhi : u - 6 * r.1.ΔAC < 4 * r.1.ΔAC * m + 4 * r.1.ΔAC := by
    rw [hm]
    have := Int.emod_lt_of_pos (u - 6 * r.1.ΔAC) h4
    have := Int.mul_ediv_add_emod (u - 6 * r.1.ΔAC) (4 * r.1.ΔAC)
    linarith
  have hσ : st.slot ≤ m := by
    by_contra hc
    have : (m : Int) + 1 ≤ st.slot := by exact_mod_cast Nat.lt_of_not_le hc
    nlinarith
  have hdu : updateTime r m ≤ u := by unfold updateTime; linarith
  have hud : u < updateTime r m + 4 * r.1.ΔAC := by unfold updateTime; linarith
  obtain ⟨g, hg, hjoin⟩ := update_tick hv hy hdu hud.le
  exact start_le_read_of_window sleepy svc hσ hy hdu hud.le hg hjoin
    (event_lt_endCut (List.getElem?_eq_some_iff.mp hg).1 (time_of_tick hg ▸ hdu))
    (Nat.findGreatest_le _) (cutTime_endCut_le hv hy.1) (readClock hv hg hdu hud)

end Consensus.EpbsGoldilocks

end

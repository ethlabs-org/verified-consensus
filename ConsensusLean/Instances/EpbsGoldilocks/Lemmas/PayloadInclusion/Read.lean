module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Line
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Inputs
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.TickRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Votes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedRows
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Adopt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotViable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadClock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadDomainProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadHeadWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReaderBatch
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule

public section

/-! # Every ready read covers the payload that the next slot voted for

Let every honest HEAD of slot `σ` be at or above FULL of a block `B` of an earlier slot, in a run
that is sleepy from a start at or below `B`. Then the confirmed read of every node that is ready
from the update of slot `σ` on is at or above FULL of `B`, if an honest node held the envelope of
`B` early enough (`VotedLine.confirms_full`). This follows `start_le_confirmedRead`, with two
differences: the votes extend a FULL node (`VotedLine.le_vote`), and the reader's walk chooses FULL
only with the payload in hand (`envelope_by_update`). -/

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
  {st : Start} {σ : Nat} {B : Beacon (Fintype.card V)}

/-- An honest node sends or admits an envelope that binds `B` by time `d`. -/
def EnvelopeBy (r : (epbsSystem ep V).Run) (B : Beacon (Fintype.card V)) (d : Time) : Prop :=
  ∃ v i P, SendOrAdmitAt r v i (.envelope P) ∧ r.2.point.HonestAt v (evtTime r i) ∧
    evtTime r i ≤ d ∧ P.Binds B id

namespace VotedLine

/-- **The reader's frame at its update of slot `m` holds `B`**, if its finalized block is below. -/
private theorem update_holds (h : VotedLine r st σ ⟨B.root, .full⟩) (hBH : B ∈ HonestBlocks r)
    {y : V} {u : Time} {m k : Nat} (hσ : σ ≤ m) (U : ReadyUpdate r st y k m u)
    (hFb : RunExtends r ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ ⟨B.root, .full⟩) :
    B ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree ∧ B ∈ U.frame.tree := by
  have hheads : ∀ a j, EmittedAt r a j → a.slot = m → RunExtends r ⟨B.root, .full⟩ a.target :=
    fun a j hE ham => h.le_vote hE (hσ.trans ham.ge)
  obtain ⟨-, -, hFm, -, -⟩ := Family.frame_wellFormed_atCut r y k
  obtain ⟨a, j, hE, ham, hv⟩ := honest_vote_exists h.run y U.start_le (U.le.trans U.ready.2.1)
  obtain ⟨_, ⟨Z, hZ, rfl⟩, hZr⟩ :=
    U.rooted (U.vote_arrives hE ham hv (hFb.trans (hheads a j hE ham)))
  obtain ⟨-, X⟩ := extends_store_of_run h.run.clean U.cut ⟨eraseBlock Z,
    by rw [storeFrame_tree]; exact ⟨Z, hZ.1, rfl⟩, hZr⟩ (hheads a j hE ham)
  obtain ⟨-, _, ⟨D, hD, rfl⟩, hDr⟩ := extends_frame_of_store h.run.clean U.cut ⟨_, hFm, rfl⟩
    (extends_store_of_run h.run.clean U.cut X hFb).1
  obtain ⟨hDH, hDe⟩ := store_honest_erased h.run.clean.1 U.cut hD.1
  obtain rfl : eraseBlock D = B := honestBlocks_root_inj h.run.clean hDH hBH hDr
  exact ⟨hDe.symm ▸ hD, D, hD, rfl⟩

/-- **The reader's update of slot `m` adopts FULL**, if its finalized block is below. -/
private theorem update_adopts (h : VotedLine r st σ ⟨B.root, .full⟩) (hBH : B ∈ HonestBlocks r)
    (hBσ : B.slot < σ) {y : V} {u : Time} {m : Nat} (hσ : σ ≤ m) (hy : ReadyRead ep r y u)
    (hdu : updateTime r m ≤ u) (hud : u ≤ updateTime r m + 4 * r.1.ΔAC) {k : Nat}
    (hk : r.2.events[k]? = some (.tick y (updateTime r m)))
    (hjoin : AC.joined (Family.params (Reads.atCut r y k)) (eraseState (Reads.atCut r y k).node.ac)
      (updateTime r m))
    (hFb : RunExtends r ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ ⟨B.root, .full⟩) :
    RunExtends r ⟨B.root, .full⟩ (Reads.atCut r y (k + 1)).node.ac.latestConfirmed := by
  have hstm : st.slot ≤ m := h.start_le.trans hσ
  have U : ReadyUpdate r st y k m u := ⟨h.run, h.service, hstm, hk, hy, hdu, hud, hjoin⟩
  have hheads : ∀ a j, EmittedAt r a j → a.slot = m → RunExtends r ⟨B.root, .full⟩ a.target :=
    fun a j hE ham => h.le_vote hE (hσ.trans ham.ge)
  have hF := fun a j hE ham => hFb.trans (hheads a j hE ham)
  have hhon := frame_honest h.run.clean.1 U.cut
  have hC := (h.update_holds hBH hσ U hFb).2
  have hCF : U.frame.Anc U.frame.F B := by
    obtain ⟨D, ⟨hD, hFD⟩, rfl⟩ := hC
    exact anc_erase (Φ := (Reads.atCut r y k).node.fg.toFrame) (Goldilocks.Anc.restrict .refl hFD)
  obtain ⟨c, hc, hbc⟩ := U.confirms_above hF (b := ⟨B.root, .full⟩)
    ⟨B, hC, hCF, rfl, Or.inr (hBσ.trans_le hσ)⟩ fun a j hE ham ha =>
      extends_frame_of_run h.run.clean U.cut ⟨B, hC, rfl⟩ (U.rooted ha) (hheads a j hE ham)
  have hbc' : RunExtends r ⟨B.root, .full⟩ c :=
    ⟨B, hhon B hC, extends_mono (Ψ := ⟨HonestBlocks r, B, ∅⟩) hhon hbc⟩
  obtain ⟨⟨p, hp⟩, hrec⟩ := tick_regular r h.run.clean.1 hk hjoin hc
  refine hbc'.trans (hrec ?_)
  rw [← U.time_eq]
  exact regular_not_vetoed h.run h.service hstm U.honest U.time_eq hp
    (root_of_extends ⟨B, hC, rfl⟩ hbc)

/-- **Every read in the window of the update of slot `m` covers FULL.** -/
private theorem le_read_of_window (h : VotedLine r st σ ⟨B.root, .full⟩) (hBH : B ∈ HonestBlocks r)
    (hBσ : B.slot < σ) (hstB : RunExtends r st.node ⟨B.root, .full⟩)
    (henv : EnvelopeBy r B (4 * r.1.ΔAC * σ + 5 * r.1.ΔAC))
    {y : V} {u : Time} {m g k : Nat} (hσ : σ ≤ m) (hy : ReadyRead ep r y u)
    (hdu : updateTime r m ≤ u) (hud : u ≤ updateTime r m + 4 * r.1.ΔAC)
    (hg : r.2.events[g]? = some (.tick y (updateTime r m)))
    (hjoin : AC.joined (Family.params (Reads.atCut r y g)) (eraseState (Reads.atCut r y g).node.ac)
      (updateTime r m)) (hgk : g < k) (hkl : k ≤ r.2.events.length) (hku : r.2.cutTime k ≤ u)
    (htime : updateTime r m ≤ (Reads.atCut r y k).time ∧
      (Reads.atCut r y k).time < updateTime r m + 4 * r.1.ΔAC) :
    RunExtends r ⟨B.root, .full⟩ (confirmedReadAtCut r y k) := by
  have hv := h.run.clean.1
  have hnc := h.run.clean.2
  have hΔ := r.1.ΔAC_pos
  have hstm : st.slot ≤ m := h.start_le.trans hσ
  have hcut : HonestCut r y k := ⟨hkl, fun hf => hy.2.2.1 (r.2.faultyAt_mono hku hf)⟩
  have hσm := slotStart_le (E := r.1) hσ
  have hH : 4 * r.1.ΔAC * σ + r.1.ΔAC ≤ r.2.horizon := by
    have := hdu.trans hy.2.1; unfold updateTime at this; linarith
  have hP : ∀ c, EventFrom r st k c → CompatibleNodes r c ⟨B.root, .full⟩ :=
    fun c hc => (h.compatible y hH hc).symm
  obtain ⟨c, hc, hFc⟩ := h.run.finalized_atCut hcut
  rcases CompatibleNodes.below h.run.clean (hP c hc).symm hFc with hbF | hFb
  · exact read_extends_of_cover hv hcut (readCoversAt_iff.mpr (.inl hbF))
  have hFg := (finalized_pending_runExtends hv hnc hgk.le hcut).trans hFb
  have hrec := h.update_adopts hBH hBσ hσ hy hdu hud hg hjoin hFg
  have hmT : 4 * r.1.ΔAC * (st.slot + 1 : Nat) ≤ updateTime r m := by
    have h1 := slotStart_le (E := r.1) (Nat.succ_le_succ hstm)
    unfold updateTime
    push_cast at h1 ⊢
    linarith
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
  obtain ⟨-, hinj, hFm, -⟩ := rawFrame_wellFormed r y k
  obtain ⟨X, hX, hXr⟩ := root_of_extends ⟨_, hFm, rfl⟩ hFb'
  have hXB : X = B := honestBlocks_root_inj h.run.clean (honestBlocks_of_cut hv hcut hX.1) hBH hXr
  subst hXB
  have hpast : st.Past r (Reads.atCut r y k).time :=
    Start.past_iff.mpr (.inr (hmT.trans htime.1))
  -- the reader holds the payload since the update
  have hready : ReadyPayload X (Reads.atCut r y k).node.ac.holds
      (Reads.atCut r y k).node.ac.sampled id := by
    obtain ⟨v, i, P, hs, hvh, hi, hPX⟩ := henv
    have U : ReadyUpdate r st y g m u := ⟨h.run, h.service, hstm, hg, hy, hdu, hud, hjoin⟩
    have hst := slotStart_le (E := r.1) hstm
    obtain ⟨p, hp⟩ := envelope_by_update h.run.clean h.service
      (by linarith [h.run.start.gst] : st.gst ≤ 4 * r.1.ΔAC * m + 5 * r.1.ΔAC) hg hy hdu hud hjoin
      hvh hs (by linarith) hPX (h.update_holds hBH hσ U hFg).1
    have hpk := envelope_mono r.2 hv y hgk.le hkl hp
    exact ⟨P, ⟨p, hpk⟩, hPX, envelope_stamped r.2 hv y hkl _ hpk⟩
  have hRk := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)).1
  have hterm : AC.domain (Family.params (Reads.atCut r y k)) (Reads.atCut r y k).node.ac
      (Goldilocks.Node.frame (Reads.atCut r y k).node)
      (Goldilocks.Node.frame (Reads.atCut r y k).node).tree ⟨X.root, .full⟩ :=
    ⟨X, h.run.viable_atCut hcut hX rfl hP hstB, rfl, Or.inr ⟨fun _ => hready,
      h.run.resolved_viable_from hcut hRk (fun _ h => h) (certRows_atCut h.run.1 h.run.fail hcut)
        hX.1 hX.2 (x := ⟨X.root, .full⟩) rfl (by simp) hP hstB⟩⟩
  have hslotk : m + 1 ≤ (Family.params (Reads.atCut r y k)).slot (Reads.atCut r y k).time := by
    have h0 : (0 : Time) ≤ (Reads.atCut r y k).time :=
      le_trans (by unfold updateTime; positivity) htime.1
    have := (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r y k)) h0
      ((m + 1 : Nat) : Int)).mp (by
        change 4 * r.1.ΔAC * ((m + 1 : Nat) : Int) ≤ _
        have := htime.1
        unfold updateTime at this
        push_cast
        linarith)
    exact_mod_cast this
  refine read_extends_of_cover hv hcut (readCoversAt_iff.mpr (.inr ⟨hFb', hbrec, ?_⟩))
  refine headRead_extends_of_update_window h.run h.service hg hy hdu hud hjoin hgk hkl hku hP hstB
    (hstm.trans (Nat.le_succ m)) hpast hFg ⟨X, hX, rfl⟩ (fun C hC s hs hCx => ?_)
    (fun a j hE ham => h.le_vote hE (by omega)) htime hterm
  obtain ⟨D, hD, hDr, hCD⟩ := anc_of_extends hinj hC hCx
  obtain rfl : D = X := hinj hD hX hDr
  have := (Goldilocks.Anc.slot_le (Goldilocks.Store.accepted_tree _ _ _ _ hRk).2.1
    (Goldilocks.Anc.mono (fun _ h => h.1) hCD)).1
  omega

/-- **Every read that is ready from the update of slot `σ` on covers FULL.** -/
theorem confirms_full (h : VotedLine r st σ ⟨B.root, .full⟩) (hBH : B ∈ HonestBlocks r)
    (hBσ : B.slot < σ) (hstB : RunExtends r st.node ⟨B.root, .full⟩)
    (henv : EnvelopeBy r B (4 * r.1.ΔAC * σ + 5 * r.1.ΔAC))
    {y : V} {u : Time} (hu : updateTime r σ ≤ u) (hy : ReadyRead ep r y u) :
    RunExtends r ⟨B.root, .full⟩ (confirmedRead r y u) := by
  have hv := h.run.clean.1
  have hΔ := r.1.ΔAC_pos
  have h4 : 0 < 4 * r.1.ΔAC := by linarith
  let m : Nat := ((u - 6 * r.1.ΔAC) / (4 * r.1.ΔAC)).toNat
  have hu' : 4 * r.1.ΔAC * σ + 6 * r.1.ΔAC ≤ u := hu
  have hu6 : 0 ≤ u - 6 * r.1.ΔAC := by
    have : (0 : Time) ≤ 4 * r.1.ΔAC * σ := by positivity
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
  have hσ : σ ≤ m := by
    by_contra hc
    have : (m : Int) + 1 ≤ σ := by exact_mod_cast Nat.lt_of_not_le hc
    nlinarith
  have hdu : updateTime r m ≤ u := by unfold updateTime; linarith
  have hud : u < updateTime r m + 4 * r.1.ΔAC := by unfold updateTime; linarith
  obtain ⟨g, hg, hjoin⟩ := update_tick hv hy hdu hud.le
  exact h.le_read_of_window hBH hBσ hstB henv hσ hy hdu hud.le hg hjoin
    (event_lt_endCut (List.getElem?_eq_some_iff.mp hg).1 (time_of_tick hg ▸ hdu))
    (Nat.findGreatest_le _) (cutTime_endCut_le hv hy.1) (readClock hv hg hdu hud)

end VotedLine

end Consensus.EpbsGoldilocks

end

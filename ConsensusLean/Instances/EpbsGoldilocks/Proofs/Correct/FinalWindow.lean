module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.StockStatements
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.HeldHeight
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimeStatements
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.FinalHeight
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Liveness
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Safety
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.Finalized
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Arming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.StockFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.QuorumFacts
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import Mathlib.Tactic.Ring
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadReceipt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGBudget
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Arithmetic.CoefficientAdapters

/-! # The final window of a healthy run: anchors that come in time finalize the first one -/

public section

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

open Blocks Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

namespace Correct

/-- Choose the proposal released at the given anchor duty, not a later
proposal with a more convenient height or parent. -/
private theorem final_anchor_of_ready {r : (epbsSystem ep V).Run} {s : Nat}
    (clean : CleanRun r) (hs : 0 < s) (horizon : slotStart r s + r.1.ΔAC ≤ r.2.horizon)
    (duty : HonestReadyIn r.2.point r.2.key (fun u => r.2.sel (.proposer u))
      s ((epbsSystem ep V).cDur (epbsContract ep) r) (slotStart r s) r.1.ΔAC) :
    ∃ i B, HonestProposal r i B ∧ B.slot = s ∧
      ReadyRead ep r (r.2.key B.proposer) (slotStart r B.slot) := by
  obtain ⟨⟨k, hk⟩, hready⟩ := duty
  obtain ⟨hready, hstay⟩ := hready k hk
  have hnonneg : 0 ≤ slotStart r s :=
    mul_nonneg (Int.mul_nonneg (by decide) r.1.ΔAC_pos.le) (Int.natCast_nonneg s)
  have hread : ReadyRead ep r (r.2.key k) (slotStart r s) :=
    ⟨hnonneg, (le_add_of_nonneg_right r.1.ΔAC_pos.le).trans horizon, hready⟩
  obtain ⟨i, B, hp, hkey, hslot⟩ := exists_proposed_of_ready hs hk clean.1 hread
  refine ⟨i, B, ⟨hp, ?_⟩, hslot, ?_⟩
  · rw [hkey, hslot]
    exact (min_eq_left horizon) ▸ hstay
  · simpa only [hkey, hslot] using hread

open Goldilocks FGProjection.RunCuts in
/-- The last acceptance of a window covers the fixed first anchor at every later ready
read, using the reader's actual deadline call and the drained horizon. -/
private theorem final_read_of_window {r : (epbsSystem ep V).Run} {g a z T : Time}
    {u i j : Nat} {y : V} {A D : Beacon (Fintype.card V)} (run : RunHealthy r g)
    (dr : DrainedFrom r g rh a u z) (prop : HonestProposal r i D)
    (accept : AcceptAt r (r.2.key D.proposer) i D)
    (hstart : max g 0 ≤ slotStart r D.slot) (hgen : D.root ≠ ep.genesisRoot)
    (call : IsCall r y j) (ht : evtTime r j = slotStart r D.slot + r.1.ΔAC)
    (hz : evtTime r j ≤ z) (hT : evtTime r j ≤ T) (ready : ReadyRead ep r y T)
    (hanc : ((Reads.atCut r (r.2.key D.proposer) (i + 1)).node.fg).Anc A D)
    (hfin : ProtocolBlocks.FinalizesAt
      (Reads.atCut r (r.2.key D.proposer) (i + 1)).node.fg A D) :
    ∃ status, OnChain ep r .finalized y T (eraseBlock A) status := by
  have hi : evtTime r i = slotStart r D.slot := proposed_time prop.1
  have hij : evtTime r i ≤ evtTime r j := by linarith only [hi, ht, r.1.ΔAC_pos]
  have hy : r.2.point.HonestAt y (evtTime r j) :=
    fun hf => ready.2.2.1 (r.2.faultyAt_mono hT hf)
  have hx : r.2.point.HonestAt (r.2.key D.proposer) (evtTime r i) :=
    fun hf => prop.2 (r.2.faultyAt_mono (hi ▸ le_add_of_nonneg_right r.1.ΔAC_pos.le) hf)
  have hn : 0 < (pubOf r.1).n := Fin.pos D.proposer
  have hnorm := final_relay_deadline_eq r dr run call hy hz (hi.symm ▸ hstart) (hi.symm ▸ ht)
  exact finalized_window_onChain hn run.clean dr.reset.net accept hx
    ((le_max_left g 0).trans (hi.symm ▸ hstart)) call hz hT (hi.symm ▸ ht) hnorm ready
    ((run.healthy.quorum hn).agree.mono ready.2.1) hgen hanc hfin

open Goldilocks in
/-- A released anchor that the proposer accepted is not the genesis block. -/
private theorem final_anchor_ne_genesis {r : (epbsSystem ep V).Run} {i : Nat}
    {B : Beacon (Fintype.card V)} (pos : 0 < B.slot)
    (accept : AcceptAt r (r.2.key B.proposer) i B) : B.root ≠ ep.genesisRoot := by
  intro he
  have hr := reachable_atCut (r := r) (r.2.key B.proposer) (i + 1)
  have hb := accepted_mem_post accept
  have hg := ProtocolBlocks.genesis_mem hr
  have eq := (Store.accepted_tree _ _ _ _ hr).2.1.1 hb hg (he.trans rfl)
  have hzero : B.slot = 0 := (congrArg Block.slot eq).trans rfl
  omega

/-- Later readiness implies honesty, not earlier readiness. Healthy participation
supplies the awake tick at the exact earlier relay time. -/
private theorem final_relay_call {r : (epbsSystem ep V).Run} {g t T : Time} {y : V}
    (run : RunHealthy r g) (ht : max g 0 ≤ t) (hT : t ≤ T) (ready : ReadyRead ep r y T) :
    ∃ j, IsCall r y j ∧ evtTime r j = t := by
  have hv : r.2.ExecutionValid := run.clean.1
  have hy : r.2.point.HonestAt y t := fun bad => ready.2.2.1 (r.2.faultyAt_mono hT bad)
  have hhor := hT.trans ready.2.1
  have haw := run.healthy.awake y t ht hhor hy
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp
    (hv.tick_total y t ((le_max_right g 0).trans ht) hhor hy haw)
  have hsel : r.2.ownKey y ∈ r.2.sel (.localDuty : Role) := by
    rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
    exact Finset.mem_univ _
  have hlog := eventLog_tick_first r y j t hj haw hsel
  refine ⟨j, ⟨(List.getElem?_eq_some_iff.mp hj).1, ?_⟩, ?_⟩
  · intro hn
    simp [hn] at hlog
  · simp [evtTime, Model.Run.cutTime, hj, Model.Event.time]

open Goldilocks in
/-- **The final windows of a healthy run**, from fixed proposals that come in time and their close
and acceptance evidence. -/
theorem anchorWindow_of_steps {r : (epbsSystem ep V).Run} {g : Time} {X : ℕ+} {L : Nat}
    (reset : AnyRule.ResetHealBudgetSupply ep V) (htimeout : HealTimeout ep)
    (run : RunHealthy r g) (led : RunLedInTime r L X g)
    (seed : ∀ rh a, FinalAnchorSeed r g rh a r.2.horizon)
    (transfer : ∀ rh a, ShortHorizonParentTransfer r g rh a r.2.horizon)
    (healed : ∀ rh a u, DrainedFrom r g rh a u r.2.horizon → HealedFrom r u r.2.horizon)
    (proposal : FinalProposalRows r) (rows : ∀ rh a, FinalCloseRows r g rh a r.2.horizon) :
    AnchorWindow r g X L := by
  classical
  refine anchorWindow_iff.2 fun s hs hpost hT hO => ?_
  have hΔ := r.1.ΔAC_pos
  have hstart : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s := by
    change max g 0 + ((epbsContract ep).params.heal .final X : Time) * r.1.ΔAC <
      slotStart r s at hpost
    have := ProtocolBlocks.ready_le_heal (g := g) r.1.ΔAC_pos (catchUp_lt_healCoeff ep X .final)
    linarith [r.1.ΔAC_pos]
  have mono {u v : Nat} (h : u ≤ v) : slotStart r u ≤ slotStart r v :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (Int.mul_nonneg (by decide) hΔ.le)
  have plus (u n : Nat) : slotStart r (u + n) = slotStart r u + 4 * r.1.ΔAC * n := by
    simp only [slotStart, Nat.cast_add, mul_add]
  generalize hOdef : {j | (j ≤ L ∧ j + 1 ≠ L) ∧ _} = O at hO
  have mem {j : Nat} (hj : j ∈ O) := (hOdef ▸ hj : j ∈ {j | (j ≤ L ∧ j + 1 ≠ L) ∧ _})
  have pick {j : Nat} (hj : j ∈ O) : ∃ i B, HonestProposal r i B ∧ B.slot = s + j ∧
      ReadyRead ep r (r.2.key B.proposer) (slotStart r B.slot) :=
    final_anchor_of_ready run.clean (by omega : 0 < s + j)
      ((add_le_add_left (mono (Nat.add_le_add_left (mem hj).1.1 s)) _).trans hT) (mem hj).2
  have h0 := hO.first
  have hex : ∀ j, ∃ i B, j ∈ O → HonestProposal r i B ∧ B.slot = s + j ∧
      ReadyRead ep r (r.2.key B.proposer) (slotStart r B.slot) := fun j => by
    by_cases hj : j ∈ O
    · obtain ⟨i, B, h⟩ := pick hj
      exact ⟨i, B, fun _ => h⟩
    · obtain ⟨i, B, -⟩ := pick h0
      exact ⟨i, B, fun h => absurd h hj⟩
  choose i Q hQ using hex
  -- the last leader of the window
  have hl : Nat.findGreatest (· ∈ O) L ∈ O :=
    Nat.findGreatest_spec (P := (· ∈ O)) (Nat.zero_le _) h0
  have hlO : ∀ j ∈ O, j ≤ Nat.findGreatest (· ∈ O) L := fun j hj =>
    Nat.le_findGreatest (mem hj).1.1 hj
  generalize Nat.findGreatest (· ∈ O) L = l at hl hlO
  have hlL := (mem hl).1
  have hf := ep.two_le_fgSlots
  obtain ⟨hA, hAs, hAr⟩ := hQ 0 h0
  rw [Nat.add_zero] at hAs
  have hbd := run.healthy.resetBound run.clean
    ((resetCut_le_heal X .final).trans hpost.le) (hAs ▸ hAr).2.2.1
  obtain ⟨a, i₀, P, hP, hPpos, hPg, hPA, hPdr, hAdr⟩ :=
    final_opening_before_anchor r reset htimeout run hbd led hpost hT le_rfl
  have drained {u : Nat} (hu : s ≤ u) : DrainedFrom r g (heldHeight r g) a u r.2.horizon :=
    { hAdr with
      margin := le_trans hAdr.margin (sub_le_sub_right (mono hu) _)
      drain := hAdr.drain.trans hu }
  have accepted {j : Nat} (hj : j ∈ O) :=
    proposal_own_accept run.clean.1 run.clean.2 (hQ j hj).1 (proposed_slot_pos (hQ j hj).1.1)
  have hle {j : Nat} (hj : j ∈ O) : slotStart r (s + j) ≤ r.2.horizon :=
    (mono (Nat.add_le_add_left (mem hj).1.1 s)).trans (by linarith only [hT, hΔ])
  have hlH : slotStart r (s + l) + r.1.ΔAC ≤ r.2.horizon :=
    (add_le_add_left (mono (Nat.add_le_add_left hlL.1 s)) _).trans hT
  obtain ⟨anc, fin⟩ := finalizesAt_of_own_accepts r run hAdr (transfer _ a)
    (healed _ a s hAdr) hO (fun j hj => (hQ j hj).1) (fun j hj => (hQ j hj).2.1) hl hlO (hle hl)
    (fun j hj hjl => by
      -- a neighbour of the last leader means that the window goes on for two more slots
      have h2 : l + 2 ≤ L := by have := (mem hj).1.2; omega
      have h := mono (show s + l + 2 ≤ s + L by omega)
      rw [plus] at h
      push_cast at h
      linarith only [h, hT, hΔ])
    (fun m hm n hn hmn p e he hc => by
      obtain ⟨hm1, hm2, -⟩ := hQ m hm
      obtain ⟨hn1, hn2, -⟩ := hQ n hn
      have hclose : slotStart r (Q m).slot + 6 * r.1.ΔAC ≤ r.2.horizon := by
        have h := (mono (show s + m + 2 ≤ s + n by omega)).trans (hle hn)
        rw [plus] at h
        rw [hm2]
        push_cast at h
        linarith only [h, hΔ]
      refine (final_adjacent_step_of_suppliers r run (hm2 ▸ drained (Nat.le_add_right s m))
        (transfer _ a) proposal (rows _ a) hm1 hn1 (by omega)
        (hstart.trans (mono (show s ≤ (Q m).slot by omega))) (accepted hm).1 (hn2 ▸ hle hn) ?_
        he hc).1
      exact (finalAnchorSeed_iff r g a r.2.horizon).mp (seed _ a)
        i₀ P (i m) (Q m) run hPdr hP hPpos hPg hm1 (by omega) hclose (accepted hm).1)
  obtain ⟨hD, hDs, -⟩ := hQ l hl
  have hda := (accepted hl).1
  have hDstart : max g 0 ≤ slotStart r (Q l).slot := by
    have := hstart.trans (mono (show s ≤ (Q l).slot by omega))
    linarith only [this, hΔ]
  have hrelay := hDstart.trans (le_add_of_nonneg_right hΔ.le)
  have hDt : evtTime r (i l) = slotStart r (Q l).slot := proposed_time hD.1
  refine ⟨i 0, Q 0, i l, Q l, hA, hAs, hD, by omega, by omega,
    final_anchor_ne_genesis (hAs ▸ hs) (accepted h0).1, hAs ▸ hAr,
    ⟨r.2.key (Q l).proposer, i l + 1, ⟨hda.1, fun hf => hD.2 (r.2.faultyAt_mono
      (hDt ▸ le_add_of_nonneg_right hΔ.le) hf)⟩, accepted_mem_post hda, anc, fin⟩, ?_⟩
  intro T hDT hTz y ready'
  replace hDT : slotStart r (Q l).slot + r.1.ΔAC ≤ T :=
    (add_le_add_left (mono (show (Q l).slot ≤ s + L by omega)) _).trans hDT
  obtain ⟨j', call, ht⟩ := final_relay_call run hrelay hDT ready'
  exact final_read_of_window run hAdr hD hda hDstart (final_anchor_ne_genesis (by omega) hda)
    call ht (ht.symm ▸ hDs.symm ▸ hlH) (ht.symm ▸ hDT) ready' anc fin

end Correct
end Consensus.EpbsGoldilocks

end

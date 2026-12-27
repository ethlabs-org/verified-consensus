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

/-! # Healthy liveness: ingress, a timely anchor, and the output-specific read -/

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
/-- The fourth acceptance covers the fixed first anchor at every later ready
read, using the reader's actual deadline call and the drained horizon. -/
private theorem final_read_of_window {r : (epbsSystem ep V).Run} {g a z T : Time}
    {u i j : Nat} {y : V} {A D : Beacon (Fintype.card V)} (run : RunHealthy r g)
    (dr : DrainedFrom r g rh a u z) (prop : HonestProposal r i D)
    (accept : AcceptAt r (r.2.key D.proposer) i D)
    (hstart : max g 0 ≤ slotStart r D.slot) (hgen : D.root ≠ ep.genesisRoot)
    (span : D.slot ≤ A.slot + ep.timeout)
    (call : IsCall r y j) (ht : evtTime r j = slotStart r D.slot + r.1.ΔAC)
    (hz : evtTime r j ≤ z) (hT : evtTime r j ≤ T) (ready : ReadyRead ep r y T)
    (hanc : ((Reads.atCut r (r.2.key D.proposer) (i + 1)).node.fg).Anc A D)
    (hheight : let st := (Reads.atCut r (r.2.key D.proposer) (i + 1)).node.fg
      (st.σ A.root).h + 3 ≤ (st.σ D.root).h) :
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
    ((run.healthy.quorum hn).agree.mono ready.2.1) hgen hanc hheight span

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
/-- **The final windows of a healthy run**, from four fixed proposals and their adjacent close and
acceptance evidence. -/
theorem anchorWindow_of_steps {r : (epbsSystem ep V).Run} {g : Time} {X : ℕ+}
    (reset : AnyRule.ResetHealBudgetSupply ep V) (htimeout : 3 * ep.fgSlots ≤ ep.timeout)
    (run : RunHealthy r g)
    (hp : let S := epbsSystem ep V; let K := epbsContract ep
      S.prog (epbsProgress ep V) K .final X (S.ready K g r) r.2.horizon r)
    (seed : ∀ rh a, FinalAnchorSeed r g rh a r.2.horizon)
    (transfer : ∀ rh a, ShortHorizonParentTransfer r g rh a r.2.horizon)
    (proposal : FinalProposalRows r) (rows : ∀ rh a, FinalCloseRows r g rh a r.2.horizon) :
    AnchorWindow r g X := by
  refine anchorWindow_iff.2 fun s hs hpost hT duties => ?_
  have hstart : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s := by
    change max g 0 +
      (↑(40 * ep.k + 28 * ep.timeout + 44 * (X : Nat) + 75) : Time) * r.1.ΔAC <
        slotStart r s at hpost
    have hbudget : (4 : Time) ≤ ↑(40 * ep.k + 28 * ep.timeout + 44 * (X : Nat) + 75) := by
      exact_mod_cast (show 4 ≤ 40 * ep.k + 28 * ep.timeout + 44 * (X : Nat) + 75 by omega)
    exact (add_le_add_right (mul_le_mul_of_nonneg_right hbudget r.1.ΔAC_pos.le) _).trans hpost.le
  have mono {u v : Nat} (h : u ≤ v) : slotStart r u ≤ slotStart r v :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (Int.mul_nonneg (by decide) r.1.ΔAC_pos.le)
  have pick (j : Nat) (hj : j ∈ [0, ep.fgSlots, 2 * ep.fgSlots, 3 * ep.fgSlots]) :
      ∃ i B, HonestProposal r i B ∧ B.slot = s + j ∧
        ReadyRead ep r (r.2.key B.proposer) (slotStart r B.slot) := by
    have hjle : j ≤ 3 * ep.fgSlots := by simp at hj; omega
    exact final_anchor_of_ready run.clean (by omega : 0 < s + j)
      ((add_le_add_left (mono (by omega : s + j ≤ s + 3 * ep.fgSlots)) _).trans hT)
      (duties j hj)
  obtain ⟨i, A, ha, hAs, hAr⟩ := pick 0 (by simp)
  rw [Nat.add_zero] at hAs
  obtain ⟨j, B, hb, hBs, -⟩ := pick ep.fgSlots (by simp)
  obtain ⟨k, C, hc, hCs, -⟩ := pick (2 * ep.fgSlots) (by simp)
  obtain ⟨l, D, hd, hDs, -⟩ := pick (3 * ep.fgSlots) (by simp)
  have hf := ep.two_le_fgSlots
  have hAB : A.slot < B.slot := by omega
  have hBC : B.slot < C.slot := by omega
  have hCD : C.slot + 2 ≤ D.slot := by omega
  have hAd : slotStart r (A.slot + 3 * ep.fgSlots) + r.1.ΔAC ≤ r.2.horizon := hAs ▸ hT
  have hDd : slotStart r D.slot + r.1.ΔAC ≤ r.2.horizon := hDs ▸ hT
  have hbd := run.healthy.resetBound run.clean
    ((resetCut_le_heal htimeout X .final).trans hpost.le) (hAs ▸ hAr).2.2.1
  obtain ⟨a, i₀, Q, hQ, hQpos, hQg, hQA, hQdr, hAdr⟩ :=
    final_opening_before_anchor r reset htimeout run hbd hp hpost hT le_rfl
  rw [← hAs] at hQA hAdr
  have drained {u : Nat} (hu : A.slot ≤ u) : DrainedFrom r g (heldHeight r g) a u r.2.horizon :=
    { hAdr with
      margin := le_trans hAdr.margin (sub_le_sub_right (mono hu) _)
      drain := hAdr.drain.trans hu }
  have accepted {u : Nat} {E : Beacon (Fintype.card V)} (hE : HonestProposal r u E)
      (hs : 0 < E.slot) := proposal_own_accept run.clean.1 run.clean.2 hE hs
  obtain ⟨haa, _⟩ := accepted ha (by omega)
  obtain ⟨hba, p, eB, _, heB, _, hcB⟩ := accepted hb (by omega)
  obtain ⟨hca, q, eC, _, heC, _, hcC⟩ := accepted hc (by omega)
  obtain ⟨hda, w, eD, _, heD, _, hcD⟩ := accepted hd (by omega)
  have hclose : slotStart r A.slot + 6 * r.1.ΔAC ≤ r.2.horizon := by
    have hm := mono (show A.slot + 2 ≤ A.slot + 3 * ep.fgSlots by omega)
    unfold slotStart at hm hAd ⊢
    push_cast at hm hAd
    linarith only [hm, hAd, r.1.ΔAC_pos]
  have hseed := (finalAnchorSeed_iff r g a r.2.horizon).mp (seed _ a)
    i₀ Q i A run hQdr hQ hQpos hQg ha hQA hclose haa
  have bound {u : Nat} (hu : u ≤ D.slot) : slotStart r u ≤ r.2.horizon :=
    (mono hu).trans (by linarith only [hDd, r.1.ΔAC_pos])
  have ready {u : Nat} (hu : s ≤ u) : max g 0 + 4 * r.1.ΔAC ≤ slotStart r u :=
    hstart.trans (mono hu)
  obtain ⟨h₁, hBs'⟩ := final_adjacent_step_of_suppliers r run hAdr (transfer _ a) proposal
    (rows _ a)
    ha hb (by omega) (ready (by omega)) haa (bound (by omega)) hseed heB hcB
  obtain ⟨h₂, hCs'⟩ := final_adjacent_step_of_suppliers r run (drained hAB.le)
    (transfer _ a) proposal (rows _ a) hb hc (by omega) (ready (by omega))
    hba (bound (by omega)) hBs' heC hcC
  obtain ⟨h₃, _⟩ := final_adjacent_step_of_suppliers r run (drained (by omega))
    (transfer _ a) proposal (rows _ a) hc hd (by omega) (ready (by omega))
    hca (bound le_rfl) hCs' heD hcD
  have hDstart : max g 0 ≤ slotStart r D.slot := by
    have := ready (show s ≤ D.slot by omega)
    linarith only [this, r.1.ΔAC_pos]
  have hrelay := hDstart.trans (le_add_of_nonneg_right r.1.ΔAC_pos.le)
  obtain ⟨anc, height⟩ := final_window_of_own_accepts r run hAdr (transfer _ a)
    ha hb hc hd le_rfl (by omega) (by omega) hCD (bound le_rfl) heB heC heD hcB hcC hcD h₁ h₂ h₃
  have hDt : evtTime r l = slotStart r D.slot := proposed_time hd.1
  refine ⟨i, A, l, D, ha, hAs, hd, hDs, final_anchor_ne_genesis (hAs ▸ hs) haa, hAs ▸ hAr,
    ⟨r.2.key D.proposer, l + 1, ⟨hda.1, fun hf => hd.2 (r.2.faultyAt_mono
      (hDt ▸ le_add_of_nonneg_right r.1.ΔAC_pos.le) hf)⟩, accepted_mem_post hda, anc, height⟩, ?_⟩
  intro T hDT hTz y ready'
  rw [← hDs] at hDT
  obtain ⟨j', call, ht⟩ := final_relay_call run hrelay hDT ready'
  exact final_read_of_window run hAdr hd hda hDstart (final_anchor_ne_genesis (by omega) hda)
    (by omega) call ht (ht.symm ▸ hDd) (ht.symm ▸ hDT) ready' anc height

set_option backward.isDefEq.respectTransparency false in
/-- **Transactions reach every output of a healthy run**, for any quorum rule. -/
theorem txLive_of_runHealthy (htimeout : 3 * ep.fgSlots ≤ ep.timeout)
    (reset : AnyRule.ResetHealBudgetSupply ep V) (healthy : AnyRule.HealthyReadPoint ep V)
    (localRead : LocalReadPoint ep V) {r : (epbsSystem ep V).Run} {g : Time} (run : RunHealthy r g)
    {cap : Capability} {out : Output} (hout : epbsSchema.output cap = some out) {X : ℕ+}
    (hp : (epbsSystem ep V).prog (epbsProgress ep V) (epbsContract ep) cap X
      ((epbsSystem ep V).ready (epbsContract ep) g r) r.2.horizon r) :
    ((epbsSystem ep V).trace r).TxLive ((epbsSystem ep V).cDur (epbsContract ep) r) out
      ((epbsSystem ep V).heal (epbsContract ep) cap X g r)
      ((epbsSystem ep V).lat (epbsContract ep) cap X r) := by
  have clean := run.clean
  have hv := clean.1
  intro x t d hx hd hh v hv'
  let S := epbsSystem ep V
  let K := epbsContract ep
  let heal := S.heal K cap X g r
  let first := max t heal
  have hΔ := r.1.ΔAC_pos
  have hK : max g 0 + 19 * r.1.ΔAC + 1 ≤ heal := by
    change max g 0 + 19 * r.1.ΔAC + 1 ≤ max g 0 +
      (↑(40 * ep.k + 28 * ep.timeout + 44 * (X : Nat) + 75) : Time) * r.1.ΔAC
    have hΔ1 : (1 : Time) ≤ r.1.ΔAC := hΔ
    have hcoef : (20 : Time) ≤ (↑(40 * ep.k + 28 * ep.timeout + 44 * (X : Nat) + 75) : Time) :=
      Int.ofNat_le.mpr (show (20 : Nat) ≤ 40 * ep.k + 28 * ep.timeout + 44 * (X : Nat) + 75 by
        omega)
    linarith [mul_le_mul_of_nonneg_right hcoef hΔ.le]
  have hfirst : max (S.ready K g r) 0 ≤ first := by
    have hheal : 0 ≤ heal := by linarith [le_max_right g 0]
    exact (max_le (by exact hK) hheal).trans (le_max_right t heal)
  have hlat : 0 ≤ S.lat K cap X r := mul_nonneg (Int.natCast_nonneg _) hΔ.le
  change first + r.1.ΔAC + S.lat K cap X r ≤ d at hd
  change d ≤ r.2.horizon at hh
  have henv : r.2.point.env.ΔAC = r.1.ΔAC := rfl
  have hvread : ReadyRead ep r v d := ⟨by linarith [le_max_right g 0, le_max_right t heal], hh, hv'⟩
  have hgh : g ≤ first := by linarith [le_max_left g 0, le_max_right t heal]
  have hx' : r.2.point.SubmittedToSome x first := by
    obtain ⟨w, u, hu, hut, hhon, haw, hm⟩ := hx
    exact ⟨w, u, hu, hut.trans (le_max_left t heal), hhon, haw, hm⟩
  by_cases hf : cap = .final
  · subst cap
    have ho : out = .finalized := (Option.some.inj hout).symm
    subst out
    let G : TimeGrid := ⟨4 * r.1.ΔAC, Int.mul_pos (by decide) hΔ⟩
    let p : Pattern := ⟨[0, ep.fgSlots, 2*ep.fgSlots, 3*ep.fgSlots], by simp⟩
    have hprog := hp
    change PatternRecurrence r.2.point r.2.key (fun s => r.2.sel (.proposer s)) G
      ⟨p, X, 1⟩ (S.cDur K r) (S.ready K g r) r.2.horizon at hprog
    have hgrid (j : Nat) : G.slotTime j = slotStart r j := by
      simp only [TimeGrid.slotTime, G, slotStart, mul_comm (↑j : Time) (4 * r.1.ΔAC)]
    have hlen : (⟨p, X, 1⟩ : Recurrence).len = (X : Nat) + 3*ep.fgSlots := by
      simp only [Recurrence.len, Pattern.span, p, List.foldr_cons, List.foldr_nil]
      omega
    have hbound :
        first + r.1.ΔAC + (↑((X : Nat) + 3*ep.fgSlots) : Time)*G.slotLen + r.1.ΔAC ≤ d := by
      change first + r.1.ΔAC + (↑(4*((X : Nat) + 3*ep.fgSlots) + 1) : Time)*r.1.ΔAC ≤ d at hd
      change first + r.1.ΔAC + (↑((X : Nat) + 3*ep.fgSlots) : Time)*(4*r.1.ΔAC) + r.1.ΔAC ≤ d
      push_cast at hd ⊢
      linarith only [hd]
    have hfit :
        first + r.1.ΔAC + (↑(⟨p, X, 1⟩ : Recurrence).len : Time)*G.slotLen ≤ r.2.horizon := by
      rw [hlen]
      linarith
    obtain ⟨s, hgt, hle, hgood⟩ := hprog (first+r.1.ΔAC) (by linarith) hfit hfit
    have hslot : 0 < s := by
      apply Nat.pos_of_ne_zero
      intro he
      rw [he, hgrid, slotStart, Nat.cast_zero, mul_zero] at hgt
      linarith [le_max_right g 0, le_max_right t heal]
    have hlast : slotStart r (s+3*ep.fgSlots) + r.1.ΔAC ≤ d := by
      rw [hgrid] at hle
      simp only [slotStart, G] at hle ⊢
      change first + r.1.ΔAC + (↑((X : Nat) + 3*ep.fgSlots) : Time)*(4*r.1.ΔAC) +
        r.1.ΔAC ≤ d at hbound
      push_cast at hbound ⊢
      linarith only [hle, hbound]
    rw [hgrid] at hgt
    obtain ⟨i, B, -, -, hB', hBs, -, -, _, hready, -, hread⟩ :=
      anchorWindow_iff.1 (healthy.finalized r g X htimeout run hp) s hslot
        (by linarith [le_max_right t heal]) (hlast.trans hh)
        (by intro j hj; simpa only [hgrid, Nat.cast_one, one_mul, henv] using hgood j hj)
    have hB := hB'.1
    obtain ⟨status, hm⟩ := hread d hlast hh v hvread
    have ht : evtTime r i = slotStart r s := by rw [proposed_time hB, hBs]; rfl
    have hBpos : 0 < B.slot := hBs ▸ hslot
    apply tx_mem_readAt_of_onChain (B := eraseBlock B) hBpos hm
    change x ∈ decodeTxs B.input
    rw [proposed_input hB hBpos, ht]
    exact tx_mem_mempool_of_ready run.healthy.sync hx' hgh hgt hready
  · have hcap : cap = .available ∨ cap = .stable := by cases cap <;> simp_all
    have ho : out = .confirmed := by
      rcases hcap with rfl | rfl <;> exact (Option.some.inj hout).symm
    subst out
    have hh' : heal ≤ r.2.horizon := by linarith [le_max_right t heal]
    have hprogress : S.prog (epbsProgress ep V) K cap X (S.ready K g r) heal r :=
      (epbsProgress ep V).mono le_rfl hh' hp
    obtain ⟨a, _, _, _, hdrained, _, j, C, hC, hCs, _, _, hCb⟩ :=
      reset r g cap X hcap htimeout run _ (run.healthy.resetBound clean (v := v) (t := d)
        ((resetCut_le_heal htimeout X cap).trans (by linarith [le_max_right t heal])) hvread.2.2.1)
        hprogress hh'
    obtain ⟨i, B, hB, hpos, ht, hready, hmargin, hinput⟩ :=
      nonfinal_proposal_window r hcap X hv hp
        (hfirst.trans (le_add_of_nonneg_right hΔ.le)) hd hh
    have htime : evtTime r i = slotStart r B.slot := proposed_time hB.1
    have hslot : C.slot ≤ B.slot := by
      apply Nat.le_of_not_gt
      intro hlt
      have h := mul_lt_mul_of_pos_left (Int.ofNat_lt.mpr hlt)
        (show (0 : Time) < 4*r.1.ΔAC by linarith)
      change slotStart r B.slot < slotStart r C.slot at h
      change slotStart r C.slot + 6*r.1.ΔAC + 2 ≤ heal at hCb
      linarith [le_max_right t heal]
    have hdr := hdrained B.slot d (hCs.trans hslot) (by linarith) hh
    have he := healthy.proposal r g _ a i B d clean hB hready hdr
      (by linarith [le_max_right t heal]) v d hmargin le_rfl hvread
    obtain ⟨status, hm⟩ := confirmed_proposal_onChain localRead clean hB.1 hvread he
    apply tx_mem_readAt_of_onChain hpos hm
    rw [hinput]
    exact tx_mem_mempool_of_ready run.healthy.sync hx' hgh ht hready

/-- **Healthy liveness at the stock rule** (`healthyLive`). -/
theorem healthyLive_of [ep.Stock] (htimeout : 3 * ep.fgSlots ≤ ep.timeout)
    (reset : AnyRule.ResetHealBudgetSupply ep V) (healthy : AnyRule.HealthyReadPoint ep V)
    (localRead : LocalReadPoint ep V) : HealthyLive ep V := by
  intro cap out hout X g r hv ⟨hs, hp⟩
  by_cases hc : (epbsSystem ep V).Excuse r
  · exact Or.inr hc
  · exact Or.inl (txLive_of_runHealthy htimeout reset healthy localRead
      (runHealthy_of_healthy ⟨hv, hc⟩ hs) hout hp)

end Correct
end Consensus.EpbsGoldilocks

end

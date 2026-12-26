module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Confirmed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Defs
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.StockStatements
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Continuation
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.PayloadInclusion
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Continuation.Regime
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Chain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Finalized
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Sleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.NonFraming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Read
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Genesis
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Adopt
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Main
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Continuation.CutRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.AnchorWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Realizable
import ConsensusLean.Lemmas.Model.Handover
import ConsensusLean.Lemmas.Model.OneRun
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

/-! # Transactions reach the ledgers through payloads, where good slots recur

`epbs_builder_live` proves `EpbsBuilderLive` (`Milestones/Statements/PayloadInclusion`): it takes
the first good slot that starts later than three delays after the submission and the start of the
claim. For the block `B` of that slot (`GoodBlock`):

* the confirmed ledger of every ready reader from ten delays after the slot start on lists the
  transaction, in a payload (`confirmed_sleepy`, `confirmed_handover`);
* the finalized ledger does from one final latency after the slot start on
  (`finalized_handover`). A finalized block is read without its own payload, so a later final block
  has to build on that of `B`, and every honest proposal after `B` does. This needs no more
  proposers after `B` than the certified guarantee needs after a submission.

The healthy claims hold from the heal point on. In all regimes the voting committees need an honest
majority and no more. What is open is an outage, in and after the window.

`payloadVoted_sleepy`, `payloadVoted_handover` and `payloadVoted_healthy` are about one slot and
ask nothing of its committee: the payload of an honest proposer that builds it itself comes out
with the block, and every ready member of the payload committee votes YES for it
(`PayloadVoted`). -/

namespace Consensus.EpbsGoldilocks

open Model Correct

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  {rho : Model.Run (epbsFamily ep) E}

/-- **In a sleepy run.** -/
theorem payloadVoted_sleepy [ep.Stock] (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision)
    (h : Sleepy (epbsLeaders ep) (epbsAdvert ep) rho) {i : Nat} {B : Beacon (Fintype.card V)} :
    let r : (epbsSystem ep V).Run := ⟨E, rho⟩
    Proposed ep r i B → ReadyRead ep r (rho.key B.proposer) (4 * E.ΔAC * B.slot) →
      rho.point.HonestAt (rho.key B.proposer) (4 * E.ΔAC * B.slot + E.ΔAC) →
      B.acPayload.bid.builder = B.proposer → PayloadVoted r B := by
  intro r hB hready hhold hown
  have hsl := (sleepy_iff (F := epbsFamily ep) (K := epbsAdvert ep) epbsLeaders_observes rho).2 h
  have hclean : CleanRun r := ⟨hv, hc⟩
  exact payloadVoted_of_sleepy sleepyRowInputs sleepyReadInputs (runSleepy_of_sleepy hclean hsl)
    hB hready hhold hown

/-- **From the heal point on in a run that hands over within its horizon**, if a leader pattern of
the available output recurs up to the heal point. -/
theorem payloadVoted_handover [ep.Stock] (ht : 3 * ep.fgSlots ≤ ep.timeout)
    (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision) {g T : Time}
    (h : Handover (epbsLeaders ep) (epbsAdvert ep) rho g T) (hT : T ≤ rho.horizon) {X : ℕ+}
    (hheal : healFrom (epbsAdvert ep) rho .available X g ≤ T)
    (hled : LedOn (epbsLeaders ep) (epbsAdvert ep) rho .available X
      (readyFrom (epbsAdvert ep) rho g) (healFrom (epbsAdvert ep) rho .available X g))
    {i : Nat} {B : Beacon (Fintype.card V)} :
    let r : (epbsSystem ep V).Run := ⟨E, rho⟩
    Proposed ep r i B → healFrom (epbsAdvert ep) rho .available X g ≤ 4 * E.ΔAC * B.slot →
      ReadyRead ep r (rho.key B.proposer) (4 * E.ΔAC * B.slot) →
      rho.point.HonestAt (rho.key B.proposer) (4 * E.ΔAC * B.slot + E.ΔAC) →
      B.acPayload.bid.builder = B.proposer → PayloadVoted r B := by
  intro r hB hs hready hhold hown
  have hΔ := E.ΔAC_pos
  obtain ⟨-, C, s, -, hsC, -, -, -, hsh, sleepy, svc⟩ :=
    exists_start (cap := .available) resetHealBudgetSupply ht hv hc h hT nofun hheal hled
  refine payloadVoted_from sleepyReadInputs sleepy svc hB ?_ hready hhold hown
  change 4 * E.ΔAC * (C.slot : Int) + 6 * E.ΔAC + 2 ≤ _ at hsh
  have hlt : 4 * E.ΔAC * (C.slot : Int) < 4 * E.ΔAC * B.slot := by linarith
  rw [hsC]
  exact_mod_cast lt_of_mul_lt_mul_left hlt (by linarith : (0 : Int) ≤ 4 * E.ΔAC)

/-- What honest nodes see convicts only validators that are faulty by the horizon. -/
private theorem convictedBelow_of_faults (hv : rho.ExecutionValid) {α : ℚ}
    (hf : (rho.point.faultCount rho.horizon : ℚ) < α * Fintype.card V) : ConvictedBelow α rho := by
  classical
  intro u v i j hi hj _ _
  refine lt_of_le_of_lt ?_ hf
  refine Nat.cast_le.mpr (Finset.card_le_card fun x hx => ?_)
  obtain ⟨o, ho, o', ho', hs, hs', hcf⟩ := (by
    unfold Consensus.convicted at hx
    exact (Finset.mem_filter.mp hx).2 : rho.Slashable _ x)
  by_contra hH
  have released {w} (hw : w ∈ rho.ViewIdx u i ∪ rho.ViewIdx v j) (hsw : rho.signerOf w = some x) :
      ∃ k, w ∈ rho.releasesAt k := by
    have aux {y : V} {n : Nat} (hn : n ≤ rho.events.length) (hw : w ∈ rho.ViewIdx y n) :
        ∃ k, w ∈ rho.releasesAt k := by
      obtain ⟨k, -, -, -, hk⟩ := rho.signed_seen_released hv hn hw (fun hf => hH
        (rho.faultyAt_mono (((sysOf_laws epbsSchema (epbsFamily ep) V).trace ⟨E, rho⟩
          hv).cutTime_le_horizon n hn) hf)) hsw
      exact ⟨k, hk⟩
    exact hw.elim (aux hi) (aux hj)
  obtain ⟨k, hk⟩ := released ho hs
  obtain ⟨m, hm⟩ := released ho' hs'
  exact releases_not_conflict rho hv hk hm hcf

omit [DecidableEq V] in
/-- The heal point is after the ready point. -/
private theorem readyFrom_le_healFrom (ht : 3 * ep.fgSlots ≤ ep.timeout) (g : Time) (X : ℕ+) :
    readyFrom (epbsAdvert ep) rho g ≤ healFrom (epbsAdvert ep) rho .available X g := by
  have hΔ := E.ΔAC_pos
  have hk := resetCoeff_fits ep X .available ht
  have hc : (20 : Time) ≤ ((epbsContract ep).params.heal .available X : Time) := by
    exact_mod_cast (by omega : 20 ≤ (epbsContract ep).params.heal .available X)
  have hm := mul_le_mul_of_nonneg_right hc hΔ.le
  have h1 : (1 : Time) ≤ E.ΔAC := hΔ
  change max g 0 + 19 * E.ΔAC + 1 ≤
    max g 0 + ((epbsContract ep).params.heal .available X : Time) * E.ΔAC
  linarith

/-- **A healthy run hands over at its horizon**, if the heal point is within it. -/
theorem handover_of_healthy [ep.Stock] (ht : 3 * ep.fgSlots ≤ ep.timeout)
    (hv : rho.ExecutionValid) {g : Time}
    (h : Healthy (epbsLeaders ep) (epbsAdvert ep) rho g) {X : ℕ+}
    (hheal : healFrom (epbsAdvert ep) rho .available X g ≤ rho.horizon) :
    Handover (epbsLeaders ep) (epbsAdvert ep) rho g rho.horizon := by
  exact Handover.of_healthy h ((readyFrom_le_healFrom ht g X).trans hheal)
    (by change (1 / 3 : ℚ) ≤ 1 - 1 / 2; norm_num) (by change (1 / 2 : ℚ) ≤ 1 - 1 / 2; norm_num)
    (by change (1 / 2 : ℚ) ≤ 1 / 2; norm_num) (convictedBelow_of_faults hv h.2.1.1)

/-- **From the heal point on in a healthy run**, if a leader
pattern of the available output recurs up to the heal point. -/
theorem payloadVoted_healthy [ep.Stock] (ht : 3 * ep.fgSlots ≤ ep.timeout)
    (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision) {g : Time}
    (h : Healthy (epbsLeaders ep) (epbsAdvert ep) rho g) {X : ℕ+}
    (hled : LedOn (epbsLeaders ep) (epbsAdvert ep) rho .available X
      (readyFrom (epbsAdvert ep) rho g) (healFrom (epbsAdvert ep) rho .available X g))
    {i : Nat} {B : Beacon (Fintype.card V)} :
    let r : (epbsSystem ep V).Run := ⟨E, rho⟩
    Proposed ep r i B → healFrom (epbsAdvert ep) rho .available X g ≤ 4 * E.ΔAC * B.slot →
      ReadyRead ep r (rho.key B.proposer) (4 * E.ΔAC * B.slot) →
      rho.point.HonestAt (rho.key B.proposer) (4 * E.ΔAC * B.slot + E.ΔAC) →
      B.acPayload.bid.builder = B.proposer → PayloadVoted r B := by
  intro r hB hs hready hhold hown
  have hheal : healFrom (epbsAdvert ep) rho .available X g ≤ rho.horizon := hs.trans hready.2.1
  exact payloadVoted_handover ht hv hc (handover_of_healthy ht hv h hheal) le_rfl hheal hled hB hs
    hready hhold hown

/-! ### The payload is confirmed -/

omit [Fintype V] [DecidableEq V] in
/-- The start before the heal point is in an earlier slot than a block after it. -/
private theorem start_before {h : Time} {s t b : Nat} (hs : s = t)
    (hsh : 4 * E.ΔAC * (t : Int) + 6 * E.ΔAC + 2 ≤ h) (hb : h ≤ 4 * E.ΔAC * b) : s < b := by
  have hΔ := E.ΔAC_pos
  have hlt : 4 * E.ΔAC * (t : Int) < 4 * E.ΔAC * b := by linarith
  rw [hs]
  exact_mod_cast lt_of_mul_lt_mul_left hlt (by linarith : (0 : Int) ≤ 4 * E.ΔAC)

/-- **In a sleepy run, what was available for a good slot is in every ready confirmed ledger** from
ten delays after the slot start on. -/
theorem confirmed_sleepy [ep.Stock] (hv : rho.ExecutionValid) (hnc : ¬ rho.HashCollision)
    (h : Sleepy (epbsLeaders ep) (epbsAdvert ep) rho) {i : Nat} {B : Beacon (Fintype.card V)}
    {x : Tx} {y : V} {u : Time} :
    let r : (epbsSystem ep V).Run := ⟨E, rho⟩
    GoodBlock r i B → Available rho x B.slot → 4 * E.ΔAC * B.slot + 10 * E.ΔAC ≤ u →
      ReadyRead ep r y u → PayloadLists r .confirmed y u x := by
  intro r hB hx hu hy
  have hsl := (sleepy_iff (F := epbsFamily ep) (K := epbsAdvert ep) epbsLeaders_observes rho).2 h
  have hclean : CleanRun r := ⟨hv, hnc⟩
  exact hB.lists sleepyReadInputs (runSleepy_of_sleepy hclean hsl).fromGenesis
    (sleepyRowInputs.service r hv hnc hsl) hB.pos hx hu hy

/-- **The same from the heal point on in a run that hands over within its horizon**, if a leader
pattern of the available output recurs up to the heal point. -/
theorem confirmed_handover [ep.Stock] (ht : 3 * ep.fgSlots ≤ ep.timeout)
    (hv : rho.ExecutionValid) (hnc : ¬ rho.HashCollision) {g T : Time}
    (h : Handover (epbsLeaders ep) (epbsAdvert ep) rho g T) (hT : T ≤ rho.horizon) {X : ℕ+}
    (hheal : healFrom (epbsAdvert ep) rho .available X g ≤ T)
    (hled : LedOn (epbsLeaders ep) (epbsAdvert ep) rho .available X
      (readyFrom (epbsAdvert ep) rho g) (healFrom (epbsAdvert ep) rho .available X g))
    {i : Nat} {B : Beacon (Fintype.card V)} {x : Tx} {y : V} {u : Time} :
    let r : (epbsSystem ep V).Run := ⟨E, rho⟩
    GoodBlock r i B → healFrom (epbsAdvert ep) rho .available X g ≤ 4 * E.ΔAC * B.slot →
      Available rho x B.slot → 4 * E.ΔAC * B.slot + 10 * E.ΔAC ≤ u → ReadyRead ep r y u →
      PayloadLists r .confirmed y u x := by
  intro r hB hBg hx hu hy
  obtain ⟨-, C, st, -, hsC, -, -, -, hsh, sleepy, svc⟩ :=
    exists_start (cap := .available) resetHealBudgetSupply ht hv hnc h hT nofun hheal hled
  exact hB.lists sleepyReadInputs sleepy svc (start_before hsC hsh hBg) hx hu hy

/-! ### The payload is finalized -/

omit [DecidableEq V] in
/-- The leader pattern of the final output contains that of the available one. -/
private theorem led_available {g T q : Time} {X : ℕ+}
    (hled : LedOn (epbsLeaders ep) (epbsAdvert ep) rho .final X
      (readyFrom (epbsAdvert ep) rho g) T)
    (hq : healFrom (epbsAdvert ep) rho .available X g ≤ q)
    (hqT : q + delays rho ((epbsAdvert ep).params.latency .final X) ≤ T) (hT : T ≤ rho.horizon) :
    LedOn (epbsLeaders ep) (epbsAdvert ep) rho .available X
      (readyFrom (epbsAdvert ep) rho g) (healFrom (epbsAdvert ep) rho .available X g) := by
  have hΔ := E.ΔAC_pos
  let p : Blocks.Pattern := ⟨[0, ep.fgSlots, 2 * ep.fgSlots, 3 * ep.fgSlots], by simp⟩
  have hlen : (⟨p, X, 1⟩ : Blocks.Recurrence).len = (X : Nat) + 3 * ep.fgSlots := by
    simp only [Blocks.Recurrence.len, Blocks.Pattern.span, p, List.foldr_cons, List.foldr_nil]
    omega
  intro t ht0 hstop hhor
  change t + ((X : Nat) + 0 : Nat) * (4 * E.ΔAC) ≤ healFrom (epbsAdvert ep) rho .available X g
    at hstop
  have hfit : t + ((⟨p, X, 1⟩ : Blocks.Recurrence).len : Time) * (4 * E.ΔAC) ≤ T := by
    rw [hlen]
    change q + (4 * ((X : Nat) + 3 * ep.fgSlots) + 1 : Nat) * E.ΔAC ≤ T at hqT
    have h1 : 0 ≤ (((X : Nat) + 0 : Nat) : Time) * (4 * E.ΔAC) :=
      mul_nonneg (Int.natCast_nonneg _) (by linarith)
    push_cast at hqT ⊢
    linarith
  obtain ⟨s, h1, h2, h3⟩ := hled t ht0 hfit (hfit.trans hT)
  refine ⟨s, h1, h2, fun j hj => ?_⟩
  obtain rfl := List.mem_singleton.1 hj
  exact h3 0 List.mem_cons_self

/-- **The first final anchor after a time `q`**, in a run that hands over at `T`: some ready honest
proposer leads a slot that starts after `q`, and its block `A` is finalized at every ready reader
from one final latency after `q` on. -/
private theorem final_anchor [ep.Stock] (ht : 3 * ep.fgSlots ≤ ep.timeout)
    (hv : rho.ExecutionValid) (hnc : ¬ rho.HashCollision) {g T : Time}
    (h : Handover (epbsLeaders ep) (epbsAdvert ep) rho g T) (hT : T ≤ rho.horizon) {X : ℕ+}
    (hled : LedOn (epbsLeaders ep) (epbsAdvert ep) rho .final X
      (readyFrom (epbsAdvert ep) rho g) T) {q : Time}
    (hq : healFrom (epbsAdvert ep) rho .final X g ≤ q)
    (hqT : q + delays rho ((epbsAdvert ep).params.latency .final X) ≤ T) :
    let r : (epbsSystem ep V).Run := ⟨E, rho⟩
    ∃ i A, HonestProposal r i A ∧ q < 4 * E.ΔAC * A.slot ∧ 4 * E.ΔAC * A.slot + E.ΔAC ≤ T ∧
      ReadyRead ep r (rho.key A.proposer) (4 * E.ΔAC * A.slot) ∧
      ∀ y u, q + delays rho ((epbsAdvert ep).params.latency .final X) ≤ u → ReadyRead ep r y u →
        RunExtends r ⟨A.root, .pending⟩
          ⟨(Reads.atCut r y (((epbsSystem ep V).trace r).endCut u)).node.fg.F.root, .pending⟩ := by
  intro r
  have hΔ := E.ΔAC_pos
  have hv' : (epbsSystem ep V).Valid r := hv
  have hclean : CleanRun r := ⟨hv, hnc⟩
  let r' := cutAt r T
  have hq20 : max g 0 + 19 * E.ΔAC + 1 ≤ q := (readyFrom_le_healFrom (rho := rho) ht g X).trans hq
  have hlat : 0 ≤ delays rho ((epbsAdvert ep).params.latency .final X) :=
    mul_nonneg (Int.natCast_nonneg _) hΔ.le
  have h0 : 0 ≤ T := by linarith [le_max_right g 0]
  have run : RunHealthy r' g := runHealthy_cut hv hnc h h0 hT
  have hled' : LedOn (epbsLeaders ep) (epbsAdvert ep) (rho.upTo T) .final X
      (readyFrom (epbsAdvert ep) rho g) T := by
    have hp : (epbsSystem ep V).prog (epbsProgress ep V) (epbsContract ep) .final X
        ((epbsSystem ep V).ready (epbsContract ep) g r) T r := by
      rw [epbsLeaders_progress]; exact hled
    have hp' : (epbsSystem ep V).prog (epbsProgress ep V) (epbsContract ep) .final X
        ((epbsSystem ep V).ready (epbsContract ep) g r') T r' := by
      unfold System.prog at hp ⊢
      exact (epbsProgress ep V).shrink (p := r.2.point) hT hp
    rw [epbsLeaders_progress] at hp'
    exact hp'
  have window : AnchorWindow r' g X := healthyReadPoint.finalized r' g X ht run (by
    rw [epbsLeaders_progress]; exact hled')
  obtain ⟨-, s, hs0, hqs, hlast, hduty⟩ := anchor_slot (rho.upTo T) (X := X) hled' hq hqT
  obtain ⟨i, A, -, -, hA, hAs, -, -, -, hready, -, hread⟩ :=
    anchorWindow_iff.1 window s hs0 (hq.trans_lt hqs) (hlast.trans hqT) hduty
  subst hAs
  refine ⟨i, A, honestProposal_of_cut hv' hA, hqs, ?_, ⟨hready.1, hready.2.1.trans hT, hready.2.2⟩,
    fun y u hu hy => ?_⟩
  · refine le_trans (add_le_add_left (slotStart_le (E := E) (Nat.le_add_right _ _)) _)
      (hlast.trans hqT)
  let q' := q + delays rho ((epbsAdvert ep).params.latency .final X)
  have hy' : ReadyRead ep r' y q' := by
    have hyq : rho.point.HonestAt y q' := fun hf => hy.2.2.1 (rho.faultyAt_mono hu hf)
    refine ⟨by linarith [le_max_right g 0], hqT, hyq, fun t ht0 htq => ?_⟩
    refine h.healthy.2 y t ?_ (htq.trans hqT) fun hf => hyq (rho.faultyAt_mono htq hf)
    refine le_trans ?_ ht0
    refine le_max_of_le_right ?_
    change max g 0 ≤ q' - 19 * E.ΔAC - 1
    linarith
  obtain ⟨status, hon⟩ := hread q' hlast hqT y hy'
  obtain ⟨C, hC, hCA, hCF⟩ := onChain_held hon
  let j := ((epbsSystem ep V).trace r').endCut q'
  have hj : j ≤ r'.2.events.length := Nat.findGreatest_le _
  have hjr : j ≤ r.2.events.length := hj.trans (cutAt_length_le hv')
  have hjt : r.2.cutTime j ≤ q' :=
    (cutTime_cut hv' hj).symm.le.trans (cutTime_endCut_le (cutAt_valid hv' h0 hT) hy'.1)
  have hcut : HonestCut r y j := ⟨hjr, fun hf =>
    hy.2.2.1 (rho.faultyAt_mono (hjt.trans hu) hf)⟩
  have hcutu : HonestCut r y (((epbsSystem ep V).trace r).endCut u) := ⟨Nat.findGreatest_le _,
    fun hf => hy.2.2.1 (rho.faultyAt_mono (cutTime_endCut_le hv' hy.1) hf)⟩
  rw [atCut_cut hv' hj] at hC hCF
  have hsub : (Reads.atCut r y j).node.fg.tree ⊆ HonestBlocks r :=
    fun _ h => honestBlocks_of_cut hv' hcut h
  rw [← root_of_erase hCA]
  exact (runExtends_pending_of_anc (honestChildBinds hv' hclean.2) (hsub hC) (hCF.mono hsub)
    .pending).trans (finalized_pending_runExtends hv' hclean.2
      (Nat.le_findGreatest hjr (hjt.trans hu)) hcutu)

/-- **From the heal point on in a run that hands over within its horizon, what was available for a
good slot is in every ready finalized ledger** from one final latency after the slot start on. The
first of the four proposers that finalize leads a slot after `B`, and its block already builds on
the payload. The window must end by the hand-over. -/
theorem finalized_handover [ep.Stock] (ht : 3 * ep.fgSlots ≤ ep.timeout)
    (hv : rho.ExecutionValid) (hnc : ¬ rho.HashCollision) {g T : Time}
    (h : Handover (epbsLeaders ep) (epbsAdvert ep) rho g T) (hT : T ≤ rho.horizon) {X : ℕ+}
    (hled : LedOn (epbsLeaders ep) (epbsAdvert ep) rho .final X
      (readyFrom (epbsAdvert ep) rho g) T) {i : Nat} {B : Beacon (Fintype.card V)} {x : Tx} {y : V}
    {u : Time} :
    let r : (epbsSystem ep V).Run := ⟨E, rho⟩
    let done : Time := 4 * E.ΔAC * B.slot + delays rho ((epbsAdvert ep).params.latency .final X)
    GoodBlock r i B → healFrom (epbsAdvert ep) rho .final X g ≤ 4 * E.ΔAC * B.slot →
      Available rho x B.slot → done ≤ T → done ≤ u → ReadyRead ep r y u →
      PayloadLists r .finalized y u x := by
  intro r done hB hBg hx hdT hdu hy
  have hclean : CleanRun r := ⟨hv, hnc⟩
  have hΔ := E.ΔAC_pos
  have hlat : 9 * E.ΔAC ≤ delays rho ((epbsAdvert ep).params.latency .final X) := by
    have h1 : 9 ≤ 4 * ((X : Nat) + 3 * ep.fgSlots) + 1 := by have := ep.two_le_fgSlots; omega
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hΔ.le
  -- the start before `B`, and the votes for its payload
  obtain ⟨-, C, st, -, hsC, -, -, -, hsh, sleepy, svc⟩ :=
    exists_start (cap := .available) resetHealBudgetSupply ht hv hnc h hT nofun
      (hBg.trans (by linarith)) (led_available hled hBg hdT hT)
  have line := hB.line sleepyReadInputs sleepy svc (start_before hsC hsh hBg)
    (le_trans (by linarith) (hdT.trans hT))
  -- the first final anchor after `B` builds on the payload
  obtain ⟨j, A, hA, hAB, hAT, hAready, hfin⟩ := final_anchor ht hv hnc h hT hled hBg hdT
  have hslot : B.slot < A.slot := by
    exact_mod_cast lt_of_mul_lt_mul_left hAB (by linarith : (0 : Int) ≤ 4 * E.ΔAC)
  have hBA := line.le_proposal sleepyReadInputs hA hslot hslot hAready (hAT.trans hT)
  obtain ⟨D, hD, h0, -, hxD, hz⟩ := hB.builder.full hclean (hB.honest hclean) hB.pos.ne' hB.binds
    hx (hBA.trans (hfin y u hdu hy))
  exact payload_lists_finalized hclean hD h0 hy hz hxD

/-! ### Good slots recur -/

omit [DecidableEq V] in
/-- Four delays are a slot. -/
private theorem delays_slots (X : ℕ+) :
    delays rho (4 * X) = ((X : Nat) : Time) * (4 * E.ΔAC) := by
  change ((4 * (X : Nat) : Nat) : Time) * E.ΔAC = _
  push_cast; ring

/-- Good slots contain the leader pattern of the available output. -/
private theorem GoodSlotsOn.led {N : ℕ+} {a b b' : Time} (h : GoodSlotsOn rho N a b)
    (hb : b' ≤ b) : LedOn (epbsLeaders ep) (epbsAdvert ep) rho .available N a b' := by
  intro t ht hstop hhor
  have he : t + ((N : Nat) + 0 : Nat) * (4 * E.ΔAC) = t + delays rho (4 * N) := by
    rw [delays_slots]; rfl
  change t + ((N : Nat) + 0 : Nat) * (4 * E.ΔAC) ≤ _ at hstop hhor
  rw [he] at hstop hhor
  obtain ⟨s, h1, h2, h3, -⟩ := h t ht (hstop.trans hb) hhor
  have hs : (s : Time) * (4 * E.ΔAC) = 4 * E.ΔAC * s := mul_comm _ _
  refine ⟨s, h1.trans_eq hs.symm, hs.trans_le (h2.trans_eq (by rw [delays_slots]; rfl)),
    fun j hj => ?_⟩
  obtain rfl := List.mem_singleton.1 hj
  change Blocks.HonestReadyIn _ _ _ _ _ ((s : Time) * (4 * E.ΔAC)) _
  rw [hs]
  exact h3

/-- **The first good slot after `q`**, if one more delay fits in the run after its window. -/
private theorem GoodSlotsOn.block (hv : rho.ExecutionValid) {N : ℕ+} {a q : Time}
    (h : GoodSlotsOn rho N a rho.horizon) (ha : max a 0 ≤ q)
    (hq : q + delays rho (4 * N) + E.ΔAC ≤ rho.horizon) :
    let r : (epbsSystem ep V).Run := ⟨E, rho⟩
    ∃ i B, GoodBlock r i B ∧ q < 4 * E.ΔAC * B.slot ∧
      4 * E.ΔAC * B.slot ≤ q + delays rho (4 * N) := by
  intro r
  have hΔ := E.ΔAC_pos
  have hq0 : 0 ≤ q := (le_max_right a 0).trans ha
  have hfit : q + delays rho (4 * N) ≤ rho.horizon := by linarith
  obtain ⟨s, h1, h2, ⟨⟨k, hk⟩, hgood⟩, hblock, hc⟩ := h q ha hfit hfit
  have hs : 0 < s := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at h1; linarith
  obtain ⟨hready, hhold⟩ := hgood k hk
  have hread : ReadyRead ep r (rho.key k) (4 * E.ΔAC * s) :=
    ⟨hq0.trans h1.le, h2.trans hfit, hready⟩
  obtain ⟨i, B, hB, rfl, rfl, -⟩ := ready_proposer_proposes (r := r) hv hs hk hread
  have hd : delays rho 1 = E.ΔAC := by change ((1 : Nat) : Time) * E.ΔAC = _; simp
  rw [EnvPoint.lookAhead, hd, min_eq_left (by change _ ≤ rho.horizon; linarith)] at hhold
  obtain ⟨hbuild, hout⟩ := hblock B (by
    obtain ⟨htick, o, ho, it, hm, hauth, hBi⟩ := id hB
    exact ⟨_, _, o, it, B.proposer, ⟨i, .inl htick, ho⟩, hm, hauth,
      (congrArg Goldilocks.Block.slot hBi).symm, hBi⟩)
  exact ⟨i, B, ⟨hB, hread, hhold, hbuild, hout, hc⟩, h1, h2⟩

/-! ### The statement -/

/-- **ePBS Goldilocks is live where good slots recur.** -/
theorem epbs_builder_live : EpbsBuilderLive := by
  intro ep hq V _ _ E rho hs
  have : ep.Stock := ⟨hq⟩
  refine or_failure_of_valid hs fun hv hnc => ?_
  have hΔ := E.ΔAC_pos
  have add (m n : Nat) : delays rho (m + n) = delays rho m + (n : Time) * E.ΔAC := by
    change ((m + n : Nat) : Time) * E.ΔAC = (m : Time) * E.ΔAC + _
    push_cast; ring
  have pos (n : Nat) : 0 ≤ delays rho n := mul_nonneg (Int.natCast_nonneg _) hΔ.le
  refine ⟨fun N h hgood x t u hx hu huh y hy => ?_, fun ht N g h hgood x t u hx hu huh y hy => ?_,
    fun ht N X g h hgood hfin x t u hx hu huh y hy => ?_⟩
  · rw [add] at hu
    push_cast at hu
    have h0 := le_max_right t 0
    obtain ⟨i, B, hB, h1, h2⟩ := hgood.block hv (q := max t 0 + 3 * E.ΔAC)
      (by rw [max_self]; linarith) (by linarith)
    exact confirmed_sleepy hv hnc h hB ⟨t, hx, by linarith [le_max_left t 0]⟩ (by linarith)
      ⟨by linarith [pos (4 * N)], huh, hy⟩
  · rw [add] at hu
    push_cast at hu
    have hr := readyFrom_le_healFrom (rho := rho) ht g N
    have hr0 : 0 ≤ readyFrom (epbsAdvert ep) rho g := by
      change 0 ≤ max g 0 + 19 * E.ΔAC + 1
      linarith [le_max_right g 0]
    have h0 := le_max_right t (healFrom (epbsAdvert ep) rho .available N g)
    obtain ⟨i, B, hB, h1, h2⟩ := hgood.block hv
      (q := max t (healFrom (epbsAdvert ep) rho .available N g) + 3 * E.ΔAC)
      (by rw [max_eq_left hr0]; linarith) (by linarith)
    have hheal : healFrom (epbsAdvert ep) rho .available N g ≤ rho.horizon := by
      linarith [pos (4 * N)]
    exact confirmed_handover ht hv hnc (handover_of_healthy ht hv h hheal) le_rfl hheal
      (hgood.led hheal) hB (by linarith)
      ⟨t, hx, by linarith [le_max_left t (healFrom (epbsAdvert ep) rho .available N g)]⟩
      (by linarith) ⟨by linarith [pos (4 * N)], huh, hy⟩
  · have hD : delays rho (4 * (N + X + 3 * ep.fgSlots) + 3) =
        delays rho (4 * N) + delays rho ((epbsAdvert ep).params.latency .final X) +
          2 * E.ΔAC := by
      change _ = _ + delays rho (4 * ((X : Nat) + 3 * ep.fgSlots) + 1) + _
      rw [show 4 * ((N : Nat) + X + 3 * ep.fgSlots) + 3 =
        4 * N + (4 * ((X : Nat) + 3 * ep.fgSlots) + 1) + 2 by ring, add, add]
      push_cast
      rfl
    have hL : E.ΔAC ≤ delays rho ((epbsAdvert ep).params.latency .final X) := by
      change E.ΔAC ≤ delays rho (4 * ((X : Nat) + 3 * ep.fgSlots) + 1)
      rw [add, Nat.cast_one, one_mul]
      linarith [pos (4 * ((X : Nat) + 3 * ep.fgSlots))]
    rw [hD] at hu
    have hr : readyFrom (epbsAdvert ep) rho g ≤ healFrom (epbsAdvert ep) rho .final X g :=
      readyFrom_le_healFrom (rho := rho) ht g X
    have hr0 : 0 ≤ readyFrom (epbsAdvert ep) rho g := by
      change 0 ≤ max g 0 + 19 * E.ΔAC + 1
      linarith [le_max_right g 0]
    have h0 := le_max_right t (healFrom (epbsAdvert ep) rho .final X g)
    obtain ⟨i, B, hB, h1, h2⟩ := hgood.block hv
      (q := max t (healFrom (epbsAdvert ep) rho .final X g) + 3 * E.ΔAC)
      (by rw [max_eq_left hr0]; linarith) (by linarith)
    have hheal : healFrom (epbsAdvert ep) rho .available X g ≤ rho.horizon := by
      change healFrom (epbsAdvert ep) rho .final X g ≤ _
      linarith [pos (4 * N)]
    exact finalized_handover ht hv hnc (handover_of_healthy ht hv h hheal) le_rfl hfin hB
      (by linarith) ⟨t, hx, by linarith [le_max_left t (healFrom (epbsAdvert ep) rho .final X g)]⟩
      (by linarith) (by linarith) ⟨by linarith [pos (4 * N)], huh, hy⟩

end Consensus.EpbsGoldilocks

end

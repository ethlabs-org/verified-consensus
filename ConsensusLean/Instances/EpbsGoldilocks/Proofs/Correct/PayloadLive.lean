module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Confirmed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Continuation.Regime
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Chain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Finalized
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Read
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Genesis
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.AnchorWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Realizable
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.HealthyRows
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OfflineRows
import ConsensusLean.Lemmas.Blocks.Facts
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-! # Transactions reach the ledgers where good slots recur

Liveness of ePBS, for any quorum rule: take the first good slot that starts later than three delays
after the submission and the start of the claim. For the block `B` of that slot (`GoodBlock`):

* the confirmed ledger of every ready reader from ten delays after the slot start on lists the
  transaction (`txLive_sleepy`, `txLive_healthy`);
* the finalized ledger does from one final latency of `epbsAdvert` after the slot start on
  (`final_payload`). A finalized block is read without its own payload, so a later final block has
  to build on that of `B`, and every honest proposal after `B` does. This needs no more proposers
  after `B` than finalizing a block needs. -/

namespace Consensus.EpbsGoldilocks
open Model Correct

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  {rho : Model.Run (epbsFamily ep) E}

omit [DecidableEq V] in
private theorem delays_add (m n : Nat) :
    delays rho (m + n) = delays rho m + (n : Time) * E.ΔAC := by
  change ((m + n : Nat) : Time) * E.ΔAC = (m : Time) * E.ΔAC + _
  push_cast; ring

omit [DecidableEq V] in
private theorem delays_nonneg (n : Nat) : 0 ≤ delays rho n :=
  mul_nonneg (Int.natCast_nonneg _) E.ΔAC_pos.le

/-- **The first good slot after `q`**, if one more delay fits in the run after its window. -/
theorem GoodSlotsOn.block (hv : rho.ExecutionValid) {N : ℕ+} {a b q : Time}
    (h : GoodSlotsOn rho N a b) (ha : max a 0 ≤ q) (hb : q + delays rho (4 * N) ≤ b)
    (hq : q + delays rho (4 * N) + E.ΔAC ≤ rho.horizon) :
    let r : (epbsSystem ep V).Run := ⟨E, rho⟩
    ∃ i B, GoodBlock r i B ∧ q < 4 * E.ΔAC * B.slot ∧
      4 * E.ΔAC * B.slot ≤ q + delays rho (4 * N) := by
  intro r
  have hΔ := E.ΔAC_pos
  have hq0 : 0 ≤ q := (le_max_right a 0).trans ha
  have hfit : q + delays rho (4 * N) ≤ rho.horizon := by linarith
  obtain ⟨s, h1, h2, ⟨⟨k, hk⟩, hgood⟩, hblock, hc⟩ := h q ha hb hfit
  have hs : 0 < s := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at h1; linarith
  obtain ⟨hready, hhold⟩ := hgood k hk
  have hread : ReadyRead ep r (rho.key k) (4 * E.ΔAC * s) :=
    ⟨hq0.trans h1.le, h2.trans hfit, hready⟩
  obtain ⟨i, B, hB, rfl, rfl⟩ := ready_proposer_proposes (r := r) hv hs hk hread
  have hd : delays rho 1 = E.ΔAC := by change ((1 : Nat) : Time) * E.ΔAC = _; simp
  rw [EnvPoint.lookAhead, hd, min_eq_left (by change _ ≤ rho.horizon; linarith)] at hhold
  obtain ⟨hbuild, hout⟩ := hblock B (by
    obtain ⟨htick, o, ho, it, hm, hauth, hBi⟩ := id hB
    exact ⟨_, _, o, it, B.proposer, ⟨i, .inl htick, ho⟩, hm, hauth,
      (congrArg Goldilocks.Block.slot hBi).symm, hBi⟩)
  exact ⟨i, B, ⟨hB, hread, hhold, hbuild, hout, hc⟩, h1, h2⟩

/-- **Confirmed after a start**: in a run that is sleepy from `s`, which starts before `a`, what is
submitted reaches the confirmed ledger of every ready reader, from `a` on. Good slots have to recur
from `b` on, until five delays before the horizon. -/
theorem txLive_of_goodSlots (hv : rho.ExecutionValid) {s : Start} {a b e : Time} {N : ℕ+}
    (sleepy : SleepyFrom (⟨E, rho⟩ : (epbsSystem ep V).Run) s)
    (svc : ACService (⟨E, rho⟩ : (epbsSystem ep V).Run) s.gst rho.horizon)
    (hs : 4 * E.ΔAC * (s.slot : Time) ≤ a) (ha : 0 ≤ a) (hb : max b 0 ≤ a)
    (hgood : GoodSlotsOn rho N b e) (he : rho.horizon ≤ e + 5 * E.ΔAC) :
    (reads rho).TxLive (delays rho (epbsAdvert ep).params.catchUp) .confirmed a
      (delays rho (4 * N + 12)) := by
  intro x t d hx hd hh y hy
  have hΔ := E.ΔAC_pos
  change max t a + E.ΔAC + delays rho (4 * N + 12) ≤ d at hd
  change d ≤ rho.horizon at hh
  rw [delays_add] at hd
  push_cast at hd
  have h0 := le_max_right t a
  have h1 := le_max_left t a
  have hN := delays_nonneg (rho := rho) (4 * N)
  obtain ⟨i, B, hB, hlt, hle⟩ := hgood.block hv (q := max t a + 3 * E.ΔAC) (by linarith)
    (by linarith) (by linarith)
  refine hB.lists sleepyReadInputs sleepy svc ?_ ⟨t, hx, by linarith⟩
    (by change 4 * E.ΔAC * (B.slot : Time) + 10 * E.ΔAC ≤ d; linarith) ⟨by linarith, hh, hy⟩
  have h : 4 * E.ΔAC * (s.slot : Time) < 4 * E.ΔAC * B.slot := by linarith
  exact_mod_cast lt_of_mul_lt_mul_left h (by linarith : (0 : Time) ≤ 4 * E.ΔAC)

/-- **Sleepy liveness**, if good slots recur. -/
theorem txLive_sleepy (h : RunSleepy (⟨E, rho⟩ : (epbsSystem ep V).Run)) {N : ℕ+}
    (hgood : GoodSlotsOn rho N 0 rho.horizon) :
    (reads rho).TxLive (delays rho (epbsAdvert ep).params.catchUp) .confirmed 0
      (delays rho (4 * N + 12)) :=
  txLive_of_goodSlots h.clean.1 h.fromGenesis
    (sleepyRowInputs.service _ h.clean.1 h.clean.2 h.sleepy) (by simp [Start.genesis]) le_rfl
    (by simp) hgood (le_add_of_nonneg_right (mul_nonneg (by norm_num) E.ΔAC_pos.le))

/-- The heal point is after the ready point. -/
theorem readyFrom_le_healFrom (ht : 3 * ep.fgSlots ≤ ep.timeout) (cap : Capability) (g : Time)
    (X : ℕ+) : readyFrom (epbsAdvert ep) rho g ≤ healFrom (epbsAdvert ep) rho cap X g := by
  have hΔ := E.ΔAC_pos
  have hk := resetCoeff_fits ep X cap ht
  have hc : (20 : Time) ≤ ((epbsContract ep).params.heal cap X : Time) := by
    exact_mod_cast (by omega : 20 ≤ (epbsContract ep).params.heal cap X)
  have hm := mul_le_mul_of_nonneg_right hc hΔ.le
  have h1 : (1 : Time) ≤ E.ΔAC := hΔ
  change max g 0 + 19 * E.ΔAC + 1 ≤
    max g 0 + ((epbsContract ep).params.heal cap X : Time) * E.ΔAC
  linarith

/-- **What is submitted in a healthy run is finalized in a payload**, if good slots recur
from the heal point on until five delays before the deadline: by the final deadline, the finalized
block of a ready node builds on it. -/
theorem final_payload (ht : 3 * ep.fgSlots ≤ ep.timeout) {g : Time}
    (run : RunHealthy (⟨E, rho⟩ : (epbsSystem ep V).Run) g) {X N : ℕ+} {a b : Time}
    (hgood : GoodSlotsOn rho N a b) (ha : a ≤ healFrom (epbsAdvert ep) rho .final X g)
    (hled : LedOn (epbsLeaders ep) (epbsAdvert ep) rho .final X
      (readyFrom (epbsAdvert ep) rho g) rho.horizon) {x : Tx} {t d : Time}
    (hx : rho.point.SubmittedToSome x t)
    (hd : max t (healFrom (epbsAdvert ep) rho .final X g) + E.ΔAC +
      delays rho ((epbsTxAdvert ep N).params.latency .final X) ≤ d) (hb : d ≤ b + 5 * E.ΔAC)
    (hh : d ≤ rho.horizon) {y : V}
    (hy : rho.point.Ready (delays rho (epbsAdvert ep).params.catchUp) y d) :
    let r : (epbsSystem ep V).Run := ⟨E, rho⟩
    ReadyRead ep r y d ∧ ∃ A ∈ HonestBlocks r, A.slot ≠ 0 ∧
      x ∈ Blocks.decodeTxs A.acPayload.bid.digest ∧ RunExtends r ⟨A.root, .full⟩
        ⟨(Reads.atCut r y (((epbsSystem ep V).trace r).endCut d)).node.fg.F.root, .pending⟩ := by
  intro r
  have hclean := run.clean
  have hv := hclean.1
  have hΔ := E.ΔAC_pos
  set heal := healFrom (epbsAdvert ep) rho .final X g with hhl
  let L := delays rho ((epbsAdvert ep).params.latency .final X)
  have hD : delays rho ((epbsTxAdvert ep N).params.latency .final X) =
      delays rho (4 * N) + L + 2 * E.ΔAC := by
    change delays rho (4 * ((N : Nat) + X + 3 * ep.fgSlots) + 3) =
      _ + delays rho (4 * ((X : Nat) + 3 * ep.fgSlots) + 1) + _
    rw [show 4 * ((N : Nat) + X + 3 * ep.fgSlots) + 3 =
      4 * N + (4 * ((X : Nat) + 3 * ep.fgSlots) + 1) + 2 by ring, delays_add, delays_add]
    push_cast
    rfl
  have hL : 9 * E.ΔAC ≤ L := by
    have h1 : 9 ≤ 4 * ((X : Nat) + 3 * ep.fgSlots) + 1 := by have := ep.two_le_fgSlots; omega
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hΔ.le
  rw [hD] at hd
  have hr := readyFrom_le_healFrom (rho := rho) ht .final g X
  have hr0 : 0 ≤ readyFrom (epbsAdvert ep) rho g := by
    change 0 ≤ max g 0 + 19 * E.ΔAC + 1
    linarith [le_max_right g 0]
  have h0 := le_max_right t heal
  have h1 := le_max_left t heal
  have hN := delays_nonneg (rho := rho) (4 * N)
  have hy' : ReadyRead ep r y d := ⟨by linarith, hh, hy⟩
  refine ⟨hy', ?_⟩
  obtain ⟨i, B, hB, hlt, hle⟩ := hgood.block hv (q := max t heal + 3 * E.ΔAC)
    (max_le (by linarith) (by linarith)) (by linarith) (by linarith)
  -- the start before `B`, and the votes for its payload
  obtain ⟨st, hs, sleepy, svc⟩ := exists_start_of_healthy (cap := .available) (X := X)
    resetHealBudgetSupply ht run (.inl rfl) hy.1 (by change heal ≤ d; linarith) hh (by
      rw [Correct.epbsLeaders_progress]
      exact led_available rho hled (by change heal + L ≤ rho.horizon; linarith))
  change 4 * E.ΔAC * (st.slot : Time) + 6 * E.ΔAC + 2 ≤ heal at hs
  have hsB : st.slot < B.slot := by
    have h : 4 * E.ΔAC * (st.slot : Time) < 4 * E.ΔAC * B.slot := by linarith
    exact_mod_cast lt_of_mul_lt_mul_left h (by linarith : (0 : Time) ≤ 4 * E.ΔAC)
  have line := hB.line sleepyReadInputs sleepy svc hsB
    (by change 4 * E.ΔAC * (B.slot : Time) + 6 * E.ΔAC ≤ rho.horizon; linarith)
  -- the first final anchor after `B` builds on the payload
  obtain ⟨-, s, hs0, hqs, hlast, hduty⟩ := anchor_slot rho (X := X) hled
    (q := 4 * E.ΔAC * B.slot) (by change heal ≤ _; linarith)
    (by change 4 * E.ΔAC * (B.slot : Time) + L ≤ rho.horizon; linarith)
  change 4 * E.ΔAC * (B.slot : Time) < 4 * E.ΔAC * (s : Time) at hqs
  change 4 * E.ΔAC * ((s + 3 * ep.fgSlots : Nat) : Time) + E.ΔAC ≤
    4 * E.ΔAC * (B.slot : Time) + L at hlast
  have hslot : B.slot < s := by
    exact_mod_cast lt_of_mul_lt_mul_left hqs (by linarith : (0 : Time) ≤ 4 * E.ΔAC)
  obtain ⟨j, A, -, -, hA, rfl, -, -, -, hready, -, hread⟩ :=
    anchorWindow_iff.1 (healthyReadPoint.finalized _ g X ht run
      (by rw [Correct.epbsLeaders_progress]; exact hled)) s hs0
      (by change heal < 4 * E.ΔAC * (s : Time); linarith)
      (by change 4 * E.ΔAC * ((s + 3 * ep.fgSlots : Nat) : Time) + E.ΔAC ≤ rho.horizon; linarith)
      hduty
  have hmono : 4 * E.ΔAC * (A.slot : Time) ≤ 4 * E.ΔAC * ((A.slot + 3 * ep.fgSlots : Nat) : Time) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_add_right _ _) (by linarith)
  have hBA := line.le_proposal sleepyReadInputs hA hslot hslot hready
    (by change 4 * E.ΔAC * (A.slot : Time) + E.ΔAC ≤ rho.horizon; linarith)
  obtain ⟨status, hon⟩ := hread d
    (by change 4 * E.ΔAC * ((A.slot + 3 * ep.fgSlots : Nat) : Time) + E.ΔAC ≤ d; linarith) hh y hy'
  obtain ⟨C, hC, hCA, hCF⟩ := onChain_held hon
  have hcut : HonestCut r y (((epbsSystem ep V).trace r).endCut d) := ⟨Nat.findGreatest_le _,
    fun hf => hy.1 (rho.faultyAt_mono (cutTime_endCut_le hv hy'.1) hf)⟩
  have hsub : (Reads.atCut r y (((epbsSystem ep V).trace r).endCut d)).node.fg.tree ⊆
      HonestBlocks r := fun _ h => store_subset_honestBlocks hv hcut.1 hcut.2 h
  have hAF := runExtends_pending_of_anc (honestChildBinds hv hclean.2) (hsub hC) (hCF.mono hsub)
    .pending
  rw [root_of_erase hCA] at hAF
  obtain ⟨D, hD, hD0, -, hxD, hz⟩ := hB.builder.full hclean (hB.honest hclean) hB.pos.ne' hB.binds
    ⟨t, hx, by linarith⟩ (hBA.trans hAF)
  exact ⟨D, hD, hD0, hxD, hz⟩

section Healthy
variable (ht : 3 * ep.fgSlots ≤ ep.timeout) {g : Time}
  (run : RunHealthy (⟨E, rho⟩ : (epbsSystem ep V).Run) g) {X N : ℕ+}
  (hgood : GoodSlotsOn rho N (readyFrom (epbsAdvert ep) rho g) rho.horizon)
include ht run hgood

/-- **Healthy liveness of the confirmed ledger**, if good slots recur. -/
theorem txLive_healthy {cap : Capability} (hcap : cap = .available ∨ cap = .stable)
    (hled : LedOn (epbsLeaders ep) (epbsAdvert ep) rho cap X (readyFrom (epbsAdvert ep) rho g)
      rho.horizon) :
    (reads rho).TxLive (delays rho (epbsAdvert ep).params.catchUp) .confirmed
      (healFrom (epbsAdvert ep) rho cap X g) (delays rho (4 * N + 12)) := by
  intro x t d hx hd hh y hy
  have hΔ := E.ΔAC_pos
  have hlat := delays_nonneg (rho := rho) (4 * N + 12)
  have hr := readyFrom_le_healFrom (rho := rho) ht cap g X
  have hr0 : 0 ≤ readyFrom (epbsAdvert ep) rho g := by
    change 0 ≤ max g 0 + 19 * E.ΔAC + 1
    linarith [le_max_right g 0]
  have hd' : healFrom (epbsAdvert ep) rho cap X g ≤ d := by
    have h : max t (healFrom (epbsAdvert ep) rho cap X g) + E.ΔAC + delays rho (4 * N + 12) ≤ d :=
      hd
    linarith [le_max_right t (healFrom (epbsAdvert ep) rho cap X g)]
  obtain ⟨s, hs, sleepy, svc⟩ := exists_start_of_healthy resetHealBudgetSupply ht run hcap hy.1
    hd' hh (by
      rw [Correct.epbsLeaders_progress]
      exact Blocks.PatternRecurrence.mono hled le_rfl (hd'.trans hh))
  refine txLive_of_goodSlots run.clean.1 sleepy svc ?_ (hr0.trans hr)
    (by rw [max_eq_left hr0]; exact hr) hgood
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) hΔ.le)) x t d hx hd hh y hy
  change 4 * E.ΔAC * (s.slot : Time) + 6 * E.ΔAC + 2 ≤ healFrom (epbsAdvert ep) rho cap X g at hs
  linarith

/-- **Healthy liveness of the finalized ledger**, if good slots recur. -/
theorem txLive_final (hled : LedOn (epbsLeaders ep) (epbsAdvert ep) rho .final X
      (readyFrom (epbsAdvert ep) rho g) rho.horizon) :
    (reads rho).TxLive (delays rho (epbsAdvert ep).params.catchUp) .finalized
      (healFrom (epbsAdvert ep) rho .final X g)
      (delays rho ((epbsTxAdvert ep N).params.latency .final X)) := by
  intro x t d hx hd hh y hy
  obtain ⟨hy', A, hA, h0, hxA, hF⟩ := final_payload ht run hgood
    (readyFrom_le_healFrom ht .final g X) hled hx hd
    (hh.trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) E.ΔAC_pos.le))) hh hy
  exact mem_finalized_of_payload run.clean hA h0 hy' hF hxA

end Healthy

end Consensus.EpbsGoldilocks

end

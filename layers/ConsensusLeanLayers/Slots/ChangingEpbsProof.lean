module
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.MassExit
public import ConsensusLeanLayers.Slots.ChangingEpbsCorrect
import ConsensusLeanLayers.Slots.EpbsHealthySlots
import ConsensusLeanLayers.Slots.ChangingEpbs
import ConsensusLeanLayers.Slots.ChangingProof
import ConsensusLeanLayers.Slots.EpbsCatchUp
import ConsensusLeanLayers.Slots.EpbsCorrect
import ConsensusLeanLayers.Slots.EpbsQuorum
import ConsensusLeanLayers.Slots.EpbsFollows
import ConsensusLeanLayers.Slots.EpbsHealthyProof
import ConsensusLeanLayers.Slots.EpbsRelay
import ConsensusLeanLayers.Slots.EpbsRunFinalProof
import ConsensusLeanLayers.Slots.EpbsSituations
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Finalized
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Steady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.TableRule.Link
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.TableRule.QuorumFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Rotation
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Held
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.View
import ConsensusLean.Lemmas.Model.OneRun
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # ePBS Goldilocks while its validator set changes: the proof

As `ChangingGoldilocksProof`:

* **The certified bounds give what a run needs of the quorum rule**: `NoFaultyQuorum` gives
  `NoneAlone`, and `FaultsBelow` gives `Quorate`. Both are in the library.
* **Leaders' blocks become final** (`EpbsRun.leadersFinal`), so finality is fresh, and requests take
  effect (`Changing.takeEffect`).
* **Requests become final** in payloads (`epbs_requested`): a leader builds on the payload of a good
  slot (`EpbsRun.final_payload`), and a block hands the requests of the payload that it builds on to
  finality. As long as everybody is honest and awake and nothing is late, every slot is good
  (`awakeGood`).
* Everything else is proved for any quorum rule (`sleepyRun_of`, `healthyRun_of`). -/

namespace Consensus.Layers.Slots.Changing

open Consensus Consensus.Model Goldilocks.TableRule Goldilocks.DynastyRule EpbsGoldilocks EpbsRun

variable {ep : EpbsParams} {M : Mechanism}

/-! ## What the certified bounds give -/

section Glue
variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {E : Env V}
  {rho : Model.Run (epbsFamily ep) E}

/-- `NoFaultyQuorum` gives what sleepy runs and outages need. -/
private theorem noneAlone_of (hS : ep.quorum = M.quorum) (hv : rho.ExecutionValid)
    (hd : ¬ rho.HashCollision)
    (h : Dynamic.NoFaultyQuorum (views M (epbsHost ep) (pubOf E)) rho) :
    NoneAlone (⟨E, rho⟩ : (epbsSystem ep V).Run) :=
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos
  epbs_faultyFail hS rho hn hv hd ((noFaultyQuorum_view hn).1 h) rho.horizon

/-- `FaultsBelow` gives what healthy runs need. -/
private theorem quorate_of (hS : ep.quorum = M.quorum) (hM : M.HandsOver)
    (hv : rho.ExecutionValid) (hd : ¬ rho.HashCollision)
    (h : Dynamic.FaultsBelow (epbsAdvert ep) (views M (epbsHost ep) (pubOf E)) rho) :
    Quorate (⟨E, rho⟩ : (epbsSystem ep V).Run) :=
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos
  .of ⟨hv.toStructuralValid, hv.unforged, hd⟩
    (epbs_quorumFacts hS rho hn hv hd hM (K := epbsAdvert ep) le_rfl
    ((faultsBelow_view hn).1 h) rho.horizon)
end Glue

/-! ## The guarantees -/

/-- **Sleepy, and through an outage**, for every rule. -/
theorem epbs_sleepyCorrect (hS : ep.quorum = M.quorum) :
    EpbsSleepyCorrect ep (Dynamic.regimes (epbsAdvert ep) (views M (epbsHost ep))) := by
  intro V _ _ E rho hs
  refine or_failure_of_valid hs fun hv hd => ?_
  rcases isEmpty_or_nonempty V with h0 | h0
  · exact ⟨fun _ _ _ _ _ => ⟨fun u => isEmptyElim u, fun u => isEmptyElim u⟩,
      fun _ => sleepyRun_empty⟩
  have hc : Faithful (⟨E, rho⟩ : (epbsSystem ep V).Run) := ⟨hs, hv.2, hd⟩
  exact sleepyRun_of hc (fun h => ⟨h.1, noneAlone_of hS hv hd h.2⟩)
    fun _ _ _ h => ⟨h.1, noneAlone_of hS hv hd h.2⟩

section Requests
variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {rho : Model.Run (epbsFamily ep) E}
  (hS : ep.quorum = M.quorum) (hM : M.HandsOver)
  (ht : 2 * ep.fgSlots ≤ ep.timeout ∧ 6 ≤ ep.timeout)
  (hn : 1 ≤ Fintype.card V) (hv : rho.ExecutionValid) (hd : ¬ rho.HashCollision) {i : ℕ+}
  {gst : Time} (service : HealthyService (epbsAdvert ep) rho gst)
  (bound : FaultsBelow (epbsAdvert ep) M (epbsHost ep (pubOf E) hn) rho)
  (led : LedOn (epbsLeaders ep) (epbsAdvert ep) rho .final i (readyFrom (epbsAdvert ep) rho gst)
    rho.horizon)
include hS hM ht hv hd service bound led

/-- **Every request becomes final in time** if good slots recur, until 7 delays before. -/
private theorem epbs_requested {m : ℕ+} {a b : Time} (good : GoodSlotsOn rho m a b)
    (ha : a ≤ healFrom (epbsAdvert ep) rho .final i gst) {x : Tx} {t t' : Time}
    (hx : rho.point.SubmittedToSome x t)
    (hdec : (Valset.Request.decode (Fintype.card V) x).isSome)
    (hle : max t (healFrom (epbsAdvert ep) rho .final i gst) + E.ΔAC +
      delays rho ((epbsTxAdvert ep m).params.latency .final i) ≤ t') (hb : t' ≤ b + 7 * E.ΔAC)
    (hh : t' ≤ rho.horizon) {v : V}
    (hr : rho.point.Ready (delays rho (epbsAdvert ep).params.catchUp) v t') :
    x ∈ requests (finalChain (nodeAt (epbsHost ep (pubOf E) hn) rho v
      ((reads rho).endCut t'))) := by
  have : Nonempty V := Fintype.card_pos_iff.1 hn
  have hc : Faithful (⟨E, rho⟩ : (epbsSystem ep V).Run) := ⟨hv.1, hv.2, hd⟩
  obtain ⟨R, A, hA, -, hxA, hF⟩ := final_payload (r := ⟨E, rho⟩) hc
    (quorate_of hS hM hv hd ((faultsBelow_view hn).2 bound)) ⟨by omega, ht.2⟩ service
    (led_timely ht.1 led) good ha hx hle hh hb hr
  obtain ⟨C, hC, hCF, hp, hin⟩ := exists_final_child ⟨hc.exec, hc.digests⟩ hA R hF
  obtain ⟨hs, -, -, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut (ep := ep) ⟨E, rho⟩ v
    ((reads rho).endCut t'))
  obtain ⟨_, -, -, hch⟩ := held_snoc hs hC fun h => by
    have h' := congrArg (·.parent) h
    change C.parent = none at h'
    rw [h'] at hp
    cases hp
  refine List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨C.fgView,
    (Goldilocks.held_anc_prefix hs hCF).subset (by rw [hch]; simp), ?_⟩, hdec⟩
  change x ∈ Blocks.decodeTxs C.input
  rw [hin]
  exact hxA

/-- **Every slot is good** from the heal point on, as long as everybody is honest and awake and
nothing is late. -/
private theorem awakeGood (eager : rho.log.EagerFrom rho.point 0) (served : rho.TicksServed)
    (causal : rho.Causal) (awake : ∀ v t, E.awake v t = true) {d : Time} (hz : d ≤ rho.horizon)
    (hfit : healFrom (epbsAdvert ep) rho .final i gst +
      ((3 * ep.fgSlots : Nat) : Time) * (4 * E.ΔAC) ≤ rho.horizon)
    (honest : rho.faultyAt d = ∅) :
    GoodSlotsOn rho 1 (healFrom (epbsAdvert ep) rho .final i gst) (d - 7 * E.ΔAC) := by
  have : Nonempty V := Fintype.card_pos_iff.1 hn
  have hc : Faithful (⟨E, rho⟩ : (epbsSystem ep V).Run) := ⟨hv.1, hv.2, hd⟩
  have hΔ := E.ΔAC_pos
  have p : 0 ≤ ((3 * ep.fgSlots : Nat) : Time) * (4 * E.ΔAC) :=
    mul_nonneg (Int.natCast_nonneg _) (by linarith)
  obtain ⟨s₀, L⟩ := serviceRun (r := (⟨E, rho⟩ : (epbsSystem ep V).Run))
    ⟨by omega, ht.2⟩ (whole service) (led_available led hfit le_rfl) (by
      change healFrom (epbsAdvert ep) rho .final i gst ≤ _
      linarith)
  obtain ⟨o, a, ha, H⟩ := healed hc (quorate_of hS hM hv hd ((faultsBelow_view hn).2 bound)) L
  have hready := ready_heal (r := (⟨E, rho⟩ : (epbsSystem ep V).Run)) .final i gst
  have c12 := catchUp_ge (r := (⟨E, rho⟩ : (epbsSystem ep V).Run))
  have e : readyFrom (epbsAdvert ep) rho gst =
      max gst 0 + catchUp (⟨E, rho⟩ : (epbsSystem ep V).Run) + 1 := rfl
  have g1 := le_max_left gst 0
  have hgst : gst + 3 * E.ΔAC ≤ healFrom (epbsAdvert ep) rho .final i gst := by
    change _ ≤ healFrom (epbsAdvert ep) rho .final i gst at hready
    change 12 * E.ΔAC ≤ _ at c12
    linarith
  refine Correct.goodSlots_of_awake ⟨hc.exec, hc.digests⟩ service.1 hgst eager served causal awake
    hz honest (by linarith) fun j B hB h1 h2 => ?_
  obtain ⟨n, hBs⟩ : ∃ n, B.slot = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero (proposed_slot_pos hB.1).ne'
  have at_time : ∀ k : Nat, 4 * E.ΔAC * (B.slot : Time) + (k : Time) * E.ΔAC =
      time (⟨E, rho⟩ : (epbsSystem ep V).Run) (4 * (n + 1) + k) := fun k => by
    rw [hBs]; unfold time; push_cast; ring
  have t0 := at_time 0
  have t7 := at_time 7
  push_cast at t0 t7
  rw [zero_mul, add_zero, add_zero] at t0
  have hzz : time (⟨E, rho⟩ : (epbsSystem ep V).Run) (4 * (n + 1) + 7) ≤ d := t7 ▸ h2
  have han : a ≤ n := by
    have h3 : time (⟨E, rho⟩ : (epbsSystem ep V).Run) (4 * a + 6) ≤
      healFrom (epbsAdvert ep) rho .final i gst := ha.2.2
    have := lt_of_time (h3.trans_lt (t0 ▸ h1))
    omega
  exact followed hc look_ahead le_rfl H.takes (fun s hs hh => H.settled hs hh) han
    (prompt_of_psync service.1) (by rw [← t0]; linarith)
    (H.fine n han ((time_mono (by omega)).trans (hzz.trans hz))).2 hB hBs (awake _)
    ((time_mono (by omega)).trans (hzz.trans hz)) (.inl hzz)
end Requests

/-- **What a healthy run gives for requests**: its rows, whose shape does not depend on the set. The
latency is that of a transaction where every slot is good. -/
theorem epbs_healthyRows (hS : ep.quorum = M.quorum) (hM : M.HandsOver)
    (ht : 2 * ep.fgSlots ≤ ep.timeout ∧ 6 ≤ ep.timeout) {V : Type} [Fintype V] [DecidableEq V]
    {E : Env V}
    (hn : 1 ≤ Fintype.card V) (rho : Model.Run (epbsFamily ep) E) (hv : rho.ExecutionValid)
    (hd : ¬ rho.HashCollision) : ∀ i gst,
      HealthyRows (epbsLeaders ep) (epbsAdvert ep) M (epbsHost ep (pubOf E) hn)
        ((epbsTxAdvert ep 1).params.latency .final) rho i gst := by
  intro i gst
  have : Nonempty V := Fintype.card_pos_iff.1 hn
  have hc : Faithful (⟨E, rho⟩ : (epbsSystem ep V).Run) := ⟨hv.1, hv.2, hd⟩
  have hΔ := E.ΔAC_pos
  refine healthyRows (epbs_link rho hn hv hd) hv (epbsHost_counts hS)
    (by change 1 ≤ 4 * ((i.1 : Nat) + 3 * ep.fgSlots) + 1; omega)
    (ready_heal (r := (⟨E, rho⟩ : (epbsSystem ep V).Run)) .final i gst)
    (fun service bound led => ⟨_, leadersFinal hc
      (quorate_of hS hM hv hd ((faultsBelow_view hn).2 bound)) ht service led⟩)
    fun service bound led eager served causal awake x t t' hx hdec hle hh calm v => ?_
  have h1 := le_max_right t (healFrom (epbsAdvert ep) rho .final i gst)
  have h2 : ((3 * ep.fgSlots : Nat) : Time) * (4 * E.ΔAC) ≤
      delays rho ((epbsTxAdvert ep 1).params.latency .final i) := by
    change _ ≤ ((4 * (((1 : ℕ+) : Nat) + i.1 + 3 * ep.fgSlots) + 3 : Nat) : Time) * E.ΔAC
    have : ((3 * ep.fgSlots : Nat) : Time) * (4 * E.ΔAC) =
      ((4 * (3 * ep.fgSlots) : Nat) : Time) * E.ΔAC := by push_cast; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (Int.ofNat_le.2 (by omega)) hΔ.le
  exact epbs_requested hS hM ht hn hv hd service bound led
    (awakeGood hS hM ht hn hv hd service bound led eager served causal awake hh (by linarith) calm)
    le_rfl hx hdec hle (by linarith) hh ⟨fun hf => Finset.notMem_empty v (calm ▸ hf),
      fun _ _ _ => awake _ _⟩

/-- **Healthy**, for every rule that hands over and settles. -/
theorem epbs_healthyCorrect {n : Nat} (hS : ep.quorum = M.quorum) (hM : M.HandsOver)
    (one : 1 ≤ n) (settles : M.Settles n) (ht : 2 * ep.fgSlots ≤ ep.timeout ∧ 6 ≤ ep.timeout) :
    let W := views M (epbsHost ep)
    EpbsHealthyCorrect ep (Dynamic.regimes (epbsAdvert ep) W) ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Env V) (rho : Model.Run (epbsFamily ep) E),
        rho.StructuralValid → EpbsRequestsRun W (lag n (epbsAdvert ep)) rho ∨
          rho.Forgery ∨ rho.HashCollision := by
  refine ⟨fun V _ _ E rho hs => ?_, fun V _ _ E rho hs => ?_⟩ <;>
    refine or_failure_of_valid hs fun hv hd => ?_ <;>
    rcases isEmpty_or_nonempty V with h0 | h0
  · exact ⟨fun _ _ _ _ _ _ _ _ => ⟨fun u => isEmptyElim u, fun u => isEmptyElim u⟩,
      fun _ => healthyRun_empty⟩
  · exact healthyRun_of (r := ⟨E, rho⟩) ⟨hs, hv.2, hd⟩ ht
      fun _ h => ⟨h.1, quorate_of hS hM hv hd h.2⟩
  · exact ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ v => isEmptyElim v, fun _ _ _ _ u => isEmptyElim u⟩
  · have hn : 1 ≤ Fintype.card V := Fintype.card_pos
    refine ⟨fun m i gst h good led x t t' hx hdec hle hh v hr => ?_, fun i gst h led =>
      takeEffect hn (epbs_finalFacts hS hM rho hn hv hd le_rfl) (epbs_headFacts hS rho hn hv hd) hM
        one settles (by change 1 ≤ (12 : Nat); decide)
        (epbs_healthyRows hS hM ht hn rho hv hd i gst) h led⟩
    rw [views_eq hn]
    have h := (regimes_healthy hn).1 h
    exact epbs_requested hS hM ht hn hv hd h.1 (h.2 hn) led good
      (ready_heal (r := (⟨E, rho⟩ : (epbsSystem ep V).Run)) .final i gst) hx hdec hle
      (hh.trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) E.ΔAC_pos.le))) hh hr

/-- **ePBS Goldilocks keeps its guarantees while its validator set changes.** -/
theorem epbsChanging : EpbsChanging := fun ep =>
  ⟨epbs_sleepyCorrect rfl, fun ht =>
    epbs_healthyCorrect (ep := withDynasties ep) rfl dynasty_handsOver (by decide : 1 ≤ 3)
      dynasty_settles (two_of_three (ep := withDynasties ep) ht)⟩

end Consensus.Layers.Slots.Changing

set_option linter.style.whitespace false

set_option linter.style.longLine false

/-- info: 'Consensus.Layers.Slots.Changing.epbsChanging' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Consensus.Layers.Slots.Changing.epbsChanging
end

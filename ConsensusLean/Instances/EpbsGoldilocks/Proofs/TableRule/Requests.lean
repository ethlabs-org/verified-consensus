module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
public import ConsensusLean.Instances.EpbsGoldilocks.TableHost
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.HealthyFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.MassExit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Continuation.Regime
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.CatchUp
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Finalized
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Outside
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.TableRule.Effective
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.TableRule.Link
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.TableRule.QuorumFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.AnchorWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Realizable
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Main
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Held
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Requests
import ConsensusLean.Lemmas.Model.SysLog
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-! # Requests to join or leave ePBS are finalized through payloads

* `epbs_requested`: on a healthy run on which good slots recur, every ready node finalizes a request
  by the deadline of the final output.
* `goodSlots_of_eager`: every slot is good as long as everybody is honest and awake and nothing is
  late.
* `epbs_healthyRows`: so the examples of a changing set need no assumption about good slots. -/

namespace Consensus.EpbsGoldilocks
open Model Blocks Goldilocks Goldilocks.TableRule FGProjection.RunCuts

variable {ep : EpbsParams} {M : Mechanism} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

/-- The healthy service and the bound on the tables in use give the premise of the healthy
proofs. -/
theorem healthyFacts_of_tables (hS : ep.quorum = M.quorum) (hM : M.HandsOver)
    (hn : 1 ≤ (pubOf E).n) {rho : Model.Run (epbsFamily ep) E} (hv : rho.ExecutionValid)
    (hc : ¬ rho.HashCollision) {g : Time}
    (service : HealthyService (epbsAdvert ep) rho g)
    (bound : FaultsBelow (epbsAdvert ep) M (epbsHost ep (pubOf E) hn) rho) :
    HealthyFacts hn rho g :=
  healthyFacts_iff.2 ⟨service.1, service.2.1, service.2.2.1, service.2.2.2,
    epbs_quorumFacts hS rho hn hv hc hM le_rfl bound _⟩

section Run
variable (ht : HealTimeout ep) (hn : 1 ≤ (pubOf E).n)
  {rho : Model.Run (epbsFamily ep) E} (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision)
  {g : Time} {X : ℕ+} (facts : HealthyFacts hn rho g)
  (hled : RunLedInTime (ep := ep) ⟨E, rho⟩ (3 * ep.fgSlots) X g)
include ht hv hc facts hled

/-- **Every request is finalized by the final deadline**, if good slots recur from the heal point on
until five delays before the deadline. -/
theorem epbs_requested {N : ℕ+} {a b : Time} (hgood : GoodSlotsOn rho N a b)
    (ha : a ≤ healFrom (epbsAdvert ep) rho .final X g) {x : Tx} {t d : Time}
    (hx : rho.point.SubmittedToSome x t)
    (hdec : (Valset.Request.decode (Fintype.card V) x).isSome)
    (hd : max t (healFrom (epbsAdvert ep) rho .final X g) + E.ΔAC +
      delays rho ((epbsTxAdvert ep N).params.latency .final X) ≤ d) (hb : d ≤ b + 5 * E.ΔAC)
    (hh : d ≤ rho.horizon) {y : V}
    (hy : rho.point.Ready (delays rho (epbsAdvert ep).params.catchUp) y d) :
    x ∈ requests (finalChain (nodeAt (epbsHost ep (pubOf E) hn) rho y ((reads rho).endCut d))) := by
  have run := Correct.runHealthy_of_facts hv hc facts
  obtain ⟨hy', A, hA, -, hxA, hF⟩ := final_payload ht run hgood ha hled hx hd hb hh hy
  obtain ⟨C, hC, hCF, hp, hin⟩ := exists_final_child run.clean hA hy' hF
  obtain ⟨hr, -, -, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut (ep := ep) ⟨E, rho⟩ y
    ((reads rho).endCut d))
  obtain ⟨D, -, -, hch⟩ := held_snoc hr hC (by
    intro h
    have h' := congrArg (·.parent) h
    change C.parent = none at h'
    rw [h'] at hp
    cases hp)
  refine List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨C.fgView,
    (held_anc_prefix hr hCF).subset (by rw [hch]; simp), ?_⟩, hdec⟩
  change x ∈ Blocks.decodeTxs C.input
  rw [hin]
  exact hxA

/-- **Every slot is good**, from the heal point on, as long as everybody is honest and awake and
nothing is late. -/
theorem goodSlots_of_eager (hfin : healFrom (epbsAdvert ep) rho .final X g +
      delays rho ((epbsAdvert ep).params.latency .final X) ≤ rho.horizon)
    (sync : rho.log.PSync rho.point g) (eager : rho.log.EagerFrom rho.point 0)
    (served : rho.TicksServed) (causal : rho.Causal) (awake : ∀ v t, E.awake v t = true) {d : Time}
    (hheal : healFrom (epbsAdvert ep) rho .final X g ≤ d) (hd : d ≤ rho.horizon)
    (honest : rho.faultyAt d = ∅) :
    GoodSlotsOn rho 1 (healFrom (epbsAdvert ep) rho .final X g) (d - 5 * E.ΔAC) := by
  have hΔ := E.ΔAC_pos
  have run := Correct.runHealthy_of_facts hv hc facts
  have : Nonempty V := Fintype.card_pos_iff.1 hn
  have ⟨v⟩ := this
  obtain ⟨calm, here⟩ :=
    calm_of_eager (r := (⟨E, rho⟩ : (epbsSystem ep V).Run)) hv eager served causal awake hd honest
  obtain ⟨st, hs, sleepy, svc⟩ := exists_start_of_healthy (cap := .available) (X := X)
    Correct.resetHealBudgetSupply ht run (.inl rfl) (here v).1 hheal hd (by
      rw [Correct.epbsLeaders_progress]
      exact led_available rho hled hfin)
  change 4 * E.ΔAC * (st.slot : Time) + 6 * E.ΔAC + 2 ≤
    healFrom (epbsAdvert ep) rho .final X g at hs
  have hhg : g + 3 * E.ΔAC ≤ healFrom (epbsAdvert ep) rho .final X g := by
    have h := readyFrom_le_healFrom (rho := rho) .final g X
    have h12 := twelve_le_cDur (r := (⟨E, rho⟩ : (epbsSystem ep V).Run))
    change 12 * E.ΔAC ≤ delays rho (epbsAdvert ep).params.catchUp at h12
    change max g 0 + delays rho (epbsAdvert ep).params.catchUp + 1 ≤ _ at h
    linarith [le_max_left g 0]
  intro t hat htd hth
  have ha := (le_max_left _ _).trans hat
  have ht0 := (le_max_right _ _).trans hat
  have hdel : delays rho (4 * ((1 : ℕ+) : Nat)) = 4 * E.ΔAC := by
    change ((4 * ((1 : ℕ+) : Nat) : Nat) : Time) * E.ΔAC = _
    norm_num
  rw [hdel] at htd ⊢
  obtain ⟨s, hlt, hle⟩ := exists_slot_after (E := E) ht0
  have hsd : 4 * E.ΔAC * (s : Time) + 5 * E.ΔAC ≤ d := by linarith
  refine ⟨s, hlt, hle, goodSlot_of_all (r := (⟨E, rho⟩ : (epbsSystem ep V).Run))
    (g := g) Correct.sleepyReadInputs sleepy svc
    ((sysOf_delivers_iff (F := epbsFamily ep) rho _ _).2 sync) ?_ ?_ (hsd.trans hd)
    (calm.mono ?_ hsd) fun v => (here v).mono hsd⟩
  · have h : 4 * E.ΔAC * (st.slot : Time) < 4 * E.ΔAC * (s : Time) := by linarith
    exact_mod_cast lt_of_mul_lt_mul_left h (by linarith : (0 : Time) ≤ 4 * E.ΔAC)
  · change g + 3 * E.ΔAC < 4 * E.ΔAC * _
    linarith
  · change 0 ≤ 4 * E.ΔAC * _ + 5 * E.ΔAC
    linarith

end Run

/-- **The healthy rows that the examples use**, with the latency of a transaction where every slot
is good. -/
theorem epbs_healthyRows (hS : ep.quorum = M.quorum) (hM : M.HandsOver)
    (h2 : 2 * ep.fgSlots ≤ ep.timeout) (h6 : 6 ≤ ep.timeout) (hn : 1 ≤ (pubOf E).n)
    (rho : Model.Run (epbsFamily ep) E) (hv : rho.ExecutionValid)
    (hc : ¬ rho.HashCollision) (X : ℕ+) (g : Time) :
    HealthyRows (epbsLeaders ep) (epbsAdvert ep) M (epbsHost ep (pubOf E) hn)
      ((epbsTxAdvert ep 1).params.latency .final) rho X g where
  requested service bound led eager served causal awake x t d hx hdec hd hh honest v := by
    have facts := healthyFacts_of_tables hS hM hn hv hc service bound
    have ht : HealTimeout ep := ⟨by omega, h6⟩
    replace led := ledInTime_of_led rho h2 led
    have hΔ := E.ΔAC_pos
    have hL : delays rho ((epbsAdvert ep).params.latency .final X) ≤
        delays rho ((epbsTxAdvert ep 1).params.latency .final X) :=
      mul_le_mul_of_nonneg_right (Int.ofNat_le.2 (by
        change 4 * ((X : Nat) + 3 * ep.fgSlots) + 1 ≤
          4 * (((1 : ℕ+) : Nat) + X + 3 * ep.fgSlots) + 3
        omega)) hΔ.le
    have h0 : 0 ≤ delays rho ((epbsAdvert ep).params.latency .final X) :=
      mul_nonneg (Int.natCast_nonneg _) hΔ.le
    have h1 := le_max_right t (healFrom (epbsAdvert ep) rho .final X g)
    exact epbs_requested ht hn hv hc facts led
      (goodSlots_of_eager ht hn hv hc facts led (by linarith) service.1 eager served causal awake
        (by linarith) hh honest) le_rfl hx hdec hd (by linarith) hh
      ⟨fun hf => by
        change v ∈ rho.faultyAt d at hf
        rw [honest] at hf
        exact Finset.notMem_empty _ hf, fun _ _ _ => awake _ _⟩
  fresh service bound led := by
    have h := healthyFacts_of_tables hS hM hn hv hc service bound
    have hl : 1 ≤ (epbsAdvert ep).params.latency .final X := Nat.le_add_left 1 _
    have ht : HealTimeout ep := ⟨by omega, h6⟩
    replace led := ledInTime_of_led rho h2 led
    exact ⟨_, _, by omega, by omega, epbs_freshFinal hS rho hn hv service led
      (Correct.anchorWindow_of_facts ht hv hc h led) hc fun hb _ hs =>
        Correct.healedFrom_of_facts ht hv hc h (led_available rho led hb)
          ((le_add_of_nonneg_right (mul_nonneg (Int.natCast_nonneg _) E.ΔAC_pos.le)).trans hb) hs⟩

end Consensus.EpbsGoldilocks
end

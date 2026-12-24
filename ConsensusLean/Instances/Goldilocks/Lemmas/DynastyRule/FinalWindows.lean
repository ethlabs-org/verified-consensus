module
public import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Fresh
public import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.GoldilocksLink
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.HealthyFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Healthy
import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.HealthyFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Held
import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.OnRuns
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Concrete.Endpoint
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Queries.Confirmed
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ContractDefs
import ConsensusLean.ProtocolBlocks.Lemmas.Arithmetic.CoefficientAdapters
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Run
import ConsensusLean.Lemmas.Blocks.Facts
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import Mathlib.Tactic.Ring
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy

public section

/-! # Final windows and chained proposals of Goldilocks

The healthy proofs of Goldilocks hold for any quorum rule (`HealthyFacts`). Their final window
(`finalWindow_read`) and their chain of honest proposals (`healedFrom_heal`) are `FinalWindows` and
`Chained` at the node. With dynasties, `goldilocks_freshFinal` and `goldilocks_effective` follow. -/

namespace Consensus.Goldilocks.DynastyRule
open Model TableRule AsChainShape Shape Simulation Blocks Generic Obligations

variable {S : Setup} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

/-- A proposal of the honest proposer of its slot, honest until its votes are cast. -/
def HonestBlock (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ (pubOf E).n)
    (X : (compiledHost S (pubOf E) hn).A.Blk) : Prop :=
  ∃ z k, Generic.HonestProposal (simTraceAt S rho hn) (honestKeysAt S rho) (runProposer S rho hn)
    X.slot z k X

section Run
variable (A : ContractAssumptions S) (rho : Model.Run (compiled (goldilocks S)) E)
  (hn : 1 ≤ (pubOf E).n) (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision)
  {idx : (K S A).Idx} {gst : Time} (hH : HealthyFacts (goldilocksRunMap S rho hn hv) (K S A) gst)
  (hprog : (Sys (goldilocks S) V).prog (shapeProgress (goldilocks S) V) (K S A) .final idx
    ((Sys (goldilocks S) V).ready (K S A) gst ⟨E, rho⟩) rho.horizon ⟨E, rho⟩)
include hc hH hprog

omit hH hprog in
include hv in
/-- A node that holds a block holds every honest ancestor, on the block's chain. -/
private theorem ancestor_held {u : V} {i : Nat} (hu : HonestCut rho u i)
    {X Y : (compiledHost S (pubOf E) hn).A.Blk}
    (ha : Anc ((simTraceAt S rho hn).HonestBlocksAt (honestKeysAt S rho)) X Y)
    (hY : Y ∈ (nodeAt (compiledHost S (pubOf E) hn) rho u i).fg.tree) :
    X ∈ (nodeAt (compiledHost S (pubOf E) hn) rho u i).fg.tree ∧
      (nodeAt (compiledHost S (pubOf E) hn) rho u i).fg.Anc X Y := by
  have L := compiled_link rho hn hv hc
  obtain ⟨r, s⟩ := L.holds hv hu
  have h := ProtocolBlocks.anc_of_anc_universe r L.local_.coherent s ha hY
  by_cases e : X = Y
  · exact ⟨e ▸ hY, h⟩
  · exact ⟨(Anc.mem h e).1, h⟩

/-- **The final windows of a healthy run.** -/
theorem compiled_finalWindows :
    FinalWindows (delays rho (goldilocksAdvert A).params.catchUp) (compiledHost S (pubOf E) hn) rho
      (healFrom (goldilocksAdvert A) rho .final idx gst)
      ((goldilocksAdvert A).params.latency .final idx) (HonestBlock rho hn) := by
  refine finalWindows_iff.2 fun q hq hqh hex => ?_
  have L := compiled_link rho hn hv hc
  have hrun := simTraceAt_goldilocksRun S rho hn hv
  obtain ⟨fgHold, C, hC, h⟩ := Obligations.Growing.localSuppliers S A rho hn hv
  obtain ⟨W, -, -, ⟨hacc, hanc, hheights⟩, hread⟩ := finalWindow_read
    (by norm_num [CommitteeHalfFit, Params.standard]) hv hc h idx gst hH hprog hq hqh hex
  have hold := ACCorrectLocal.cast_signer (goldilocksRunMap_signer S rho hn hv).symm C
    (fun _ C' => C'.hold = C.hold) rfl
  have shift : ∀ t x, x ∈ honestKeysAt S rho (t + ((goldilocksRunMap_signer S rho hn hv).symm ▸
      C).hold) → x ∈ honestKeysAt S rho (t + (S.params (pubOf E) hn).Δ) := by
    intro t x
    rw [hold, hC.hold]
    exact id
  have hhold := W.honest_hold
  have hready := fun a => (W.ready a).1
  have hprop := W.proposals
  have hfresh := W.fresh
  have hpub := W.publication
  simp only [goldilocksRunMap_trace, goldilocksRunMap_honest, goldilocksRunMap_validator,
    goldilocksRunMap_cut] at hacc hanc hheights hread hhold hready hprop hfresh hpub
  have htime : ∀ a, (simTraceAt S rho hn).time (W.cut a) =
      (S.params (pubOf E) hn).toParams.slotTime (W.block a).slot := fun a => (hprop a).2.2
  have good : ∀ a, HonestBlock rho hn (W.block a) := fun a =>
    ⟨(W.block a).proposer, W.cut a, htime a ▸ shift _ _ (hhold a),
      Obligations.Growing.proposesAt_designated_at hrun (hready a) (hprop a), hprop a, rfl⟩
  obtain ⟨u, i, hu, h3⟩ := L.accepted_held hv (hready 3) (hacc 3)
  obtain ⟨ru, su⟩ := L.holds hv hu
  have held := fun a => ancestor_held rho hn hv hc hu (hanc a 3 (Fin.le_last a)) h3
  -- the height of an anchor is the same in every honest store
  have step : ∀ a : Fin 3,
      ((nodeAt (compiledHost S (pubOf E) hn) rho u i).fg.σ (W.block a.castSucc).root).h + 1 ≤
        ((nodeAt (compiledHost S (pubOf E) hn) rho u i).fg.σ (W.block a.succ).root).h := by
    intro a
    obtain ⟨z, j, k, hz, hz', h1, h2, h3⟩ := hheights a
    have mono := fun (m : Nat) q (hq : q < m) => hrun.time_mono hq.le
    have e1 := ProtocolBlocks.σ_eq_of_mem
      (held_reachable L.local_ L.stores (hrun.time_nonneg j) (mono j) hz) ru L.local_.coherent.1
      (held_tree_subset L.local_ L.stores (hrun.time_nonneg j) (mono j) hz) su h1
      (held a.castSucc).1
    have e2 := ProtocolBlocks.σ_eq_of_mem
      (held_reachable L.local_ L.stores (hrun.time_nonneg k) (mono k) hz') ru L.local_.coherent.1
      (held_tree_subset L.local_ L.stores (hrun.time_nonneg k) (mono k) hz') su h2 (held a.succ).1
    rw [e1, e2] at h3
    exact h3
  let h (a : Fin 4) := ((nodeAt (compiledHost S (pubOf E) hn) rho u i).fg.σ (W.block a).root).h
  have s0 : h 0 + 1 ≤ h 1 := step 0
  have s1 : h 1 + 1 ≤ h 2 := step 1
  have s2 : h 2 + 1 ≤ h 3 := step 2
  have t0 := W.slots 0
  have t3 := W.slots 3
  have g2 := W.gap_two
  have g3 : 3 * W.gap ≤ (S.params (pubOf E) hn).toParams.fg.δt := W.gap_span
  have hΔ := E.ΔAC_pos
  have grid : ∀ s : Nat, (S.params (pubOf E) hn).toParams.slotTime s = (s : Time) * (4 * E.ΔAC) :=
    fun s => by change 4 * E.ΔAC * (s : Time) = _; ring
  rw [htime] at hfresh hpub
  have e0 : ((0 : Fin 4) : Nat) = 0 := rfl
  have e3 : ((3 : Fin 4) : Nat) = 3 := rfl
  rw [e0] at t0
  rw [e3] at t3
  refine ⟨u, i, hu, W.block 0, (held 0).1, W.block 3, h3, good 0, good 3, (held 0).2, ?_, ?_, ?_,
    hfresh, ?_, hpub, fun v hr => ?_⟩
  · omega
  · change _ ≤ _ + (S.params (pubOf E) hn).toParams.fg.δt
    omega
  · change h 0 + 3 ≤ h 3
    omega
  · have h6 : ((W.block 0).slot : Time) + 6 ≤ (W.block 3).slot := by exact_mod_cast (by omega)
    have h7 := mul_le_mul_of_nonneg_right h6 (by linarith : 0 ≤ 4 * E.ΔAC)
    have p : ((W.block 3).slot : Time) * (4 * E.ΔAC) + E.ΔAC ≤
        q + delays rho ((goldilocksAdvert A).params.latency .final idx) := by
      rw [← grid]; exact hpub
    have g : ((W.block 0).slot : Time) * (4 * E.ΔAC) + 6 * E.ΔAC ≤
        q + delays rho ((goldilocksAdvert A).params.latency .final idx) := by linarith
    rw [← grid] at g
    exact g
  · have hD0 : 0 ≤ q + delays rho ((goldilocksAdvert A).params.latency .final idx) := by
      have := mul_nonneg (Int.natCast_nonneg ((goldilocksAdvert A).params.latency .final idx)) hΔ.le
      have h0 : 0 ≤ healFrom (goldilocksAdvert A) rho .final idx gst :=
        (le_max_right gst 0).trans (le_add_of_nonneg_right
          (mul_nonneg (Int.natCast_nonneg _) hΔ.le))
      unfold delays
      linarith
    have hvc := honestCut_endCut hD0 hr.1
    obtain ⟨rv, sv⟩ := L.holds hv hvc
    have hF := hread v hr
    have hs := L.state _ hvc.1 v
    rw [ownOf_rfl] at hs
    have e : (simTraceAt S rho hn).finalizedAt (rho.ownKey v)
        (cutMap S rho hn ((reads rho).endCut
          (q + delays rho ((goldilocksAdvert A).params.latency .final idx)))) =
        (nodeAt (compiledHost S (pubOf E) hn) rho v ((reads rho).endCut
          (q + delays rho ((goldilocksAdvert A).params.latency .final idx)))).fg.F :=
      congrArg Store.F hs
    have hF' := e ▸ hF
    obtain ⟨m, a⟩ := ancestor_held rho hn hv hc hvc hF' (Store.cache_invariants _ _ _ _ rv).1
    have p := held_anc_prefix rv a
    rwa [ProtocolBlocks.σ_eq_of_mem rv ru L.local_.coherent.1 sv su m (held 0).1] at p

/-- **The honest proposals of a healthy run are on one chain**, once a final query fits in the
run. -/
theorem compiled_chained
    (hb : healFrom (goldilocksAdvert A) rho .final idx gst +
      delays rho ((goldilocksAdvert A).params.latency .final idx) ≤ rho.horizon) :
    Chained (compiledHost S (pubOf E) hn) rho (healFrom (goldilocksAdvert A) rho .final idx gst)
      (HonestBlock rho hn) := by
  refine chained_iff.2 fun u k X u' k' Y hu hu' hX hY ⟨z, m, gX⟩ ⟨z', m', gY⟩ hs hlt h6 => ?_
  have L := compiled_link rho hn hv hc
  obtain ⟨fgHold, C, hC, h⟩ := Obligations.Growing.localSuppliers S A rho hn hv
  have hΔ := E.ΔAC_pos
  -- the final pattern starts with an honest proposer, which is all that the other outputs ask for
  have hsingle : (Sys (goldilocks S) V).prog (shapeProgress (goldilocks S) V) (K S A) .available idx
      ((Sys (goldilocks S) V).ready (K S A) gst ⟨E, rho⟩)
      ((Sys (goldilocks S) V).heal (K S A) .available idx gst ⟨E, rho⟩) ⟨E, rho⟩ := by
    have h1 : PatternRecurrence rho.point rho.key (fun s => rho.sel (.proposer s))
        (goldilocks S (pubOf E)).skel.grid ⟨finalWindow A, idx.1, 1⟩
        ((Sys (goldilocks S) V).cDur (K S A) ⟨E, rho⟩)
        ((Sys (goldilocks S) V).ready (K S A) gst ⟨E, rho⟩) rho.horizon := hprog
    have h2 := h1.single_of_zero (by rw [finalWindow_offsets]; simp)
    refine h2.mono le_rfl ?_
    have e : ((finalWindow A).span : Time) = 3 * A.finalSlots := by
      rw [finalWindow_span]; push_cast; rfl
    have hl : delays rho ((goldilocksAdvert A).params.latency .final idx) =
        (4 * ((idx.1 : Nat) + 3 * A.finalSlots) + 1 : Time) * E.ΔAC := by
      change ((contract_latency S A .final idx.1 : Nat) : Time) * _ = _
      unfold contract_latency
      push_cast
      rfl
    have h0 : (0 : Time) ≤ ((idx.1 : Nat) : Time) * E.ΔAC :=
      mul_nonneg (Int.natCast_nonneg _) hΔ.le
    rw [hl] at hb
    rw [show min rho.horizon rho.point.horizon = rho.horizon from min_self _]
    change healFrom (goldilocksAdvert A) rho .final idx gst ≤
      rho.horizon - ((finalWindow A).span : Time) * (4 * E.ΔAC)
    rw [e]
    linarith
  have heal := healedFrom_heal (by norm_num [CommitteeHalfFit, Params.standard]) hv hc h
    (Or.inl rfl) idx gst hH hsingle ?_ hs
  · rw [goldilocksRunMap_trace, goldilocksRunMap_honest, goldilocksRunMap_proposer] at heal
    obtain ⟨mX, a⟩ := ancestor_held rho hn hv hc hu' (heal _ _ _ _ _ _ _ _ le_rfl hlt h6 gX gY) hY
    obtain ⟨ru, su⟩ := L.holds hv hu
    obtain ⟨rv, sv⟩ := L.holds hv hu'
    have p := held_anc_prefix rv a
    rwa [ProtocolBlocks.σ_eq_of_mem rv ru L.local_.coherent.1 sv su mX hX] at p
  · have := mul_nonneg (Int.natCast_nonneg ((goldilocksAdvert A).params.latency .final idx)) hΔ.le
    change healFrom (goldilocksAdvert A) rho .final idx gst ≤ rho.horizon
    unfold delays at hb
    linarith

end Run

section Dynasties
variable {S : Setup} (A : ContractAssumptions (withDynasties S))
  (rho : Model.Run (goldilocksFamily (withDynasties S)) E) (hn : 1 ≤ (pubOf E).n)
  (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision) {i : (goldilocksAdvert A).Idx} {gst : Time}
  (service : HealthyService (goldilocksLeaders (withDynasties S)) (goldilocksAdvert A) rho gst)
  (bound : FaultsBelow (goldilocksAdvert A) dynasty
    (goldilocksHost (withDynasties S) (pubOf E) hn) rho)
  (led : LedOn (goldilocksLeaders (withDynasties S)) (goldilocksAdvert A) rho .final i
    (readyFrom (goldilocksAdvert A) rho gst) rho.horizon)
include hv hc service bound led

/-- **Fresh finality of Goldilocks with dynasties**, on a healthy run within the weight bound. -/
theorem goldilocks_freshFinal :
    FreshFinal (delays rho (goldilocksAdvert A).params.catchUp)
      (goldilocksHost (withDynasties S) (pubOf E) hn) rho
      (healFrom (goldilocksAdvert A) rho .final i gst)
      ((goldilocksAdvert A).params.latency .final i - 1)
      ((goldilocksAdvert A).params.latency .final i + 1) := by
  refine of_compiled_led (withDynasties S) (p := fun F L N => ∀ rho : Model.Run F E,
    rho.ExecutionValid → ¬ rho.HashCollision → HealthyService L (goldilocksAdvert A) rho gst →
    FaultsBelow (goldilocksAdvert A) dynasty (N (pubOf E) hn) rho →
    LedOn L (goldilocksAdvert A) rho .final i (readyFrom (goldilocksAdvert A) rho gst)
      rho.horizon →
    FreshFinal (delays rho (goldilocksAdvert A).params.catchUp) (N (pubOf E) hn) rho
      (healFrom (goldilocksAdvert A) rho .final i gst)
      ((goldilocksAdvert A).params.latency .final i - 1)
      ((goldilocksAdvert A).params.latency .final i + 1))
    (fun rho hv hc service bound led => ?_) rho hv hc service bound led
  have hH := compiled_healthyFacts A rho hn hv hc service bound
  refine (compiled_link rho hn hv hc).freshFinal_of_windows hv (dynasty.quorum_rule _ _).symm
    ?_ ?_ service (compiled_chained A rho hn hv hc hH (prog_of_led led))
    (compiled_finalWindows A rho hn hv hc hH (prog_of_led led))
  · exact Nat.le_add_left 1 _
  · refine ProtocolBlocks.ready_le_heal E.ΔAC_pos ?_
    change ((contract_catchUp _ A : Nat) : Time) + 1 ≤ (contract_heal _ A .final i.1 : Nat)
    exact_mod_cast (show contract_catchUp _ A + 1 ≤ contract_heal _ A .final i.1 by
      rw [contract_heal_val, healMargin_val]; omega)

/-- **Requests take effect by the public deadline of dynasties** (`SetCorrect.effective`). -/
theorem goldilocks_effective {u : V} {k : Nat} {v : V} {j : Nat} (hu : HonestCut rho u k)
    (hj : j ≤ rho.events.length)
    (hr : rho.point.Ready (delays rho (goldilocksAdvert A).params.catchUp) v (rho.cutTime j))
    (ht : takesEffect (goldilocksAdvert A) dynasty (deadline (goldilocksAdvert A))
      (goldilocksHost (withDynasties S) (pubOf E) hn) rho i gst u k ≤ rho.cutTime j) :
    let N := goldilocksHost (withDynasties S) (pubOf E) hn
    tablesOf dynasty N (headAt N rho v j) ≠ [] ∧ ∀ H ∈ tablesOf dynasty N (headAt N rho v j),
      requests (finalChain (nodeAt N rho u k)) <+: H :=
  effective_of_freshFinal (meetsObligations_admissible (withDynasties S) A).catchUp_pos
    (by omega) (by omega) (goldilocks_freshFinal A rho hn hv hc service bound led)
    (goldilocks_finalFacts S E hn
      (meetsObligations_optimalFaultTolerance (withDynasties S) A).β_eq.le rho hv hc)
    bound (goldilocks_headFacts S E hn rho hv hc) hu hj hr ht

end Dynasties
end Consensus.Goldilocks.DynastyRule
end

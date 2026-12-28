module
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Fresh
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.GoldilocksLink
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.HealthyFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Healthy
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.HealthyFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Held
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.OnRuns
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Concrete.Endpoint
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Queries.Confirmed
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ContractDefs
import ConsensusLean.ProtocolBlocks.Lemmas.Arithmetic.CoefficientAdapters
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Run
import ConsensusLean.Lemmas.Blocks.Facts
import ConsensusLean.ProtocolBlocks.Lemmas.Arithmetic.ProposerGap
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import Mathlib.Tactic.Ring
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Viability

public section

/-! # Final windows and chained proposals of Goldilocks

The healthy proofs of Goldilocks hold for any quorum rule (`HealthyFacts`). Their final window
(`finalWindow_read`) and their chain of honest proposals (`healedFrom_heal`) are `FinalWindows` and
`Chained` at the node. For a
policy, `goldilocks_freshFinal` and `goldilocks_effective` follow. -/

namespace Consensus.Goldilocks.TableRule
open Model AsChainShape Shape Simulation Blocks Generic Obligations

variable {S : Setup} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

/-- A proposal of the honest proposer of its slot, honest until its votes are cast. -/
def HonestBlock (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ (pubOf E).n)
    (X : (compiledHost S (pubOf E) hn).A.Blk) : Prop :=
  ∃ z k, Generic.HonestProposal (simTraceAt S rho hn) (honestKeysAt S rho) (runProposer S rho hn)
    X.slot z k X

section Run
variable (A : HealthyAssumptions S) (rho : Model.Run (compiled (goldilocks S)) E)
  (hn : 1 ≤ (pubOf E).n) (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision)
  {idx : (K S A).Idx} {gst : Time} (hH : HealthyFacts (goldilocksRunMap S rho hn hv) (K S A) gst)
  (hled : FinalLed S A V ⟨E, rho⟩ idx gst)
include hc hH hled

omit hH hled in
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
    FinalWindows (delays rho (healthyAdvert A).params.catchUp) (compiledHost S (pubOf E) hn) rho
      (healFrom (healthyAdvert A) rho .final idx gst)
      ((healthyAdvert A).params.latency .final idx) (HonestBlock rho hn) := by
  refine finalWindows_iff.2 fun q hq hqh hex => ?_
  have L := compiled_link rho hn hv hc
  have hrun := simTraceAt_goldilocksRun S rho hn hv
  obtain ⟨fgHold, C, hC, h⟩ := Obligations.Growing.localSuppliers S A rho hn hv
  obtain ⟨W, -, -, ⟨hacc, hanc, hheights⟩, hread⟩ := finalWindow_read
    (by norm_num [CommitteeHalfFit, Params.standard]) hv hc h idx gst hH hled hq hqh hex
  have hold := ACCorrectLocal.cast_signer (goldilocksRunMap_signer S rho hn hv).symm C
    (fun _ C' => C'.hold = C.hold) rfl
  have shift : ∀ t x, x ∈ honestKeysAt S rho (t + ((goldilocksRunMap_signer S rho hn hv).symm ▸
      C).hold) → x ∈ honestKeysAt S rho (t + (S.params (pubOf E) hn).Δ) := by
    intro t x
    rw [hold, hC.hold]
    exact id
  have hhold := W.honest_hold
  have hready := fun a ha => (W.ready a ha).1
  have hprop := W.proposals
  have hfresh := W.fresh
  have hpub := W.publication
  simp only [goldilocksRunMap_trace, goldilocksRunMap_honest, goldilocksRunMap_validator,
    goldilocksRunMap_cut] at hacc hanc hheights hread hhold hready hprop hfresh hpub
  have h0 := W.timely.first
  have hl := W.last_mem
  have htime : ∀ a ∈ W.leaders, (simTraceAt S rho hn).time (W.cut a) =
      (S.params (pubOf E) hn).toParams.slotTime (W.block a).slot := fun a ha => (hprop a ha).2.2
  have good : ∀ a ∈ W.leaders, HonestBlock rho hn (W.block a) := fun a ha =>
    ⟨(W.block a).proposer, W.cut a, htime a ha ▸ shift _ _ (hhold a ha),
      Obligations.Growing.proposesAt_designated_at hrun (hready a ha) (hprop a ha), hprop a ha, rfl⟩
  obtain ⟨u, i, hu, h3⟩ := L.accepted_held hv (hready _ hl) (hacc _ hl)
  obtain ⟨ru, su⟩ := L.holds hv hu
  have held := fun a ha =>
    ancestor_held rho hn hv hc hu (hanc a ha _ hl (W.le_last a ha)) h3
  -- the height of an anchor is the same in every honest store
  have step : ∀ a ∈ W.leaders, ∀ b ∈ W.leaders, a + W.gap ≤ b →
      ((nodeAt (compiledHost S (pubOf E) hn) rho u i).fg.σ (W.block a).root).h + 1 ≤
        ((nodeAt (compiledHost S (pubOf E) hn) rho u i).fg.σ (W.block b).root).h := by
    intro a ha b hb hab
    obtain ⟨z, j, k, hz, hz', h1, h2, h3⟩ := hheights a ha b hb hab
    have mono := fun (m : Nat) q (hq : q < m) => hrun.time_mono hq.le
    have e1 := ProtocolBlocks.σ_eq_of_mem
      (held_reachable L.local_ L.stores (hrun.time_nonneg j) (mono j) hz) ru L.local_.coherent.1
      (held_tree_subset L.local_ L.stores (hrun.time_nonneg j) (mono j) hz) su h1 (held a ha).1
    have e2 := ProtocolBlocks.σ_eq_of_mem
      (held_reachable L.local_ L.stores (hrun.time_nonneg k) (mono k) hz') ru L.local_.coherent.1
      (held_tree_subset L.local_ L.stores (hrun.time_nonneg k) (mono k) hz') su h2 (held b hb).1
    rw [e1, e2] at h3
    exact h3
  have hslot : ∀ a ∈ W.leaders, (W.block a).slot = (W.block 0).slot + a := fun a ha => by
    rw [W.slots a ha, W.slots 0 h0]; rfl
  have hfin := ProtocolBlocks.finalizesAt_of_timelyLeaders ru W.timely
    (fun a ha => (held a ha).1) (fun a ha => (held a ha).2) hslot step
  have g2 : 2 ≤ W.last := by
    obtain ⟨-, m₁, hm, -, -, h1, -⟩ := W.timely
    exact (W.gap_two.trans h1).trans (W.le_last _ hm)
  have t3 := hslot _ hl
  have hΔ := E.ΔAC_pos
  have grid : ∀ s : Nat, (S.params (pubOf E) hn).toParams.slotTime s = (s : Time) * (4 * E.ΔAC) :=
    fun s => by change 4 * E.ΔAC * (s : Time) = _; ring
  rw [htime _ h0] at hfresh
  rw [htime _ hl] at hpub
  refine ⟨u, i, hu, W.block 0, (held 0 h0).1, W.block W.last, h3, good 0 h0, good _ hl,
    (held 0 h0).2, by omega, hfin, hfresh, ?_, hpub, fun v hr => ?_⟩
  · have h6 : ((W.block 0).slot : Time) + 2 ≤ (W.block W.last).slot := by exact_mod_cast (by omega)
    have h7 := mul_le_mul_of_nonneg_right h6 (by linarith : 0 ≤ 4 * E.ΔAC)
    have p : ((W.block W.last).slot : Time) * (4 * E.ΔAC) + E.ΔAC ≤
        q + delays rho ((healthyAdvert A).params.latency .final idx) := by
      rw [← grid]; exact hpub
    have g : ((W.block 0).slot : Time) * (4 * E.ΔAC) + 6 * E.ΔAC ≤
        q + delays rho ((healthyAdvert A).params.latency .final idx) := by linarith
    rw [← grid] at g
    exact g
  · have hD0 : 0 ≤ q + delays rho ((healthyAdvert A).params.latency .final idx) := by
      have := mul_nonneg (Int.natCast_nonneg ((healthyAdvert A).params.latency .final idx)) hΔ.le
      have h0 : 0 ≤ healFrom (healthyAdvert A) rho .final idx gst :=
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
          (q + delays rho ((healthyAdvert A).params.latency .final idx)))) =
        (nodeAt (compiledHost S (pubOf E) hn) rho v ((reads rho).endCut
          (q + delays rho ((healthyAdvert A).params.latency .final idx)))).fg.F :=
      congrArg Store.F hs
    have hF' := e ▸ hF
    obtain ⟨m, a⟩ := ancestor_held rho hn hv hc hvc hF' (Store.cache_invariants _ _ _ _ rv).1
    have p := held_anc_prefix rv a
    rwa [ProtocolBlocks.σ_eq_of_mem rv ru L.local_.coherent.1 sv su m (held 0 h0).1] at p

/-- **The honest proposals of a healthy run are on one chain**, once a final query fits in the
run. -/
theorem compiled_chained
    (hb : healFrom (healthyAdvert A) rho .final idx gst +
      delays rho ((healthyAdvert A).params.latency .final idx) ≤ rho.horizon) :
    Chained (compiledHost S (pubOf E) hn) rho (healFrom (healthyAdvert A) rho .final idx gst)
      (HonestBlock rho hn) := by
  refine chained_iff.2 fun u k X u' k' Y hu hu' hX hY ⟨z, m, gX⟩ ⟨z', m', gY⟩ hs hlt h6 => ?_
  have L := compiled_link rho hn hv hc
  obtain ⟨fgHold, C, hC, h⟩ := Obligations.Growing.localSuppliers S A rho hn hv
  have hΔ := E.ΔAC_pos
  -- a timely start has an honest proposer, which is all that the other outputs ask for
  have hsingle : (Sys (goldilocks S) V).prog (shapeProgress (goldilocks S) V) (K S A) .available idx
      ((Sys (goldilocks S) V).ready (K S A) gst ⟨E, rho⟩)
      ((Sys (goldilocks S) V).heal (K S A) .available idx gst ⟨E, rho⟩) ⟨E, rho⟩ := by
    have h2 := hled.single
    refine h2.mono le_rfl ?_
    have hl : delays rho ((healthyAdvert A).params.latency .final idx) =
        (4 * ((idx.1 : Nat) + A.span) + 1 : Time) * E.ΔAC := by
      change ((healthyLatency S A .final idx.1 : Nat) : Time) * _ = _
      unfold healthyLatency
      push_cast
      rfl
    have h0 : (0 : Time) ≤ ((idx.1 : Nat) : Time) * E.ΔAC :=
      mul_nonneg (Int.natCast_nonneg _) hΔ.le
    rw [hl] at hb
    rw [show min rho.horizon rho.point.horizon = rho.horizon from min_self _]
    change healFrom (healthyAdvert A) rho .final idx gst ≤
      rho.horizon - (A.span : Time) * (4 * E.ΔAC)
    linarith
  have heal := healedFrom_heal (by norm_num [CommitteeHalfFit, Params.standard]) hv hc h
    (Or.inl rfl) idx gst hH hsingle ?_ hs
  · rw [goldilocksRunMap_trace, goldilocksRunMap_honest, goldilocksRunMap_proposer] at heal
    obtain ⟨mX, a⟩ := ancestor_held rho hn hv hc hu' (heal _ _ _ _ _ _ _ _ le_rfl hlt h6 gX gY) hY
    obtain ⟨ru, su⟩ := L.holds hv hu
    obtain ⟨rv, sv⟩ := L.holds hv hu'
    have p := held_anc_prefix rv a
    rwa [ProtocolBlocks.σ_eq_of_mem rv ru L.local_.coherent.1 sv su mX hX] at p
  · have := mul_nonneg (Int.natCast_nonneg ((healthyAdvert A).params.latency .final idx)) hΔ.le
    change healFrom (healthyAdvert A) rho .final idx gst ≤ rho.horizon
    unfold delays at hb
    linarith

end Run

section Policy
variable {S : Setup} {M : Mechanism} (hS : S.quorum = M.quorum) (hM : M.HandsOver)
  (A : HealthyAssumptions S)
  (rho : Model.Run (goldilocksFamily S) E) (hn : 1 ≤ (pubOf E).n)
  (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision) {i : (healthyAdvert A).Idx} {gst : Time}
  (service : HealthyService (healthyAdvert A) rho gst)
  (bound : FaultsBelow (healthyAdvert A) M
    (goldilocksHost S (pubOf E) hn) rho)
  (led : LedOn (goldilocksLeaders S) (healthyAdvert A) rho .final i
    (readyFrom (healthyAdvert A) rho gst) rho.horizon)
include hS hM hv hc service bound led

/-- **Fresh finality of Goldilocks**, on a healthy run within the weight bound. -/
theorem goldilocks_freshFinal :
    FreshFinal M (delays rho (healthyAdvert A).params.catchUp)
      (goldilocksHost S (pubOf E) hn) rho
      (healFrom (healthyAdvert A) rho .final i gst)
      ((healthyAdvert A).params.latency .final i - 1)
      ((healthyAdvert A).params.latency .final i + 1) := by
  refine of_compiled_led S (p := fun F L N => ∀ rho : Model.Run F E,
    rho.ExecutionValid → ¬ rho.HashCollision → HealthyService (healthyAdvert A) rho gst →
    FaultsBelow (healthyAdvert A) M (N (pubOf E) hn) rho →
    LedOn L (healthyAdvert A) rho .final i (readyFrom (healthyAdvert A) rho gst)
      rho.horizon →
    FreshFinal M (delays rho (healthyAdvert A).params.catchUp) (N (pubOf E) hn) rho
      (healFrom (healthyAdvert A) rho .final i gst)
      ((healthyAdvert A).params.latency .final i - 1)
      ((healthyAdvert A).params.latency .final i + 1))
    (fun rho hv hc service bound led => ?_) rho hv hc service bound led
  have hH := compiled_healthyFacts hS hM A rho hn hv hc service bound
  refine (compiled_link rho hn hv hc).freshFinal_of_windows hv (host_counts hS)
    ?_ ?_ service (compiled_chained A rho hn hv hc hH (finalLed_of_prog (prog_of_led led)))
    (compiled_finalWindows A rho hn hv hc hH (finalLed_of_prog (prog_of_led led)))
  · exact Nat.le_add_left 1 _
  · refine ProtocolBlocks.ready_le_heal E.ΔAC_pos ?_
    change ((healthyCatchUp _ A : Nat) : Time) + 1 ≤ (healthyHeal _ A .final i.1 : Nat)
    exact_mod_cast (show healthyCatchUp _ A + 1 ≤ healthyHeal _ A .final i.1 by
      rw [healthyHeal_val]; have := healthyMargin_ge S A i.1; omega)

/-- **Requests take effect by the public deadline** (`SetCorrect.effective`). -/
theorem goldilocks_effective {r : Nat} (h1 : 1 ≤ r) (hR : M.Settles r) {u : V} {k : Nat} {v : V}
    {j : Nat} (hu : HonestCut rho u k) (hj : j ≤ rho.events.length)
    (hr : rho.point.Ready (delays rho (healthyAdvert A).params.catchUp) v (rho.cutTime j))
    (ht : takesEffect (healthyAdvert A) M (settleBy r (healthyAdvert A))
      (goldilocksHost S (pubOf E) hn) rho i gst u k ≤ rho.cutTime j) :
    let N := goldilocksHost S (pubOf E) hn
    tablesOf M N (headAt N rho v j) ≠ [] ∧ ∀ H ∈ tablesOf M N (headAt N rho v j),
      requests (finalChain (nodeAt N rho u k)) <+: H :=
  have h : 1 ≤ (healthyAdvert A).params.latency .final i := Nat.le_add_left 1 _
  effective_of_freshFinal h1 hM hR (meetsObligations_admissible S A).catchUp_pos
    (by omega) (by omega) (goldilocks_freshFinal hS hM A rho hn hv hc service bound led)
    (goldilocks_finalFacts S hS hM E hn
      (meetsObligations_optimalFaultTolerance S A).β_eq.le rho hv hc)
    bound (goldilocks_headFacts S hS E hn rho hv hc) hu hj hr ht

end Policy
end Consensus.Goldilocks.TableRule
end

module
public import ConsensusLeanLayers.Slots.ChangingGoldilocks
public import ConsensusLeanLayers.Slots.TodayRunQuorum
public import ConsensusLeanLayers.Slots.TodayRunLeaders
import ConsensusLeanLayers.Slots.ChangingProof
import ConsensusLeanLayers.Slots.NamesProof
import ConsensusLeanLayers.Slots.TodayRunBacked
import ConsensusLeanLayers.Slots.TodayRunBlocks
import ConsensusLeanLayers.Slots.TodayRunCorrect
import ConsensusLeanLayers.Slots.TodayRunEngine
import ConsensusLeanLayers.Slots.TodayRunFinalProof
import ConsensusLeanLayers.Slots.TodayRunHeads
import ConsensusLeanLayers.Slots.TodayRunHealthyProof
import ConsensusLeanLayers.Slots.TodayRunRecoveryLiveProof
import ConsensusLeanLayers.Slots.TodayRunRecoveryProof
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.MassExit
import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Rotation
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.FinalAgree
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.GoldilocksLink
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.HealthyFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Offline
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.View
import ConsensusLean.Lemmas.Model.OneRun
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.FinalWindow
import ConsensusLeanLayers.Check.TodayFinalityProof

public section

/-! # Goldilocks while its validator set changes: the proof

* **The certified bounds give what a run of nodes needs of the quorum rule**: `NoFaultyQuorum` gives
  `NoneAlone`, and `FaultsBelow` gives `Counted`. Both are in the library.
* **Leaders' blocks become final** (`leadersFinal`): four leaders come within the final latency, and
  the chain gains three heights from the first to the last (`window`).
* Requests follow (`Changing.requestsRun`), and everything else is proved for any quorum rule. -/

namespace Consensus.Layers.Slots.Changing

open Consensus Consensus.Model Goldilocks Goldilocks.TableRule Goldilocks.AsChainShape
open Goldilocks.Simulation Goldilocks.DynastyRule Shape TodayRun

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} {on : Bool}

/-! ## Stores at the end of an event -/

/-- The store of an honest node between two events is one of the run. -/
private theorem store_at (hc : Faithful S rho on) {v : V} {i : Nat} (h : HonestCut rho v i) :
    (reading S rho hn).IsStore (nodeAt (compiledHost S (pubOf E) hn) rho v i).fg := by
  have hv : rho.ExecutionValid := ⟨hc.valid, hc.signed⟩
  have L := compiled_link rho hn hv hc.digests
  have laws := (Model.sysOf_laws _ (compiled (goldilocks S)) V).trace ⟨E, rho⟩ hv
  have h0 := laws.cutTime_mono 0 i (Nat.zero_le i) h.1
  have hy := (L.honest _ (laws.cutTime_le_horizon i h.1) v).2 h.2
  rw [← L.state i h.1 v]
  exact isStore hc h0 (L.before i h.1) hy

variable [Ordered S rho hn]

/-- Below a block, a store has the block of each name that is a block of the run. -/
private theorem anc_of_le (hc : Faithful S rho on) {st : Store (params (E := E) S hn).toParams _}
    (hs : (reading S rho hn).IsStore st) {X Y : Blk (params (E := E) S hn)} (hX : X ∈ held S rho hn)
    (hY : Y ∈ st.tree) (h : (⟨X.root⟩ : TodayRun.Name S rho hn) ≤ ⟨Y.root⟩) :
    X ∈ st.tree ∧ st.Anc X Y := by
  obtain ⟨A, hA, e, ha⟩ := (hs.below_iff (sound hc) hY).1 h
  obtain rfl : A = X := (coherent hc).1 (hs.sub hA) hX e
  exact ⟨hA, ha⟩

/-- **A chain below another one is its beginning**, also in two stores. -/
private theorem prefix_of_le (hc : Faithful S rho on)
    {st st' : Store (params (E := E) S hn).toParams _} (hs : (reading S rho hn).IsStore st)
    (hs' : (reading S rho hn).IsStore st') {X Y : Blk (params (E := E) S hn)} (hX : X ∈ st.tree)
    (hY : Y ∈ st'.tree) (h : (⟨X.root⟩ : TodayRun.Name S rho hn) ≤ ⟨Y.root⟩) :
    (st.σ X.root).chain <+: (st'.σ Y.root).chain := by
  obtain ⟨h1, h2⟩ := anc_of_le hc hs' (hs.sub hX) hY h
  rw [← hs.chain_eq (sound hc) hX, hs'.chain_eq (sound hc) h1]
  exact Goldilocks.held_anc_prefix hs'.reachable h2

/-! ## Leaders' blocks become final -/

omit [Ordered S rho hn] in
/-- **Leaders' blocks become final** while the set changes. -/
theorem leadersFinal {A : ContractAssumptions S} {X : (goldilocksAdvert A).Idx} {gst : Time}
    (hc : Faithful S rho on) (hQ : Counted S rho hn)
    (h : Dynamic.HealthyService (goldilocksAdvert A) rho gst)
    (hled : LedOn (shapeLeaders S) (goldilocksAdvert A) rho .final X
      (readyFrom (goldilocksAdvert A) rho gst) rho.horizon) :
    LeadersFinal (goldilocksAdvert A) (compiledHost S (pubOf E) hn) rho X gst
      fun B => ∃ n k, Leads S rho hn (n + 1) k B where
  windows := by
    refine finalWindows_iff.2 fun q hq hz ⟨u, hu⟩ => ?_
    -- the four leaders of the pattern, `m` slots apart
    set m := A.finalSlots with hmdef
    have hm : 1 ≤ m := (le_trans one_le_two A.two_le_fgSlots).trans (Nat.le_add_right _ _)
    have hT : Today.Timely {j | ∃ i : Fin 4, j = i * m} m S.δt := .four A.timeout hm
    have e : delays rho ((goldilocksAdvert A).params.latency .final X) =
        ((X.1 : Nat) : Time) * (4 * E.ΔAC) + ((3 * m : Nat) : Time) * (4 * E.ΔAC) + E.ΔAC := by
      change ((4 * ((X.1 : Nat) + 3 * m) + 1 : Nat) : Time) * E.ΔAC = _
      push_cast
      ring
    have p1 : 0 ≤ ((X.1 : Nat) : Time) * (4 * E.ΔAC) :=
      Int.mul_nonneg (Int.natCast_nonneg _) (by linarith [E.ΔAC_pos])
    have p2 : 0 ≤ ((3 * m : Nat) : Time) * (4 * E.ΔAC) :=
      Int.mul_nonneg (Int.natCast_nonneg _) (by linarith [E.ΔAC_pos])
    have hreach : healFrom (goldilocksAdvert A) rho .final X gst +
        delays rho ((goldilocksAdvert A).params.latency .final X) ≤ rho.horizon :=
      (Int.add_le_add_right hq _).trans hz
    have hav := (led_timely (A := A.healthy) hled).available hreach
    obtain ⟨n, c1, c2, c3⟩ := leaders_come (X := (X.1 : Nat)) hled le_rfl (t := q)
      ((ready_heal (A := A.healthy)).trans hq) (by
        have e2 : ((goldilocksAdvert A).progress .final X).len = (X.1 : Nat) + 3 * m := by
          change (X.1 : Nat) + max 0 (max m (max (2 * m) (max (3 * m) 0))) = _
          omega
        rw [e2]
        rw [e] at hz
        push_cast at hz ⊢
        linarith [E.ΔAC_pos])
    have h2 : time E (4 * (n + 3 * m) + 5) ≤
        q + delays rho ((goldilocksAdvert A).params.latency .final X) := by
      have e3 : time E (4 * (n + 3 * m) + 5) =
          time E (4 * (n + 1)) + ((3 * m : Nat) : Time) * (4 * E.ΔAC) + E.ΔAC := by
        unfold time
        push_cast
        ring
      rw [e3, e]
      linarith
    have o3 : 3 * m ∈ {j | ∃ i : Fin 4, j = i * m} := ⟨3, rfl⟩
    have top : ∀ j ∈ {j | ∃ i : Fin 4, j = i * m}, j ≤ 3 * m := by
      rintro _ ⟨i, rfl⟩
      exact Nat.mul_le_mul_right m (by omega)
    obtain ⟨o, k, P, lead, chain, up, M, hM, all⟩ := window (A := A.healthy) hc hQ h hav hT top
      (hq.trans_lt c1) (h2.trans hz) (by
        rintro _ ⟨⟨i, hi⟩, rfl⟩
        refine c3 _ ?_
        change i * m ∈ [0, m, 2 * m, 3 * m]
        obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        all_goals simp)
    have all := fun v hv => (all _ o3 (top M hM)).2 v hv
    have hΔ := E.ΔAC_pos
    have h0 := (time_nonneg _).trans h2
    have reads := fun v (hv : rho.point.Ready (delays rho (goldilocksAdvert A).params.catchUp) v _)
      => read_later (hn := hn) (c := delays rho (goldilocksAdvert A).params.catchUp) (v := v) hc
        (engineFollows hc le_rfl (.inl le_rfl)) h2 hv catch_up hz
    have hh := fun v (hv : rho.point.Ready (delays rho (goldilocksAdvert A).params.catchUp) v _)
      hf => hv.1 (rho.point.faultyAt_mono h2 hf)
    have L := compiled_link rho hn ⟨hc.valid, hc.signed⟩ hc.digests
    -- the store of a reader
    have cut := fun v (hv : rho.point.Ready (delays rho (goldilocksAdvert A).params.catchUp) v _) =>
      honestCut_endCut (rho := rho) h0 hv.1
    have eq := fun v hv => (congrArg (fun y => ((simTraceAt S rho hn).state y _).fg)
      (ownOf_rfl rho v).symm).trans (L.state _ (cut v hv).1 v)
    have store := fun v hv => store_at (hn := hn) hc (cut v hv)
    obtain ⟨B, hB, eB⟩ := (reads u hu).1 _ (all u (hh u hu)).1
    obtain rfl : B = P (3 * m) :=
      (coherent hc).1 ((store u hu).sub (eq u hu ▸ hB)) (lead _ o3).2 eB
    replace hB := eq u hu ▸ hB
    have held := fun j hj => anc_of_le hc (store u hu) (lead j hj).2 hB (chain j hj _ o3 (top j hj))
    obtain ⟨hA, hAB⟩ := held 0 hT.first
    have slot : ∀ j ∈ {j | ∃ i : Fin 4, j = i * m}, (P j).slot = n + j + 1 :=
      fun j hj => (lead j hj).1.slot
    have grid : ∀ s, (params (E := E) S hn).toParams.slotTime s = time E (4 * s) := fun s => by
      change 4 * E.ΔAC * (s : Time) = _
      unfold time
      push_cast
      ring
    refine ⟨u, _, cut u hu, P 0, hA, P (3 * m), hB, ⟨_, _, (lead 0 hT.first).1⟩,
      ⟨_, _, (lead _ o3).1⟩, hAB, ?_, ?_, ?_, ?_, ?_, fun v hv => ?_⟩
    · rw [slot 0 hT.first, slot _ o3]
      omega
    · refine ProtocolBlocks.finalizesAt_of_timelyLeaders (store u hu).reachable
        ⟨hT.first, hT.served⟩ (fun j hj => (held j hj).1) (fun j hj => (held j hj).2)
        (fun j hj => by rw [slot j hj, slot 0 hT.first]; omega) fun i hi j hj hij => ?_
      have := up i hi j hj hij
      rw [← (store u hu).chain_eq (sound hc) (held i hi).1,
        ← (store u hu).chain_eq (sound hc) (held j hj).1]
      exact this
    · change _ < (params (E := E) S hn).toParams.slotTime _
      rwa [grid, slot 0 hT.first]
    · change (params (E := E) S hn).toParams.slotTime _ + _ ≤ _
      rw [grid, slot 0 hT.first]
      refine le_trans ?_ h2
      have : time E (4 * (n + 0 + 1)) + 6 * E.ΔAC = time E (4 * (n + 1) + 6) := by
        unfold time
        push_cast
        ring
      exact this.le.trans (time_le (by omega))
    · change (params (E := E) S hn).toParams.slotTime _ + _ ≤ _
      rw [grid, slot _ o3]
      refine le_trans (le_of_eq ?_) h2
      unfold time
      push_cast
      ring
    · exact prefix_of_le hc (store u hu) (store v hv) hA
        (Store.cache_invariants _ _ _ _ (store v hv).reachable).1
        ((all v (hh v hv)).2.trans ((reads v hv).2.trans_eq (by rw [eq v hv])))
  chained := by
    refine fun hz => chained_iff.2 fun u i B u' i' B' hu hu' hB hB' ⟨n, k, L⟩ ⟨n', k', L'⟩ h1 h2
      h3 => ?_
    have grid : ∀ s, (params (E := E) S hn).toParams.slotTime s = time E (4 * s) := fun s => by
      change 4 * E.ΔAC * (s : Time) = _
      unfold time
      push_cast
      ring
    change _ ≤ (params (E := E) S hn).toParams.slotTime _ at h1
    change (params (E := E) S hn).toParams.slotTime _ + _ ≤ _ at h3
    rw [grid, L.slot] at h1
    rw [grid, L'.slot] at h3
    rw [L.slot, L'.slot] at h2
    have hΔ := E.ΔAC_pos
    have hreach : healFrom (goldilocksAdvert A) rho .final X gst ≤ rho.horizon :=
      (Int.le_add_of_nonneg_right (Int.mul_nonneg (Int.natCast_nonneg _) hΔ.le)).trans hz
    obtain ⟨o, h4⟩ := leaders_above (A := A.healthy) hc hQ h
      ((led_timely (A := A.healthy) hled).available hz) hreach L L' h1 (by omega)
      (le_trans (le_add_of_nonneg_right (by linarith [E.ΔAC_pos])) h3)
    exact prefix_of_le hc (store_at hc hu) (store_at hc hu') hB hB' h4

omit [Ordered S rho hn] in
/-- **Leaders carry transactions.** -/
private theorem carries (A : ContractAssumptions S) (hc : Faithful S rho on) :
    Carries (goldilocksAdvert A) (compiledHost S (pubOf E) hn) rho
      fun B => ∃ n k, Leads S rho hn (n + 1) k B := by
  rintro B ⟨n, k, L⟩ hz
  have grid : (params (E := E) S hn).toParams.slotTime B.slot = time E (4 * (n + 1)) := by
    rw [L.slot]
    change 4 * E.ΔAC * ((n + 1 : Nat) : Time) = _
    unfold time
    push_cast
    ring
  change (params (E := E) S hn).toParams.slotTime _ ≤ _ at hz
  rw [grid] at hz
  obtain ⟨p, h1, h2⟩ := L.txs hc hz
  refine ⟨p, ?_⟩
  change rho.point.Ready _ _ ((params (E := E) S hn).toParams.slotTime _) ∧
    _ = mempool _ _ ((params (E := E) S hn).toParams.slotTime _)
  rw [grid]
  exact ⟨h1, h2⟩

/-! ## What the certified bounds give -/

section Glue

variable {M : Mechanism}

/-- `NoFaultyQuorum` gives what sleepy runs and outages need. -/
private theorem noneAlone (hS : S.quorum = M.quorum) (hc : Faithful S rho on)
    (h : Dynamic.NoFaultyQuorum (views M (compiledHost S) (pubOf E)) rho)
    (hn : 1 ≤ Fintype.card V) : NoneAlone S rho hn := by
  have hv : rho.ExecutionValid := ⟨hc.valid, hc.signed⟩
  have := compiled_faultyFail S hS rho hn hv hc.digests ((noFaultyQuorum_view hn).1 h) rho.horizon
  rwa [goldilocksRunMap_trace, goldilocksRunMap_honest] at this

/-- `FaultsBelow` gives what healthy runs need. -/
private theorem quorate (hS : S.quorum = M.quorum) (hM : M.HandsOver) (A : ContractAssumptions S)
    (hc : Faithful S rho on)
    (h : Dynamic.FaultsBelow (goldilocksAdvert A) (views M (compiledHost S) (pubOf E)) rho)
    (hn : 1 ≤ Fintype.card V) : Counted S rho hn :=
  have h := compiled_quorumFacts hS hM (K := goldilocksAdvert A)
    (Obligations.meetsObligations_optimalFaultTolerance S A.healthy).β_eq.le rho hn
    ⟨hc.valid, hc.signed⟩ hc.digests ((faultsBelow_view hn).1 h) rho.horizon
  ⟨h.faulty, h.pass, h.agree, h.entry⟩

/-! ## The guarantees -/

/-- **Sleepy, and through an outage**, for every rule. -/
theorem sleepyCorrect (hS : S.quorum = M.quorum) :
    Dynamic.SleepyCorrect (goldilocksLeaders S) (goldilocksSleepyAdvert S)
      (views M (goldilocksHost S)) := by
  refine of_compiled_led S (p := fun F L N =>
    Dynamic.SleepyCorrect L (goldilocksSleepyAdvert S) (views M N)) fun V _ _ E rho hs => ?_
  refine or_failure_of_valid hs fun hv hd => ?_
  have hc : Faithful S rho S.optimistic := ⟨hs, hv.2, hd, rfl⟩
  exact sleepyRun_of hc (fun h => ⟨h.1, noneAlone hS hc h.2⟩)
    fun _ _ _ h => ⟨h.1, noneAlone hS hc h.2⟩

/-- **What a healthy run gives for requests**: its rows, whose shape does not depend on the set. And
every request becomes final by the final latency. -/
theorem goldilocks_healthyRows (hS : S.quorum = M.quorum) (hM : M.HandsOver)
    (A : ContractAssumptions S) (hn : 1 ≤ Fintype.card V) (rho : Run (goldilocksFamily S) E)
    (hv : rho.ExecutionValid) (hd : ¬ rho.HashCollision) : ∀ i gst,
      HealthyRows (goldilocksLeaders S) (goldilocksAdvert A) M (goldilocksHost S (pubOf E) hn)
        ((goldilocksAdvert A).params.latency .final) rho i gst ∧
      (HealthyService (goldilocksAdvert A) rho gst →
        FaultsBelow (goldilocksAdvert A) M (goldilocksHost S (pubOf E) hn) rho →
        LedOn (goldilocksLeaders S) (goldilocksAdvert A) rho .final i
          (readyFrom (goldilocksAdvert A) rho gst) rho.horizon →
          Requested (goldilocksAdvert A) (goldilocksHost S (pubOf E) hn) rho i gst) := by
  have hs : rho.StructuralValid := hv.1
  revert rho
  refine of_compiled_led S (p := fun F L N => ∀ rho : Run F E, rho.ExecutionValid →
    ¬ rho.HashCollision → rho.StructuralValid → ∀ i gst,
      HealthyRows L (goldilocksAdvert A) M (N (pubOf E) hn)
        ((goldilocksAdvert A).params.latency .final) rho i gst ∧
      (HealthyService (goldilocksAdvert A) rho gst →
        FaultsBelow (goldilocksAdvert A) M (N (pubOf E) hn) rho →
        LedOn L (goldilocksAdvert A) rho .final i (readyFrom (goldilocksAdvert A) rho gst)
          rho.horizon → Requested (goldilocksAdvert A) (N (pubOf E) hn) rho i gst)) ?_
  intro rho hv hd hs i gst
  have hc : Faithful S rho S.optimistic := ⟨hs, hv.2, hd, rfl⟩
  have grows := fun service bound led => leadersFinal (A := A) (X := i) (gst := gst) hc
    (quorate hS hM A hc ((faultsBelow_view hn).2 bound) hn) service led
  have asked := fun service bound led => requested (compiled_link rho hn hv hd) hv
    (grows service bound led) (carries A hc) (Nat.succ_le_succ (Nat.zero_le _)) service.1
  refine ⟨healthyRows (compiled_link rho hn hv hd) hv (host_counts hS)
    (Nat.succ_le_succ (Nat.zero_le _)) ?_ (fun service bound led => ⟨_, grows service bound led⟩)
    fun service bound led _ _ _ awake x t t' hx hdec hle hh calm v =>
      requested_iff.1 (asked service bound led) x t t' hx hdec hle hh v
        ⟨fun hf => Finset.notMem_empty v (calm ▸ hf), fun _ _ _ => awake _ _⟩, asked⟩
  -- nodes are ready before the heal point
  have hΔ := E.ΔAC_pos
  change max gst 0 + ((12 : Nat) : Time) * E.ΔAC + 1 ≤
    max gst 0 + (((goldilocksAdvert A).params.heal .final i : Nat) : Time) * E.ΔAC
  have h1 : 20 ≤ (goldilocksAdvert A).params.heal .final i := by
    change 20 ≤ contract_heal S A .final i.1
    unfold contract_heal healMargin
    have := S.two_le_k
    omega
  have h2 := mul_le_mul_of_nonneg_right (Int.ofNat_le.2 h1) hΔ.le
  push_cast at h2 ⊢
  linarith [Int.add_one_le_iff.2 hΔ]

/-- **Healthy**, for every rule that hands over and settles. -/
theorem healthyCorrect_of {n : Nat} (hS : S.quorum = M.quorum) (hM : M.HandsOver)
    (one : 1 ≤ n) (settles : M.Settles n) (A : ContractAssumptions S) :
    Dynamic.HealthyCorrect (goldilocksLeaders S) (goldilocksAdvert A)
      (views M (goldilocksHost S)) (lag n (goldilocksAdvert A)) := by
  intro V _ _ E rho hs
  refine or_failure_of_valid hs fun hv hd => ?_
  let K := goldilocksAdvert A
  let W := views M (goldilocksHost S)
  have hβ : K.params.β ≤ 1 / 3 :=
    (Obligations.meetsObligations_optimalFaultTolerance S A.healthy).β_eq.le
  have key : HealthyRun (goldilocksLeaders S) K rho ((Dynamic.regimes K W).healthy rho) := by
    revert rho
    refine of_compiled_led S (p := fun F L N => ∀ rho : Run F E, rho.StructuralValid →
      rho.ExecutionValid → ¬ rho.HashCollision →
        HealthyRun L K rho ((Dynamic.regimes K (views M N)).healthy rho)) ?_
    intro rho hs hv hd
    have hc : Faithful S rho S.optimistic := ⟨hs, hv.2, hd, rfl⟩
    exact healthyRun_of A.healthy hc
      (healthy := (Dynamic.regimes K (views M (compiledHost S))).healthy rho)
      fun _ h => ⟨h.1, quorate hS hM A hc h.2⟩
  refine ⟨key, ?_⟩
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hn
  · have : IsEmpty V := Fintype.card_eq_zero_iff.1 h0
    exact requestsRun_empty
  · exact requestsRun hn (goldilocks_finalFacts S hS hM E hn hβ rho hv hd)
      (goldilocks_headFacts S hS E hn rho hv hd) hM one settles
        (Nat.succ_le_succ (Nat.zero_le _))
        (fun i gst => (goldilocks_healthyRows hS hM A hn rho hv hd i gst).2)
        fun i gst => (goldilocks_healthyRows hS hM A hn rho hv hd i gst).1

end Glue

/-- **Goldilocks keeps its guarantees while its validator set changes.** -/
theorem goldilocksChanging : GoldilocksChanging := fun _ =>
  ⟨sleepyCorrect rfl, healthyCorrect_of rfl dynasty_handsOver (by decide : 1 ≤ 3) dynasty_settles⟩

end Consensus.Layers.Slots.Changing

set_option linter.style.whitespace false
set_option linter.style.longLine false

/-- info: 'Consensus.Layers.Slots.Changing.goldilocksChanging' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.Changing.goldilocksChanging
end

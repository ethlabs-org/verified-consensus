module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.RunMap
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Layer1Proofs
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.ClaimTransports
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Compose.GoldilocksBridge
public import ConsensusLean.Instances.Goldilocks.Statements.Obligations
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.WalkFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Run
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.StockFacts

public section

/-! # Sleepy window discharge at the canonical engine map

Local threshold and look-ahead fits are explicit: an arbitrary local-correctness
witness does not fix its data.
The population quorum is a separate consequence of the half-threshold population
regime, not of the committee count. No stored-clock read transport is asserted.
The run's own indexed point (`goldilocksPoint`) also carries the outage participation clauses
(`goldilocks_outageTransport`, with `goldilocksOutagePolicy`). At its data equations the local
supplier matches the endpoint contract's outage policy (`goldilocks_outageRecoveryBinding`).
-/

namespace Consensus.Goldilocks.Simulation

open AsChainShape Shape Blocks Generic
open Consensus.Model (pubOf)

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The canonical run committee is constant from a slot start to its vote time.
This is an instance obligation, not a law of arbitrary committee functions. -/
def GoldilocksSlotConstancy : Prop :=
  ∀ (S : Setup) (E : Env V) (rho : Model.Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ Fintype.card V) (s : Int),
    runCommittee S rho hn ((S.params (pubOf E) hn).ts s + (S.params (pubOf E) hn).Δ) =
      runCommittee S rho hn ((S.params (pubOf E) hn).ts s)

omit [DecidableEq V] in
/-- Slot selection is unchanged at the vote offset, including negative slot indices. -/
theorem goldilocks_slot_constancy : GoldilocksSlotConstancy (V := V) := by
  intro S E rho hn s
  let sp := S.params (pubOf E) hn
  change runCommittee S rho hn (sp.ts s + sp.Δ) = runCommittee S rho hn (sp.ts s)
  have hd : 0 < sp.Δ := sp.toParams.hΔ
  have hs : sp.slot (sp.ts s + sp.Δ) = sp.slot (sp.ts s) := by
    by_cases h : 0 ≤ s
    · lift s to Nat using h
      rw [AC.slot_of_mem sp s (by linarith) (by
        simp only [AC.ACParams.ts]
        push_cast
        linarith), AC.slot_of_mem sp s le_rfl (by
        simp only [AC.ACParams.ts]
        push_cast
        linarith)]
    · have hn : s ≤ -1 := by omega
      have ht : sp.ts s + sp.Δ < 0 := by
        have := mul_le_mul_of_nonneg_left hn (show 0 ≤ 4 * sp.Δ by positivity)
        simp only [AC.ACParams.ts]
        linarith
      rw [AC.slot_of_neg ht, AC.slot_of_neg (by linarith : sp.ts s < 0)]
  exact runCommittee_eq_of_slot_eq S rho hn hs

/-- Ready validators above a fraction `θ ≥ 1/2` of the ready and the faulty leave the faulty below
half of all validators, at the time of the count. -/
private theorem two_faulty_lt {W : Type} [Fintype W] (p : EnvPoint W) {θ : ℚ}
    {c t d : Time} (hθ : (1 / 2 : ℚ) ≤ θ) (hd : t ≤ d)
    (h : θ * (((p.retain d).readyAt c t).card + ((p.retain d).faultyAt t).card : ℚ) <
      ((p.retain d).readyAt c t).card) : 2 * (p.faultyAt t).card < Fintype.card W := by
  classical
  have hhalf := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hθ
    (show (0 : ℚ) ≤ ((p.retain d).readyAt c t).card + ((p.retain d).faultyAt t).card by
      positivity)) h
  have hlt : ((p.retain d).faultyAt t).card < ((p.retain d).readyAt c t).card := by
    exact_mod_cast (show (((p.retain d).faultyAt t).card : ℚ) < ((p.retain d).readyAt c t).card by
      linarith)
  have hdis : Disjoint ((p.retain d).readyAt c t) ((p.retain d).faultyAt t) :=
    Finset.disjoint_left.mpr fun v hv hf => (Finset.mem_filter.mp hv).2.1 hf
  have hcard := Finset.card_le_univ (s := (p.retain d).readyAt c t ∪ (p.retain d).faultyAt t)
  rw [Finset.card_union_of_disjoint hdis] at hcard
  have hfc : (p.faultyAt t).card ≤ ((p.retain d).faultyAt t).card :=
    Finset.card_le_card (p.faultyAt_mono hd)
  omega

section StockFacts
variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup) [S.Stock]
  (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V) (hv : rho.ExecutionValid)
  (K : Contract ProgressReq)

include hv in
/-- At the stock rule, a faulty minority at every time gives `FaultyFail`. -/
private theorem faultyFail_of_minority
    (h : ∀ t, 0 ≤ t → t ≤ rho.horizon → 2 * (rho.point.faultyAt t).card < Fintype.card V) :
    FaultyFail (goldilocksRunMap S rho hn hv).trace (goldilocksRunMap S rho hn hv).honest
      rho.horizon := by
  rw [goldilocksRunMap_trace, goldilocksRunMap_honest]
  refine Compose.Growing.SleepyKernel.faultyFail_of_two (simTraceAt_goldilocksRun S rho hn hv)
    fun t h0 ht => ?_
  have e := (goldilocksRunMap S rho hn hv).faulty_ncard ht
  rw [goldilocksRunMap_honest] at e
  rw [e]
  exact h t h0 ht

/-- **At the stock rule, the participation of a sleepy run gives `FaultyFail`.** -/
theorem goldilocks_sleepyFaultyFail (hθ : (1 / 2 : ℚ) ≤ K.params.θ) :
    SleepyFaultyFail (goldilocksRunMap S rho hn hv) K := by
  intro _ hs
  refine faultyFail_of_minority S rho hn hv fun t h0 ht => ?_
  refine two_faulty_lt rho.point (c := (Sys (goldilocks S) V).cDur K ⟨E, rho⟩)
    (d := rho.point.lookAhead ((Sys (goldilocks S) V).aheadDur K ⟨E, rho⟩) t) hθ
    (le_min (le_add_of_nonneg_right ?_) ht) (hs.2.1 t h0 ht)
  exact mul_nonneg (Int.natCast_nonneg _) E.ΔAC_pos.le

/-- **At the stock rule, the participation of a run with an outage gives `FaultyFail`.** -/
theorem goldilocks_outageFaultyFail (hθ : (1 / 2 : ℚ) ≤ K.params.θ) :
    OutageFaultyFail (goldilocksRunMap S rho hn hv) K := by
  intro _ T b₀ b₁ hs
  refine faultyFail_of_minority S rho hn hv fun t h0 ht => ?_
  refine two_faulty_lt rho.point
    (c := max ((Sys (goldilocks S) V).cDur K ⟨E, rho⟩) ((K.params.η : Time) * E.ΔAC - 1))
    (d := rho.point.lookAhead ((Sys (goldilocks S) V).aheadDur K ⟨E, rho⟩) t) hθ
    (le_min (le_add_of_nonneg_right ?_) ht) ?_
  · exact mul_nonneg (Int.natCast_nonneg _) E.ΔAC_pos.le
  · have h := hs.2.2.1 t h0 ht
    unfold EnvPoint.EtaReadyAbove at h
    split at h
    · exact h
    · classical
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (le_trans (by norm_num) hθ)) h
      have hdis : ∀ q : EnvPoint V, ∀ c t, Disjoint (q.readyAt c t) (q.faultyAt t) :=
        fun q c t => Finset.disjoint_left.mpr fun v hv hf => (Finset.mem_filter.mp hv).2.1 hf
      rw [← Nat.cast_add, ← Finset.card_union_of_disjoint (hdis _ _ _)]
      exact_mod_cast Finset.card_le_card
        (Finset.union_subset_union_left Finset.subset_union_left)

end StockFacts

/-- The run's environment point on the validator indices, with the honest sets, awake times
and horizon of the canonical run map. -/
noncomputable def indexedRunPoint {W : Type} [Fintype W] [DecidableEq W]
    {O : OutputSchema} {F₀ : Model.ProtocolFamily O} {E : Env V}
    (rho : Model.Run F₀ E) (key : W ≃ V) : EnvPoint W where
  env := {
    ΔAC := E.ΔAC
    ΔAC_pos := E.ΔAC_pos
    ΔFG := E.ΔFG
    ΔFG_pos := E.ΔFG_pos
    awake := fun y t => decide (E.awake (key y) t = true ∧ 0 ≤ t ∧ t ≤ rho.horizon) }
  faultyAt := fun t => (rho.faultyAt (min t rho.horizon)).preimage key key.injective.injOn
  faultyAt_mono := fun t u htu y hy => by
    simp only [Finset.mem_preimage] at hy ⊢
    exact rho.faultyAt_mono (min_le_min_right _ htu) hy
  horizon := rho.horizon
  submit := fun y t => rho.point.submit (key y) t

/-- The canonical point on the engine's validator keys. -/
noncomputable def goldilocksPoint {O : OutputSchema} {F₀ : Model.ProtocolFamily O} {E : Env V}
    (rho : Model.Run F₀ E) : EnvPoint (Fin (Fintype.card V)) := indexedRunPoint rho rho.key

omit [DecidableEq V] in
/-- Indexed points have the engine horizon. -/
theorem indexedRunPoint_horizon {W : Type} [Fintype W] [DecidableEq W]
    {O : OutputSchema} {F₀ : Model.ProtocolFamily O} {E : Env V}
    (rho : Model.Run F₀ E) (key : W ≃ V) : (indexedRunPoint rho key).horizon = rho.horizon := by rfl

section MapPoint

variable {P : Params} {A : NodeAC P} {O : OutputSchema} {I : Type} [DecidableEq I] [Countable I]
  {F : ChainShapeFamily O I} {E : Env V} {rho : Model.Run (compiled F) E}
  {payload : A.Blk → Set Nat} (M : RunMap rho payload)

/-- The indexed engine point has the map's honesty, wakefulness and horizon. -/
theorem _root_.Consensus.Goldilocks.Generic.RunMap.point_binding :
    RunPointBinding M.trace M.honest (indexedRunPoint rho M.validator) := by
  refine ⟨M.delta_eq.symm, ?_, ?_, ?_⟩
  · intro y t
    simpa only [EnvPoint.HonestAt, indexedRunPoint, Model.Run.point, Finset.mem_preimage] using
      M.honest_eq y t
  · intro y t
    simpa only [indexedRunPoint, decide_eq_true_eq] using M.awake_eq y t
  · exact M.horizon_eq

end MapPoint

section IndexedPoint

variable {W : Type} [Fintype W] [DecidableEq W] {O : OutputSchema}
  {F₀ : Model.ProtocolFamily O} {E : Env V} {rho : Model.Run F₀ E} (key : W ≃ V)

omit [DecidableEq V] in
/-- Ready validators map to the run's ready validators at bounded times. -/
theorem indexedRunPoint_readyAt (c t d : Time) (htb : t ≤ rho.horizon) :
    (((indexedRunPoint rho key).retain d).readyAt c t).map key.toEmbedding =
      (rho.point.retain (min d rho.horizon)).readyAt c t := by
  classical
  ext v
  simp only [Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨hyh, hyw⟩ := (Finset.mem_filter.mp hy).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · simpa only [EnvPoint.HonestAt, EnvPoint.retain, indexedRunPoint, Model.Run.point,
        Finset.mem_preimage] using hyh
    · intro u hu hut
      have := hyw u hu hut
      exact (of_decide_eq_true this).1
  · intro hv
    refine ⟨key.symm v, ?_, key.apply_symm_apply v⟩
    obtain ⟨hvh, hvw⟩ := (Finset.mem_filter.mp hv).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · simpa only [EnvPoint.HonestAt, EnvPoint.retain, indexedRunPoint, Model.Run.point,
        Finset.mem_preimage, Equiv.apply_symm_apply] using hvh
    · intro u hu hut
      apply decide_eq_true_eq.mpr
      refine ⟨?_, (le_max_left _ _).trans hu, hut.trans htb⟩
      simpa only [EnvPoint.retain, Model.Run.point, Equiv.apply_symm_apply] using hvw u hu hut

omit [DecidableEq V] in
/-- Faulty validators map to the run's faulty validators at the clamped retention time. -/
theorem indexedRunPoint_faultyAt (d t : Time) :
    (((indexedRunPoint rho key).retain d).faultyAt t).map key.toEmbedding =
      rho.faultyAt (min d rho.horizon) := by
  ext v
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, EnvPoint.retain, indexedRunPoint,
    Finset.mem_preimage]
  exact ⟨fun ⟨y, hy, he⟩ => he ▸ hy,
    fun hv => ⟨key.symm v, by simpa using hv, key.apply_symm_apply v⟩⟩

omit [DecidableEq V] in
/-- Validators honest and awake in a window map to the run's, inside `[0, horizon]`. -/
theorem indexedRunPoint_awakeIn (d a b : Time) (ha : 0 ≤ a) (hb : b ≤ rho.horizon) :
    (((indexedRunPoint rho key).retain d).awakeIn a b).map key.toEmbedding =
      (rho.point.retain (min d rho.horizon)).awakeIn a b := by
  classical
  ext v
  simp only [Finset.mem_map, EnvPoint.awakeIn, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, ⟨u, hau, hub, hh, hw⟩, rfl⟩
    refine ⟨u, hau, hub, ?_, (of_decide_eq_true hw).1⟩
    simpa only [EnvPoint.HonestAt, EnvPoint.retain, indexedRunPoint, Model.Run.point,
      Finset.mem_preimage, Equiv.toEmbedding_apply] using hh
  · rintro ⟨u, hau, hub, hh, hw⟩
    refine ⟨key.symm v, ⟨u, hau, hub, ?_, decide_eq_true_eq.mpr
      ⟨by rw [Equiv.apply_symm_apply]; exact hw, ha.trans hau, hub.trans hb⟩⟩,
      key.apply_symm_apply v⟩
    simpa only [EnvPoint.HonestAt, EnvPoint.retain, indexedRunPoint, Model.Run.point,
      Finset.mem_preimage, Equiv.apply_symm_apply] using hh

end IndexedPoint

section Point

variable {S : Setup} {E : Env V} {rho : Model.Run (compiled (goldilocks S)) E}

omit [DecidableEq V] in
theorem goldilocksPoint_horizon : (goldilocksPoint rho).horizon = rho.horizon :=
  indexedRunPoint_horizon rho rho.key

/-- The point is bound to the canonical run map. -/
theorem goldilocksPoint_binding (hn : 1 ≤ Fintype.card V) (hv : rho.ExecutionValid) :
    RunPointBinding (goldilocksRunMap S rho hn hv).trace (goldilocksRunMap S rho hn hv).honest
      (goldilocksPoint rho) := by
  simpa only [goldilocksRunMap_validator, goldilocksPoint] using
    (goldilocksRunMap S rho hn hv).point_binding

omit [DecidableEq V] in
/-- Ready validators map to the run's ready validators at bounded times. -/
theorem goldilocksPoint_readyAt (c t d : Time) (htb : t ≤ rho.horizon) :
    (((goldilocksPoint rho).retain d).readyAt c t).map rho.key.toEmbedding =
      (rho.point.retain (min d rho.horizon)).readyAt c t :=
  indexedRunPoint_readyAt rho.key c t d htb

omit [DecidableEq V] in
/-- Validators honest and awake in a bounded window map to the run's. -/
theorem goldilocksPoint_awakeIn (d a b : Time) (ha : 0 ≤ a) (hb : b ≤ rho.horizon) :
    (((goldilocksPoint rho).retain d).awakeIn a b).map rho.key.toEmbedding =
      (rho.point.retain (min d rho.horizon)).awakeIn a b :=
  indexedRunPoint_awakeIn rho.key d a b ha hb

end Point

section MapWindows

variable {P : Params} {A : NodeAC P} {O : OutputSchema} {I : Type} [DecidableEq I] [Countable I]
  {F : ChainShapeFamily O I} {E : Env V} {rho : Model.Run (compiled F) E}
  {payload : A.Blk → Set Nat} (M : RunMap rho payload)

/-- Transport the committee clause of the sleepy regime through the run map's validator equivalence.
Catch-up domination belongs to `ClaimDeadlineFit`, not to this head. -/
theorem _root_.Consensus.Goldilocks.Generic.RunMap.sleepy_window_supply
    (K : Contract ProgressReq) {fgHold : Time} (C : ACCorrectLocal A M.signer fgHold)
    (hθ : C.θ = K.params.θ) (h0 : 0 ≤ C.θ) (h1 : C.θ ≤ 1)
    (hcommitteeLook : C.committeeLook = (Sys F V).committeeAheadDur K ⟨E, rho⟩) :
    SleepyWindowSupply M K C := by
  classical
  let p := indexedRunPoint rho M.validator
  refine ⟨p, M.point_binding, rfl, h0, h1, hcommitteeLook, ?_⟩
  intro _ hs t ht htb hne
  have hne' := hne.map (f := M.validator.toEmbedding)
  rw [M.committee_map ht] at hne'
  have h := hs.2.2 t ht htb hne'
  change K.params.θ * (((rho.point.retain (rho.point.lookAhead _ t)).readyAt _ t ∩
    (Model.sysExternal _ (compiled F) V).selected E (rho.key, rho.sel) t).card +
    ((rho.point.retain (rho.point.lookAhead _ t)).faultyAt t ∩
    (Model.sysExternal _ (compiled F) V).selected
      E (rho.key, rho.sel) t).card : Nat) <
    (((rho.point.retain (rho.point.lookAhead _ t)).readyAt _ t ∩
    (Model.sysExternal _ (compiled F) V).selected
      E (rho.key, rho.sel) t).card : ℚ) at h
  simp only [show (0 : Time) ≤ 0 from le_refl _, ite_true]
  rw [← Finset.card_map M.validator.toEmbedding, Finset.map_inter,
    indexedRunPoint_readyAt _ _ _ _ htb, M.committee_map ht,
    ← Finset.card_map (s := (p.retain _).faultyAt t ∩ _) M.validator.toEmbedding,
    Finset.map_inter, indexedRunPoint_faultyAt, M.committee_map ht]
  simpa only [p, indexedRunPoint, EnvPoint.lookAhead, min_assoc, min_self, hθ,
    hcommitteeLook, EnvPoint.retain, Model.Run.point] using h

end MapWindows

/-- Transport the sleepy windows through the Goldilocks run map. -/
theorem goldilocks_sleepy_window_supply :
    ∀ (S : Setup) (E : Env V) (rho : Model.Run (compiled (goldilocks S)) E)
      (hn : 1 ≤ Fintype.card V) (hv : rho.ExecutionValid) (K : Contract ProgressReq)
      {fgHold : Time} (C : ACCorrectLocal (goldilocksNode (S.params (pubOf E) hn))
        (goldilocksRunMap S rho hn hv).signer fgHold),
      C.θ = K.params.θ → 0 ≤ C.θ → C.θ ≤ 1 →
      C.committeeLook = (Sys (goldilocks S) V).committeeAheadDur K ⟨E, rho⟩ →
      SleepyWindowSupply (goldilocksRunMap S rho hn hv) K C :=
  fun S _ rho hn hv => (goldilocksRunMap S rho hn hv).sleepy_window_supply

section MapOutage

variable {P : Params} {A : NodeAC P} {O : OutputSchema} {I : Type} [DecidableEq I] [Countable I]
  {F : ChainShapeFamily O I} {E : Env V} {rho : Model.Run (compiled F) E}
  {payload : A.Blk → Set Nat} (M : RunMap rho payload)

/-- The run's indexed point is its outage policy. -/
noncomputable def _root_.Consensus.Goldilocks.Generic.RunMap.outagePolicy : OutagePolicy M :=
  ⟨indexedRunPoint rho M.validator, M.point_binding, rfl⟩

/-- The map's outage policy retains its indexed point. -/
theorem _root_.Consensus.Goldilocks.Generic.RunMap.outagePolicy_point :
    M.outagePolicy.point = indexedRunPoint rho M.validator := by rfl

/-- Outage participation transports to the run map's point and committee. -/
private theorem _root_.Consensus.Goldilocks.Generic.RunMap.outageTransport
    (K : Contract ProgressReq) :
    OutageTransport M M.outagePolicy K where
  participation _ T b₀ b₁ h := by
    classical
    obtain ⟨-, -, hp, hc⟩ := h
    change rho.point.EtaSleepyOn K.params.θ ((K.params.η : Time) * E.ΔAC)
      (max ((Sys F V).cDur K ⟨E, rho⟩) ((K.params.η : Time) * E.ΔAC - 1))
      ((Sys F V).aheadDur K ⟨E, rho⟩) 0 rho.horizon at hp
    change ∀ δ : Time, 0 ≤ δ → δ ≤ (K.params.η : Time) * E.ΔAC →
      rho.point.CommitteeSleepyOn
        (fun t => (Model.sysExternal _ (compiled F) V).selected E
          (rho.key, rho.sel) (max 0 (t - δ)))
        K.params.θ ((K.params.η : Time) * E.ΔAC)
        (max ((Sys F V).cDur K ⟨E, rho⟩) ((K.params.η : Time) * E.ΔAC - 1))
        ((Sys F V).committeeAheadDur K ⟨E, rho⟩) 0 rho.horizon at hc
    let p := indexedRunPoint rho M.validator
    change p.EtaSleepyOn _ _ _ _ 0 rho.horizon ∧ ∀ δ, 0 ≤ δ → δ ≤ _ →
      p.CommitteeSleepyOn _ _ _ _ _ 0 rho.horizon
    constructor
    · intro t ht htb
      have h := hp t ht htb
      change (rho.point.retain (rho.point.lookAhead _ t)).EtaReadyAbove _ _ _ t at h
      unfold EnvPoint.EtaReadyAbove at h ⊢
      split_ifs at h ⊢
      · simp only [EnvPoint.ReadyAbove, EnvPoint.faultCount]
        rw [← Finset.card_map M.validator.toEmbedding, indexedRunPoint_readyAt _ _ _ _ htb,
          ← Finset.card_map (s := (p.retain _).faultyAt t) M.validator.toEmbedding,
          indexedRunPoint_faultyAt]
        simpa only [p, indexedRunPoint, EnvPoint.lookAhead, min_assoc, min_self,
          EnvPoint.ReadyAbove, EnvPoint.faultCount, EnvPoint.retain, Model.Run.point] using h
      · rw [← Finset.card_map M.validator.toEmbedding, Finset.map_union, Finset.map_union,
          indexedRunPoint_readyAt _ _ _ _ htb,
          indexedRunPoint_awakeIn _ _ _ _ (le_max_left _ _) htb, indexedRunPoint_faultyAt,
          ← Finset.card_map (s := (p.retain _).readyAt _ t) M.validator.toEmbedding,
          indexedRunPoint_readyAt _ _ _ _ htb]
        simpa only [p, indexedRunPoint, EnvPoint.lookAhead, min_assoc, min_self,
          EnvPoint.retain, Model.Run.point] using h
    · intro δ hδ hδη t ht htb hne
      have hm : 0 ≤ max 0 (t - δ) := le_max_left _ _
      have hne' := hne.map (f := M.validator.toEmbedding)
      rw [M.committee_map hm] at hne'
      have h := hc δ hδ hδη t ht htb hne'
      dsimp only at h ⊢
      split_ifs at h ⊢
      · rw [← Finset.card_map M.validator.toEmbedding, Finset.map_inter,
          indexedRunPoint_readyAt _ _ _ _ htb, M.committee_map hm,
          ← Finset.card_map (s := (p.retain _).faultyAt t ∩ _) M.validator.toEmbedding,
          Finset.map_inter, indexedRunPoint_faultyAt, M.committee_map hm]
        simpa only [p, indexedRunPoint, EnvPoint.lookAhead, min_assoc, min_self,
          EnvPoint.retain, Model.Run.point] using h
      · rw [← Finset.card_map M.validator.toEmbedding, Finset.map_inter, Finset.map_union,
          Finset.map_union, indexedRunPoint_readyAt _ _ _ _ htb,
          indexedRunPoint_awakeIn _ _ _ _ (le_max_left _ _) htb, indexedRunPoint_faultyAt,
          M.committee_map hm,
          ← Finset.card_map (s := (p.retain _).readyAt _ t ∩ _) M.validator.toEmbedding,
          Finset.map_inter, indexedRunPoint_readyAt _ _ _ _ htb, M.committee_map hm]
        simpa only [p, indexedRunPoint, EnvPoint.lookAhead, min_assoc, min_self,
          EnvPoint.retain, Model.Run.point] using h

end MapOutage

/-- The outage policy of the canonical run map: the run's own indexed point. -/
noncomputable def goldilocksOutagePolicy (S : Setup) {E : Env V}
    (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (hv : rho.ExecutionValid) : OutagePolicy (goldilocksRunMap S rho hn hv) :=
  (goldilocksRunMap S rho hn hv).outagePolicy

/-- The canonical outage policy retains the run's own indexed point. -/
theorem goldilocksOutagePolicy_point (S : Setup) {E : Env V}
    (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (hv : rho.ExecutionValid) :
    (goldilocksOutagePolicy S rho hn hv).point = goldilocksPoint rho := by
  simp only [goldilocksOutagePolicy, Generic.RunMap.outagePolicy_point, goldilocksRunMap_validator,
    goldilocksPoint]

/-- Outage participation transports to the canonical run map's own point and committee. -/
theorem goldilocks_outageTransport (S : Setup) {E : Env V}
    (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (hv : rho.ExecutionValid) (K : Contract ProgressReq) :
    OutageTransport (goldilocksRunMap S rho hn hv) (goldilocksOutagePolicy S rho hn hv) K :=
  (goldilocksRunMap S rho hn hv).outageTransport K

/-- At the local data equations, the fixed local outage policy matches the endpoint contract:
catch-up `18Δ + 1 ≤ 19Δ`, and equal recovery, threshold, look-aheads, look-back, arming lag and
budget, for every run map of the binding's parameters. -/
theorem goldilocks_outageRecoveryBinding (S : Setup) (A : ContractAssumptions S) {E : Env V}
    {rho : Model.Run (compiled (goldilocks S)) E} (hn : 1 ≤ Fintype.card V)
    {payload : Blk (S.params (pubOf E) hn) → Set Nat}
    (M : RunMap (A := goldilocksNode (S.params (pubOf E) hn)) rho payload)
    {fgHold : Time} (C : ACCorrectLocal (goldilocksNode (S.params (pubOf E) hn))
      (fun v => v.val) fgHold)
    {sign : Fin (S.params (pubOf E) hn).n → Time → Bool} {G : Nat}
    {Rg : Nat} (hC : GoldilocksLocalData (S.params (pubOf E) hn) C sign G Rg)
    (hsg : (fun v => v.val) = M.signer) :
    OutageRecoveryBinding M (goldilocksContract A (contract_coefficients S A)) (hsg ▸ C) := by
  obtain ⟨-, hθ, hc, hl, hcl, -, -, -, hr, hη, hlag, hb, -, -⟩ := hC
  obtain ⟨el, ec, ecl, eθ, er, eη, elag, eb⟩ := Generic.ACCorrectLocal.cast_signer hsg C
    (fun _ C' => C'.look = C.look ∧ C'.catchUp = C.catchUp ∧
      C'.committeeLook = C.committeeLook ∧ C'.θ = C.θ ∧ C'.recovery = C.recovery ∧
      C'.outageEta = C.outageEta ∧ C'.outageLag = C.outageLag ∧
      C'.outageBudget = C.outageBudget) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hΔ : (S.params (pubOf E) hn).Δ = E.ΔAC := rfl
  have h1 : (1 : Time) ≤ E.ΔAC := E.ΔAC_pos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change _ = (9 : Time) * E.ΔAC
    rw [er, hr, hΔ]
  · rw [eθ, hθ]
    rfl
  · change _ + 1 ≤ ((19 : Nat) : Time) * E.ΔAC
    rw [ec, hc, hΔ]
    push_cast
    linarith
  · change _ = ((5 : Nat) : Time) * E.ΔAC
    rw [el, hl, hΔ]
    norm_num
  · change _ = ((5 : Nat) : Time) * E.ΔAC
    rw [ecl, hcl, hΔ]
    norm_num
  · rw [eη, hη]
  · rw [elag, hlag]
    rfl
  · rw [eb, hb]
    rfl

end Consensus.Goldilocks.Simulation

namespace Consensus.Goldilocks.Generic.SleepyLayer1

open AsChainShape Simulation Shape
open Consensus.Model (pubOf)

variable {V : Type} [Fintype V] [DecidableEq V] (S : Setup) {E : Env V}
  (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
  (hv : rho.ExecutionValid)

/-- The canonical map supplies the slot-constant committee and the horizon binding;
the local data equations supply the numerical fits, not an existential supplier. -/
private theorem canonical_window_premises
    {fgHold : Time} (C : ACCorrectLocal (goldilocksNode (S.params (pubOf E) hn))
      (fun v => v.val) fgHold)
    {sign : Fin (S.params (pubOf E) hn).n → Time → Bool} {G : Nat}
    {Rg : Nat} (hdata : GoldilocksLocalData (S.params (pubOf E) hn) C sign G Rg)
    {p : EnvPoint (Fin (Fintype.card V))} {ΔF b : Time}
    (hb : b ≤ rho.horizon)
    (hbind : RunPointBinding (goldilocksRunMap S rho hn hv).trace
      (goldilocksRunMap S rho hn hv).honest p)
    {C' : ACCorrectLocal (goldilocksNode (S.params (pubOf E) hn))
      (goldilocksRunMap S rho hn hv).signer fgHold}
    (hserved : C'.served = fun tr y j τ m => AC.FamilyFacts.MessageServedBefore tr.projAC y j τ m)
    (hpre : SleepyServicePrefix C' (goldilocksRunMap S rho hn hv).trace
      (goldilocksRunMap S rho hn hv).honest ΔF C.look b)
    (hK : CommitteeWindow C p (goldilocksRunMap S rho hn hv).committee b)
    (hF : FaultyFail (goldilocksRunMap S rho hn hv).trace (goldilocksRunMap S rho hn hv).honest b) :
    GoldilocksWindowPremises (goldilocksRunMap S rho hn hv).trace
      (goldilocksRunMap S rho hn hv).honest p
      (goldilocksRunMap S rho hn hv).committee
      C.catchUp C.committeeLook ΔF b := by
  obtain ⟨_, hθ, hc, hl, hcl, _⟩ := hdata
  rw [goldilocksWindowPremises_iff]
  rw [goldilocksRunMap_trace, goldilocksRunMap_honest] at hpre
  obtain ⟨hb0, hsvc⟩ := sleepyServiceBefore_of_prefix
    (Simulation.simTraceAt_goldilocksRun S rho hn hv) hserved hpre
  have hrun := Simulation.simTraceAt_goldilocksRun S rho hn hv
  have hcu : Regimes.catchUp (S.params (pubOf E) hn) ≤ C.catchUp := by rw [hc]; rfl
  have hbp : b ≤ p.horizon :=
    (hbind.2.2.2 b).mp ((goldilocksRunMap S rho hn hv).horizon_eq b |>.mpr hb)
  refine ⟨hbind, hbp, hcu, hcl.ge, ?_, hb0, ?_, ?_, hF⟩
  · intro s
    rw [goldilocksRunMap_committee]
    exact goldilocks_slot_constancy S E rho hn s
  · rw [goldilocksRunMap_trace, goldilocksRunMap_honest]
    exact hsvc
  · simpa only [CommitteeWindow, hθ] using hK

/-- The concrete safety proof supplies the generic row on the canonical map. -/
theorem goldilocksRunMap_readSafety
    {fgHold : Time} (C : ACCorrectLocal (goldilocksNode (S.params (pubOf E) hn))
      (fun v => v.val) fgHold)
    {sign : Fin (S.params (pubOf E) hn).n → Time → Bool} {G : Nat}
    {Rg : Nat} (hdata : GoldilocksLocalData (S.params (pubOf E) hn) C sign G Rg) :
    ReadSafety (goldilocksRunMap S rho hn hv)
      ((goldilocksRunMap_signer S rho hn hv).symm ▸ C) := by
  intro ΔF b p hb hrun hnc hbind hpre hK hF
  obtain ⟨hsv, hl, hc, hr, hcl, hθ⟩ :=
    Generic.ACCorrectLocal.cast_signer (goldilocksRunMap_signer S rho hn hv).symm C
      (fun _ C' => C'.served = C.served ∧ C'.look = C.look ∧ C'.catchUp = C.catchUp ∧
        C'.run.Run = C.run.Run ∧ C'.committeeLook = C.committeeLook ∧ C'.θ = C.θ)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [hr, hdata.healing.1.1] at hrun
  rw [hl] at hpre
  rw [hc]
  simp only [CommitteeWindow, hc, hcl, hθ] at hK
  exact sleepy_read_safety_of_windows hrun.1 hnc hrun.2.1 (hrun.2.2.2.1 hnc)
    (canonical_window_premises S rho hn hv C hdata hb hbind
      (hsv.trans hdata.served) hpre hK hF)

/-- The proposal adapter retains the local hold and margin equations. -/
theorem goldilocksRunMap_proposal_coverage
    {fgHold : Time} (C : ACCorrectLocal (goldilocksNode (S.params (pubOf E) hn))
      (fun v => v.val) fgHold)
    {sign : Fin (S.params (pubOf E) hn).n → Time → Bool} {G : Nat}
    {Rg : Nat} (hdata : GoldilocksLocalData (S.params (pubOf E) hn) C sign G Rg) :
    ProposalCoverage (goldilocksRunMap S rho hn hv)
      ((goldilocksRunMap_signer S rho hn hv).symm ▸ C) := by
  intro ΔF b p hb hrun hnc hbind hpre hK hF B k y j t hP _ _ _ hkt hy _ hjt
  obtain ⟨hsv, hl, hc, hm, hh, hr, hcl, hθ⟩ :=
    Generic.ACCorrectLocal.cast_signer (goldilocksRunMap_signer S rho hn hv).symm C
      (fun _ C' => C'.served = C.served ∧ C'.look = C.look ∧ C'.catchUp = C.catchUp ∧
        C'.margin = C.margin ∧ C'.hold = C.hold ∧ C'.run.Run = C.run.Run ∧
        C'.committeeLook = C.committeeLook ∧ C'.θ = C.θ)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [hr, hdata.healing.1.1] at hrun
  rw [hl] at hpre
  rw [hc, hh] at hP
  rw [hc] at hy
  rw [hm] at hkt
  simp only [CommitteeWindow, hc, hcl, hθ] at hK
  exact sleepy_proposal_coverage_of_windows hrun.1 hnc hrun.2.1 (hrun.2.2.2.1 hnc)
    (canonical_window_premises S rho hn hv C hdata hb hbind
      (hsv.trans hdata.served) hpre hK hF)
    (by rw [hdata.hold])
    (by rw [hdata.margin])
    hP hkt hy hjt

end Consensus.Goldilocks.Generic.SleepyLayer1

end

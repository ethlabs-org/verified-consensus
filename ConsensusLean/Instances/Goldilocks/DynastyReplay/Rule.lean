module
public import ConsensusLean.Instances.Goldilocks.DynastyReplay.Accountability
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.State
public import ConsensusLean.ProtocolBlocks.Lemmas.Quorum.Interface
public import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Transition
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The transition with the rule `dynastyQuorum` is the replay -/

namespace Consensus.Goldilocks

private theorem mass_mono {n : Nat} (w : Weight (Fin n)) {S T : Finset (Fin n)}
    (h : S ⊆ T) : mass w S ≤ mass w T := by
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)

private theorem below_mono {n : Nat} {w : Weight (Fin n)} {F' F : Finset (Fin n)}
    (h : F' ⊆ F) (hf : Valset.Below w F (1 / 3)) : Valset.Below w F' (1 / 3) := by
  refine ⟨hf.1, lt_of_le_of_lt ?_ hf.2⟩
  exact_mod_cast mass_mono w h

private theorem weighted_honest {n : Nat} (p : Snapshot (Fin n)) (F : Finset (Fin n))
    (hf : Valset.Below p.weights F (1 / 3)) : Dynasty.quorum p (Finset.univ \ F) := by
  have he : mass p.weights (Finset.univ \ F) + mass p.weights F = total p.weights := by
    exact Finset.sum_sdiff (Finset.subset_univ F)
  refine ⟨hf.1, ?_⟩
  have hb : 3 * mass p.weights F < total p.weights := by
    have hq : (3 : ℚ) * mass p.weights F < total p.weights := by linarith [hf.2]
    exact_mod_cast hq
  omega

private theorem weighted_share {n : Nat} (p : Snapshot (Fin n)) (F S T : Finset (Fin n))
    (hf : Valset.Below p.weights F (1 / 3)) (hs : Dynasty.quorum p S)
    (ht : Dynasty.quorum p T) : ∃ v ∈ S ∩ T, v ∉ F := by
  by_contra h
  have hsub : S ∩ T ⊆ F := by
    intro v hv
    by_contra hvf
    exact h ⟨v, hv, hvf⟩
  have hi := mass_mono p.weights hsub
  have hu : mass p.weights (S ∪ T) ≤ total p.weights :=
    mass_mono p.weights (Finset.subset_univ _)
  have he : mass p.weights (S ∪ T) + mass p.weights (S ∩ T) =
      mass p.weights S + mass p.weights T := Finset.sum_union_inter
  have hb : 3 * mass p.weights F < total p.weights := by
    have hq : (3 : ℚ) * mass p.weights F < total p.weights := by linarith [hf.2]
    exact_mod_cast hq
  have := hs.2
  have := ht.2
  omega

/-- Dual-quorum configurations are compatible exactly when they share one frozen
snapshot. -/
noncomputable def QuorumFamily.dynasty (n : Nat) (App : Type) :
    QuorumFamily (Dynasty.Cfg n App) n where
  model c := {
    Q := Dynasty.dualQuorum c
    mono := by
      intro S T h hs
      exact ⟨⟨hs.1.1, le_trans hs.1.2 (Nat.mul_le_mul_left 3 (mass_mono _ h))⟩,
        ⟨hs.2.1, le_trans hs.2.2 (Nat.mul_le_mul_left 3 (mass_mono _ h))⟩⟩
    Ok := fun F => Valset.Below c.previous.weights F (1 / 3) ∧
      Valset.Below c.current.weights F (1 / 3)
    Ok_mono := fun h hf => ⟨below_mono h hf.1, below_mono h hf.2⟩
    honest := fun F hf => ⟨weighted_honest _ F hf.1, weighted_honest _ F hf.2⟩
    share := fun F S T hf hs ht => weighted_share _ F S T hf.1 hs.1 ht.1 }
  Compat c d := ∃ p, Dynasty.Uses c p ∧ Dynasty.Uses d p
  shareAcross := by
    rintro c d F S T ⟨p, hc, hd⟩ hf hg hs ht
    have budget : Valset.Below p.weights F (1 / 3) := by
      rcases hc with rfl | rfl
      exacts [hf.1, hf.2]
    have left : Dynasty.quorum p S := by
      rcases hc with rfl | rfl
      exacts [hs.1, hs.2]
    have right : Dynasty.quorum p T := by
      rcases hd with rfl | rfl
      exacts [ht.1, ht.2]
    exact weighted_share p F S T budget left right

theorem QuorumFamily.dynasty_quorum (n : Nat) (App : Type) (c : Dynasty.Cfg n App)
    (S : Finset (Fin n)) :
    ((dynasty n App).model c).Q S ↔ Dynasty.dualQuorum c S := by rfl

theorem QuorumFamily.dynasty_budget (n : Nat) (App : Type) (c : Dynasty.Cfg n App)
    (F : Finset (Fin n)) :
    ((dynasty n App).model c).Ok F ↔
      Valset.Below c.previous.weights F (1 / 3) ∧
      Valset.Below c.current.weights F (1 / 3) := by rfl

theorem QuorumFamily.dynasty_compatible (n : Nat) (App : Type) (c d : Dynasty.Cfg n App) :
    (dynasty n App).Compat c d ↔ ∃ p, Dynasty.Uses c p ∧ Dynasty.Uses d p := by rfl

end Consensus.Goldilocks

namespace Consensus.Goldilocks.FG

/-- Native dynasty receipts use exactly the generic finalization/pruning phase,
regardless of the quorum decision procedure carried by the execution certificate. -/
theorem Dynasty_finalizedCountingState_quorumStep {n : Nat} {App : Type}
    (c : Dynasty.Cfg n App) (σ : ChainState n)
    (D : DecidablePred (Dynasty.dualQuorum c)) :
    @QuorumStep.finalizePrune n (Dynasty.dualQuorum c) D σ =
      Dynasty.finalizedCountingState c σ := by
  have hb : @QuorumStep.bestFinal n (Dynasty.dualQuorum c) D σ =
      Dynasty.bestFinal c σ := by
    rw [QuorumStep.bestFinal_eq_fold]
    unfold Dynasty.bestFinal
    congr 1
    funext acc p
    by_cases h : Dynasty.dualQuorum c (σ.fin p.1)
    · simp only [h, ite_eq_left]
      cases acc with
      | none => rfl
      | some r => by_cases hr : r.1 < p.1 <;> simp [hr]
    · simp [h]
  rw [QuorumStep.finalizePrune_eq_select]
  unfold Dynasty.finalizedCountingState
  rw [hb]
  cases Dynasty.bestFinal c σ <;> rfl

theorem Dynasty_heightEvents_quorumStep {n : Nat} {App : Type} (gp : FGParams)
    (c : Dynasty.Cfg n App) (σ : ChainState n) :
    Dynasty.heightEvents gp c σ = QuorumStep.heightEvents (Dynasty.dualQuorum c) gp.δt σ := by
  rw [QuorumStep.heightEvents_eq, Dynasty_finalizedCountingState_quorumStep]
  unfold Dynasty.heightEvents
  simp only [QuorumStep.justifies_iff, QuorumStep.timesOut_iff, Dynasty.JustificationGuard,
    FGParams.KW]
  congr 1

end Consensus.Goldilocks.FG

namespace Consensus.Goldilocks
namespace FG.QuorumStep
variable {n : Nat} (Q : Finset (Fin n) → Prop) [DecidablePred Q]

/-- No height event reads or writes the recorded chain. -/
theorem heightEvents_chain (δt : Nat) (σ : ChainState n) (c : List (FGBlock n)) :
    heightEvents Q δt { σ with chain := c } = { heightEvents Q δt σ with chain := c } := by
  have hf : finalizePrune Q { σ with chain := c } = { finalizePrune Q σ with chain := c } := by
    unfold finalizePrune
    have hb : bestFinal Q { σ with chain := c } = bestFinal Q σ := rfl
    rw [hb]
    cases bestFinal Q σ <;> rfl
  unfold heightEvents
  simp only [hf]
  have hj : justifies Q { finalizePrune Q σ with chain := c } ↔ justifies Q (finalizePrune Q σ) :=
    Iff.rfl
  have ht : timesOut Q δt { finalizePrune Q σ with chain := c } ↔
      timesOut Q δt (finalizePrune Q σ) := Iff.rfl
  by_cases h1 : justifies Q (finalizePrune Q σ)
  · rw [ite_eq_left (hj.mpr h1), ite_eq_left h1]; rfl
  · rw [ite_eq_right (mt hj.mp h1), ite_eq_right h1]
    by_cases h2 : timesOut Q δt (finalizePrune Q σ)
    · rw [ite_eq_left (ht.mpr h2), ite_eq_left h2]; rfl
    · rw [ite_eq_right (mt ht.mp h2), ite_eq_right h2]

/-- Equal tests give equal height events, whatever their decision procedures. -/
theorem heightEvents_test_congr {Q Q' : Finset (Fin n) → Prop} [i : DecidablePred Q]
    [i' : DecidablePred Q'] (h : Q = Q') (δt : Nat) (σ : ChainState n) :
    heightEvents Q δt σ = heightEvents Q' δt σ := by
  subst h
  rw [Subsingleton.elim i i']

end FG.QuorumStep

namespace Dynasty
variable (gp : FG.FGParams) (epochOf : Nat → Nat)

/-- Today's dynasty parameters with the canonical registry. -/
noncomputable abbrev canon : FGParams := { gp with registry := canonicalRegistry gp.n epochOf }

/-- The registry reads neither the parent link nor the AC payload. -/
theorem replay_lift (c : List (FGBlock gp.n)) :
    replay (canon gp epochOf) (c.map fun B => liftBlock B.toFGBlock) =
      replay (canon gp epochOf) c := by
  unfold replay
  rw [List.foldl_map]
  rfl

theorem installedCfg_eq (c : List (FGBlock gp.n)) :
    installedCfg gp epochOf (c.map (·.toFGBlock)) =
      (replay (canon gp epochOf) c).map (·.cfg) := by
  unfold installedCfg
  rw [List.map_map]
  exact congrArg (Option.map (·.cfg)) (replay_lift gp epochOf c)

theorem dynastyQuorum_on {c : List (FGBlock gp.n)} {s : ChainState gp.n CanonApp}
    (hs : replay (canon gp epochOf) c = some s) (A : Finset (Fin gp.n)) :
    (dynastyQuorum gp epochOf).On (c.map (·.toFGBlock)) A ↔ dualQuorum s.cfg A := by
  have h := installedCfg_eq gp epochOf c
  rw [hs] at h
  change installedCfg gp epochOf _ = some s.cfg at h
  unfold FG.QuorumRule.On dynastyQuorum
  dsimp only
  rw [h]
  exact decide_eq_true_iff

theorem foldl_chain {n : Nat} (as : List (FG.Att n)) (σ : FG.ChainState n)
    (c : List (FG.FGBlock n)) :
    as.foldl FG.ChainState.processAtt { σ with chain := c } =
      { as.foldl FG.ChainState.processAtt σ with chain := c } := by
  induction as generalizing σ with
  | nil => rfl
  | cons a as ih =>
    have h : FG.ChainState.processAtt { σ with chain := c } a =
        { FG.ChainState.processAtt σ a with chain := c } := by
      unfold FG.ChainState.processAtt
      cases a.fin with
      | none => dsimp only; split_ifs <;> rfl
      | some p => dsimp only; split_ifs <;> rfl
    rw [List.foldl_cons, List.foldl_cons, h, ih]

/-- One step: the stock transition at any rule that agrees with the dual quorum of the parent's
configuration is the dynasty transition. -/
theorem transition_eq (s : ChainState gp.n CanonApp) (B : FGBlock gp.n)
    (c : List (FG.FGBlock gp.n)) (Q : FG.QuorumRule gp.n) (hQ : Q.On c = dualQuorum s.cfg) :
    ({ gp with quorum := Q } : FG.FGParams).stateTransition { s.toChainState with chain := c }
        B.toFGBlock =
      (stateTransition (canon gp epochOf) s B).map
        fun t => { t.toChainState with chain := c ++ [B.toFGBlock] } := by
  set st : FG.ChainState gp.n := { s.toChainState with chain := c } with hst
  have key : FG.QuorumStep.heightEvents (Q.On st.chain) gp.δt
      { B.atts.foldl FG.ChainState.processAtt { st with s := B.slot } with
        L := B.root, chain := st.chain ++ [B.toFGBlock] } =
      { heightEvents gp s.cfg (countingState s B) with chain := c ++ [B.toFGBlock] } := by
    have hcount := foldl_chain B.atts { s.toChainState with s := B.slot } st.chain
    have hc : ({ B.atts.foldl FG.ChainState.processAtt { st with s := B.slot } with
        L := B.root, chain := st.chain ++ [B.toFGBlock] } : FG.ChainState gp.n) =
        { countingState s B with chain := st.chain ++ [B.toFGBlock] } :=
      congrArg (fun u : FG.ChainState gp.n =>
        { u with L := B.root, chain := st.chain ++ [B.toFGBlock] }) hcount
    rw [hc, FG.QuorumStep.heightEvents_chain, FG.Dynasty_heightEvents_quorumStep,
      FG.QuorumStep.heightEvents_test_congr hQ]
  by_cases ha : s.s < B.slot ∧ ∀ a ∈ B.atts, a.WellFormed ∧ s.toChainState.validAtt a
  · have hl : ({ gp with quorum := Q } : FG.FGParams).stateTransition st B.toFGBlock = some _ :=
      ite_eq_left ha
    have hr : stateTransition (canon gp epochOf) s B = some _ := ite_eq_left ha
    rw [hl, hr]
    exact congrArg some key
  · have hl : ({ gp with quorum := Q } : FG.FGParams).stateTransition st B.toFGBlock = none :=
      ite_eq_right ha
    have hr : stateTransition (canon gp epochOf) s B = none := ite_eq_right ha
    rw [hl, hr]
    rfl

/-- Dual quorums of two configurations with a common table share a signer outside `F`. -/
theorem dualQuorum_share {n : Nat} {App : Type} {a b : Cfg n App} {p : Snapshot (Fin n)}
    {F S T : Finset (Fin n)} (ua : Uses a p) (ub : Uses b p)
    (fa : Valset.Below a.previous.weights F (1 / 3) ∧ Valset.Below a.current.weights F (1 / 3))
    (fb : Valset.Below b.previous.weights F (1 / 3) ∧ Valset.Below b.current.weights F (1 / 3))
    (hS : dualQuorum a S) (hT : dualQuorum b T) : ∃ v ∈ S ∩ T, v ∉ F :=
  (QuorumFamily.dynasty n App).shareAcross a b F S T
    ((QuorumFamily.dynasty_compatible n App a b).mpr ⟨p, ua, ub⟩)
    ((QuorumFamily.dynasty_budget n App a F).mpr fa)
    ((QuorumFamily.dynasty_budget n App b F).mpr fb)
    ((QuorumFamily.dynasty_quorum n App a S).mpr hS)
    ((QuorumFamily.dynasty_quorum n App b T).mpr hT)

/-- Chains whose tips are at one height and one entry block install the same two tables. -/
theorem installed_of_same_entry {c d : List (FGBlock gp.n)} {s t : ChainState gp.n CanonApp}
    (hc : replay (canon gp epochOf) c = some s) (hd : replay (canon gp epochOf) d = some t)
    (ha : OuterAuthenticated (canon gp epochOf) c d) (hh : s.h = t.h) (hT : s.Th = t.Th) :
    s.cfg.previous = t.cfg.previous ∧ s.cfg.current = t.cfg.current := by
  obtain ⟨u, hu, uT, -, up, uc⟩ := (replay_origins _ hc).1
  obtain ⟨v, hv, vT, -, vp, vc⟩ := (replay_origins _ hd).1
  have huv : u = v := by
    by_cases h1 : s.h = 1
    · rw [h1, entryState_one] at hu
      rw [← hh, h1, entryState_one] at hv
      exact Option.some.inj (hu.symm.trans hv)
    · have h2 : 2 ≤ t.h := by have := (replay_ordered _ hd).hj_lt_h; omega
      have hm := origin_mem _ ((origin_iff _ d t.h t.Th).mpr ⟨v, hv, vT⟩) h2
      have := shared_entryState _ hc hd ha hu (by simpa only [uT, hT] using hm)
      rw [hh, hv] at this
      exact (Option.some.inj this).symm
  subst huv
  exact ⟨up.symm.trans vp, uc.symm.trans vc⟩

end Dynasty

end Consensus.Goldilocks

end

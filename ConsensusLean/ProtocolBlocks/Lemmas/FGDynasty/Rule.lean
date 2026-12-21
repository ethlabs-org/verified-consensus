module
public import ConsensusLean.Instances.Goldilocks.Dynasty.Spec.FG.Rule
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.State
public import ConsensusLean.Dynamic.Spec.Binding
public import ConsensusLean.Instances.Goldilocks.Dynasty.Spec.FG.Store.Handlers
public import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.Accountability
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.FG.QuorumStep
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.FG.QuorumFamily

public section

/-! # The parametric transition at the dynasty rule is the dynasty replay -/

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

/-- The stock parameters with the dynasty rule. -/
noncomputable abbrev ruled : FG.FGParams := { gp with quorum := dynastyQuorum gp epochOf }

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

private theorem foldl_chain {n : Nat} (as : List (FG.Att n)) (σ : FG.ChainState n)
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

/-- **The parametric instance is today's dynasty.** On every chain, accepted or refused, the
stock transition at the dynasty rule computes the FG state of the dynasty replay, plus the
recorded chain. -/
theorem chainState_dynastyQuorum (c : List (FGBlock gp.n)) :
    (ruled gp epochOf).chainState (c.map (·.toFGBlock)) =
      (replay (canon gp epochOf) c).map
        fun s => { s.toChainState with chain := c.map (·.toFGBlock) } := by
  induction c using List.reverseRecOn with
  | nil => rfl
  | append_singleton c B ih =>
    rw [replay_append, List.map_append]
    unfold FG.FGParams.chainState at ih ⊢
    rw [List.foldl_append, ih]
    cases hs : replay (canon gp epochOf) c with
    | none => rfl
    | some s =>
      simp only [Option.map_some, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
        Option.bind_some]
      exact transition_eq gp epochOf s B _ _
        (funext fun A => propext (dynastyQuorum_on gp epochOf hs A))

/-! ### What shared proofs may use about the rule -/

/-- Both installed tables charge the faults less than a third: the rule's budget on a chain. -/
def TableBudget (c : List (FG.FGBlock gp.n)) (F : Finset (Fin gp.n)) : Prop :=
  ∃ T, installedCfg gp epochOf c = some T ∧ Valset.Below T.previous.weights F (1 / 3) ∧
    Valset.Below T.current.weights F (1 / 3)

/-- Two chains install a common table, by identity (index, capture root and weights). -/
def ShareTable (c d : List (FG.FGBlock gp.n)) : Prop :=
  ∃ T U p, installedCfg gp epochOf c = some T ∧ installedCfg gp epochOf d = some U ∧
    Uses T p ∧ Uses U p

theorem on_iff_of_cfg {c : List (FG.FGBlock gp.n)} {T : Cfg gp.n CanonApp}
    (hT : installedCfg gp epochOf c = some T) (A : Finset (Fin gp.n)) :
    (dynastyQuorum gp epochOf).On c A ↔ dualQuorum T A := by
  unfold FG.QuorumRule.On dynastyQuorum
  dsimp only
  rw [hT]
  exact decide_eq_true_iff

/-- **Honest signers are a quorum** under the budget of the parent chain. -/
theorem dynastyQuorum_honest {c : List (FG.FGBlock gp.n)} {F : Finset (Fin gp.n)}
    (h : TableBudget gp epochOf c F) :
    (dynastyQuorum gp epochOf).On c (Finset.univ \ F) := by
  obtain ⟨T, hT, hp, hc⟩ := h
  exact (on_iff_of_cfg gp epochOf hT _).mpr
    ((QuorumFamily.dynasty_quorum gp.n CanonApp T _).mp
      (((QuorumFamily.dynasty gp.n CanonApp).model T).honest F
        ((QuorumFamily.dynasty_budget gp.n CanonApp T F).mpr ⟨hp, hc⟩)))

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

/-- **Quorums share an honest signer** when the two parent chains install a common table. -/
theorem dynastyQuorum_share {c d : List (FG.FGBlock gp.n)} {F S T : Finset (Fin gp.n)}
    (hs : ShareTable gp epochOf c d) (hc : TableBudget gp epochOf c F)
    (hd : TableBudget gp epochOf d F)
    (hS : (dynastyQuorum gp epochOf).On c S)
    (hT : (dynastyQuorum gp epochOf).On d T) : ∃ v ∈ S ∩ T, v ∉ F := by
  obtain ⟨X, Y, p, hX, hY, up, uq⟩ := hs
  obtain ⟨X', hX', bx⟩ := hc
  obtain ⟨Y', hY', by'⟩ := hd
  obtain rfl := Option.some.inj (hX.symm.trans hX')
  obtain rfl := Option.some.inj (hY.symm.trans hY')
  exact dualQuorum_share up uq bx by'
    ((on_iff_of_cfg gp epochOf hX S).mp hS) ((on_iff_of_cfg gp epochOf hY T).mp hT)

/-- **The rule is constant while the height is constant**: a block that leaves the height of
its parent leaves the test that its children use. -/
theorem dynastyQuorum_const {c : List (FGBlock gp.n)} {B : FGBlock gp.n}
    {s t : ChainState gp.n CanonApp} (hs : replay (canon gp epochOf) c = some s)
    (ht : replay (canon gp epochOf) (c ++ [B]) = some t) (hh : t.h = s.h)
    (A : Finset (Fin gp.n)) :
    (dynastyQuorum gp epochOf).On ((c ++ [B]).map (·.toFGBlock)) A ↔
      (dynastyQuorum gp epochOf).On (c.map (·.toFGBlock)) A := by
  rw [dynastyQuorum_on gp epochOf ht, dynastyQuorum_on gp epochOf hs]
  rw [replay_append, hs] at ht
  rcases stateTransition_entry (canon gp epochOf) ht with ⟨-, -, -, hp, hc⟩ | ⟨h1, -⟩
  · unfold dualQuorum; rw [hp, hc]
  · omega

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

/-- **Two counted quorums of one height share an honest signer**, unless the chains already
carry accountability evidence at a lower height. The table order hypothesis is symmetric:
exchange the chains otherwise. -/
theorem counted_share_honest {j : Nat} {c d cc cd : List (FGBlock gp.n)}
    {s t : ChainState gp.n CanonApp} {a b : Cfg gp.n CanonApp} {S T F : Finset (Fin gp.n)}
    (hc : replay (canon gp epochOf) c = some s) (hd : replay (canon gp epochOf) d = some t)
    (ha : OuterAuthenticated (canon gp epochOf) c d)
    (hS : CountedAt (canon gp epochOf) c j a S cc) (hT : CountedAt (canon gp epochOf) d j b T cd)
    (htip : j < t.h) (hno : ¬ ∃ i, 1 ≤ i ∧ i < j ∧ BadAt (canon gp epochOf) c d i)
    (hle : b.dynasty ≤ a.dynasty)
    (fa : Valset.Below a.previous.weights F (1 / 3) ∧ Valset.Below a.current.weights F (1 / 3))
    (fb : Valset.Below b.previous.weights F (1 / 3) ∧ Valset.Below b.current.weights F (1 / 3)) :
    ∃ v ∈ S ∩ T, v ∉ F := by
  obtain ⟨p, ua, ub, -, -⟩ := common_snapshot_of_countedAt _ hc hd ha hS hT htip hno hle
  exact dualQuorum_share ua ub fa fb
    (countedAt_snapshots _ hS).2.2.2.2 (countedAt_snapshots _ hT).2.2.2.2

/-- **An installed table was finalized first.** On any chain, held or adversarial, the current
table after a rotation was captured on a prefix that ends at a block finalized on that same
chain. A fork cannot install the requests of its own blocks before a quorum of its earlier
tables finalizes them there. -/
theorem installed_finalized {c : List (FGBlock gp.n)} {s : ChainState gp.n CanonApp}
    (hc : replay (canon gp epochOf) c = some s) (ha : OuterAuthenticated (canon gp epochOf) c c)
    (hpos : 0 < s.cfg.dynasty) :
    ∃ pre suf u j, c = pre ++ suf ∧ replay (canon gp epochOf) pre = some u ∧ 1 ≤ j ∧ j ≤ s.hF ∧
      Finality (canon gp epochOf) c j u.Th ∧ u.h = j ∧ s.cfg.current = u.cfg.next := by
  obtain ⟨j, root, u, hj, hjf, hf, hu, rfl, hd⟩ := rotation_trigger _ hc ha hpos
  obtain ⟨pre, suf, he, hp, -⟩ := entryState_prefix _ hu
  refine ⟨pre, suf, u, j, he, hp, hj, hjf, hf, (entryState_mem _ hu).2, ?_⟩
  have h1 := captured_append _ (replay_captured _ hp).2.2 suf
  rw [← he] at h1
  exact captured_index_unique _ (replay_captured _ hc).2.1 h1
    ((cfg_indices _ hc).2.1.trans (hd.symm.trans (cfg_indices _ hp).2.2.symm))

private theorem transition_of_test {gp : FGParams} {s : ChainState gp.n gp.registry.App}
    {B : FGBlock gp.n} (h : transitionTests gp s B ≠ []) :
    ∃ t, stateTransition gp s B = some t := by
  by_cases h2 : s.s < B.slot ∧ ∀ a ∈ B.atts, a.WellFormed ∧ s.toChainState.validAtt a
  · exact ⟨_, ite_eq_left h2⟩
  · exact absurd (ite_eq_right h2) h

/-- **Every quorum test, passed or failed, belongs to a block that the store accepts**, so its
tables are those of the parent's held chain. -/
theorem test_accepted {P : Params} {ACP : Type} {R : Registry P.n} (encode : ACP → Nat)
    (st : Store P ACP R) (B : NodeBlock P ACP) (h : st.blockTests encode B ≠ []) :
    (st.onBlock encode B).isSome := by
  unfold Store.blockTests at h
  unfold Store.onBlock
  cases hp : B.parent with
  | none => simp [hp] at h
  | some pr =>
    simp only [hp] at h ⊢
    by_cases h1 : (st.blocks B.root).isSome ∨ (st.blocks pr).isNone ∨
        ¬ Goldilocks.Anc (insert B st.toStore.tree) st.F B
    · exact absurd (ite_eq_left h1) h
    · obtain ⟨t, ht⟩ := transition_of_test (fun e => h ((ite_eq_right h1).trans e))
      refine (congrArg Option.isSome (ite_eq_right h1)).trans ?_
      rw [ht]
      rfl

end Dynasty
end Consensus.Goldilocks
end

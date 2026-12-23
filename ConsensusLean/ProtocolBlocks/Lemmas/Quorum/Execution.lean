module
public import ConsensusLean.ProtocolBlocks.Lemmas.Quorum.Interface
public import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Invariants
public import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Live

public section

namespace Consensus.Goldilocks

/-- The stock transition and canonical quorum transition are the same function. -/
theorem stock_heightEvents (gp : FG.FGParams) [gp.StockRule] (c : List (FG.FGBlock gp.n)) :
    FG.QuorumStep.heightEvents (gp.quorum.On c) gp.δt =
      @FG.QuorumStep.heightEvents gp.n (QuorumModel.stock gp).Q (Classical.decPred _) gp.δt := by
  have hQ : gp.quorum.On c = (QuorumModel.stock gp).Q :=
    funext fun S => propext (gp.on_iff.trans (QuorumModel.stock_quorum gp S).symm)
  funext s
  simp only [← hQ]

/-- A concrete FG execution, retaining its full state and block while exposing the
quorum-parametric counted step. The family index is the pre-step configuration. -/
structure FGExecution {ι : Type} (gp : FG.FGParams) (K : QuorumFamily ι gp.n) where
  State : Type
  Block : Type
  view : State → FG.ChainState gp.n
  block : Block → FG.FGBlock gp.n
  index : State → ι
  initial : State
  step : State → Block → Option State
  initial_view : view initial = FG.ChainState.init gp
  step_sound : ∀ s B t, step s B = some t →
    (view s).s < (block B).slot ∧
    (∀ a ∈ (block B).atts, a.WellFormed ∧ (view s).validAtt a) ∧
    view t = @FG.QuorumStep.heightEvents gp.n (K.model (index s)).Q
      (Classical.decPred _) gp.δt
      { (block B).atts.foldl FG.ChainState.processAtt { view s with s := (block B).slot } with
        L := (block B).root, chain := (view s).chain ++ [block B] }
  step_complete : ∀ s B, (view s).s < (block B).slot →
    (∀ a ∈ (block B).atts, a.WellFormed ∧ (view s).validAtt a) →
    ∃ t, step s B = some t

namespace FGExecution

variable {ι : Type} {gp : FG.FGParams} {K : QuorumFamily ι gp.n} (E : FGExecution gp K)

/-- Replay is the actual concrete step fold, not an independent interface field. -/
def replay (blocks : List E.Block) : Option E.State :=
  blocks.foldl (fun acc B => acc.bind (fun s => E.step s B)) (some E.initial)

theorem replay_append (c : List E.Block) (B : E.Block) :
    E.replay (c ++ [B]) = (E.replay c).bind (fun s => E.step s B) := by
  simp only [replay, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Induction keeps the complete state, including fork-local snapshot identities. -/
theorem replay_induction {P : List E.Block → E.State → Prop}
    (init : P [] E.initial)
    (step : ∀ c s B t, E.replay c = some s → P c s → E.step s B = some t →
      P (c ++ [B]) t)
    {c : List E.Block} {s : E.State} (h : E.replay c = some s) : P c s := by
  induction c using List.reverseRecOn generalizing s with
  | nil => cases h; exact init
  | append_singleton c B ih =>
    rw [E.replay_append, Option.bind_eq_some_iff] at h
    obtain ⟨s₀, hs, ht⟩ := h
    exact step c s₀ B s hs (ih hs) ht

/-- Every successful concrete replay satisfies the quorum-independent FG invariants. -/
theorem invariant {c : List E.Block} {s : E.State} (h : E.replay c = some s) :
    FG.QuorumStep.Invariant gp (E.view s) := by
  classical
  refine E.replay_induction (P := fun _ s => FG.QuorumStep.Invariant gp (E.view s)) ?_ ?_ h
  · rw [E.initial_view]
    exact FG.QuorumStep.invariant_init gp
  · intro c s B t _ ih ht
    exact FG.QuorumStep.invariant_step gp (K.model (E.index s)).Q ih
      (E.step_sound s B t ht).2.2.symm

end FGExecution

/-- Stock execution has one constant configuration. -/
noncomputable abbrev FGExecution.stock (gp : FG.FGParams) [gp.StockRule] :
    FGExecution gp (QuorumFamily.stock Unit gp) where
  State := FG.ChainState gp.n
  Block := FG.FGBlock gp.n
  view := id
  block := id
  index _ := ()
  initial := FG.ChainState.init gp
  step := gp.stateTransition
  initial_view := rfl
  step_sound s B t h := by
    obtain ⟨ha, he⟩ := gp.stateTransition_eq_some.mp h
    refine ⟨ha.1, ha.2, ?_⟩
    rw [QuorumFamily.stock_model]
    exact he.symm.trans (congrFun (stock_heightEvents gp _) _)
  step_complete s B hs ha := by
    exact ⟨_, gp.stateTransition_eq_some.mpr ⟨⟨hs, ha⟩, rfl⟩⟩

theorem FGExecution.stock_replay (gp : FG.FGParams) [gp.StockRule] (c : List (FG.FGBlock gp.n)) :
    (FGExecution.stock gp).replay c = gp.chainState c := by rfl

end Consensus.Goldilocks

end

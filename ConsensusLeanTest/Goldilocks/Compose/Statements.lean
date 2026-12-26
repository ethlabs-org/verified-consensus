module
public import ConsensusLean.ProtocolBlocks.Milestones.Statements.Compose.Node
@[expose] public section

/-! # Witnesses for the Goldilocks Compose/AnyAC statements

On `Spec/Node` with the AC `rootAC` (one validator, `Δ = 1`, slot `s` starts at `s`; the AC
keeps no state, proposes `F` with a unit payload, vouches for nothing and sends nothing),
labelled by kind (CONTRIBUTING "Statements"):

* (a) `rootAC_requirements`: `rootAC` meets requirements 1–3 and 5, so the hypothesis
  `A.Requirements` of `HonestBlockAccepted` and `SourcesHeld`
  is satisfiable by an AC that proposes.
* (a) `init_reachable`, `tick_at_zero`: the initial configuration is reachable and the tick of
  time `0` is a `Node.Step` from it (the hypotheses of `ExecIsCutChain`'s users and of
  `SourcesHeld`).
* (a) `proposer_tick`: the tick of time `1 = t_1` is a step from the initial configuration, the
  validator proposes at `1`, and `ac_proposal` returns a proposal there, with genesis's root its
  digest under `dg₁`: the hypotheses of `HonestBlockAccepted` hold together and its conclusion
  is not vacuous.
* (b) `reachable_after_tick`: the configuration after that tick is reachable (the hypotheses of
  `FinalizedMonotone`, `ACStatesReachable`, `FGStatesReachable`, `RecordIsClientRun`).
* (r) `ownBlock_breaks_callLaw`: what requirement 5 excludes. A node whose AC proposes an invalid
  payload still makes and accepts its own block, and hands it to the AC in a call that breaks the
  call law. This is one step, not a whole run on which `ACProjection` fails. -/

namespace Consensus.Goldilocks.Compose.Test

/-- One validator, `Δ = 1`, slot `s` starts at `s`, genesis root `0`, `δ_t = 2`. -/
def P₁ : Params where
  n := 1
  hn := le_rfl
  Δ := 1
  hΔ := one_pos
  slotTime s := s
  slotTime_zero := rfl
  slotTime_strictMono := fun _ _ h => Nat.cast_lt.mpr h
  slotTime_public := fun _ => one_dvd _
  genesisRoot := 0
  δt := 2

/-- The validator. -/
def v₀ : Fin P₁.n := ⟨0, Nat.one_pos⟩

/-- An AC with no state and no messages: it proposes `Φ.F` with a unit payload, returns
`fg_confirmed = ⊥`, `ac_confirmed = Φ.F`, `ac_head = Φ.F`, and sends nothing. -/
def rootAC : NodeAC P₁ where
  State := Unit
  Msg := Empty
  Payload := Unit
  validPayload _ := True
  validMsg _ := True
  holdsMsg _ _ := False
  genesisPayload := ()
  initial := ()
  onMessage _ s _ _ _ := (s, [])
  onBlock _ s _ _ _ := (s, [])
  onTick _ s _ _ := (s, [])
  proposal s Φ _ := (s, some (⟨Φ.F, Φ.F, ∅⟩, ()))
  toFG s _ _ := (s, none)
  confirmed _ Φ _ := Φ.F
  head _ Φ _ := Φ.F
  restart _ s _ _ := (s, [])

/-- The digest: the slot (genesis, of slot `0`, has root `0`). -/
def dg₁ : Digest (List (FG.Att P₁.n)) Unit := fun _ s _ _ _ => s

/-- `rootAC` sends nothing. -/
theorem rootAC_step_emits (self : Fin P₁.n) (s : rootAC.State) (Φ : rootAC.Frm) (t : Time)
    (c : rootAC.Call) : (rootAC.step self s Φ t c).2 = [] := by
  cases c <;> rfl

/-- The duty head `(F, F, ∅)` is good at every frame. -/
theorem headOK_F (Φ : rootAC.Frm) : rootAC.HeadOK Φ ⟨Φ.F, Φ.F, ∅⟩ := by
  refine ⟨Relation.ReflTransGen.refl, fun h => ?_⟩
  exact absurd h.1 (Set.notMem_empty _)

/-- (a) `rootAC` meets requirements 1–3 and 5. -/
theorem rootAC_requirements : rootAC.Requirements where
  heads := by
    intro self U _ s Φ t₀ _
    refine ⟨fun _ _ d p h => ?_, fun t c Φ' _ _ e he => ?_⟩
    · simp only [rootAC, Option.some.injEq] at h
      injection h with hd _
      subst hd
      exact headOK_F Φ
    · rw [rootAC_step_emits] at he
      exact absurd he (List.not_mem_nil)
  source := by
    intro _ _ _ s Φ _ _ _ _ C h
    exact absurd h (by simp [rootAC])
  outputs := by
    intro _ _ _ _ _ _ _ _ _
    exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  payload := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    trivial

/-- (a) The initial configuration is reachable. -/
theorem init_reachable : Node.Reachable (fun _ => v₀) dg₁ v₀ (Node.Config.init rootAC) :=
  Relation.ReflTransGen.refl

/-- Time `0` is public. -/
theorem public_zero : P₁.IsPublic 0 := ⟨0, rfl⟩

/-- (a) The tick of time `0` is a step from the initial configuration. -/
theorem tick_at_zero :
    Node.Step (fun _ => v₀) dg₁ v₀ (Node.Config.init rootAC) (.tick 0 true) 0
      ⟨(Node.exec (fun _ => v₀) dg₁ v₀ (Node.init rootAC) 0 (.tick 0 true)).1, 0, .post⟩ :=
  ⟨le_rfl, ⟨public_zero, by simp [Node.Phase.at, Node.Config.init]⟩, trivial, rfl, rfl, rfl⟩

/-- The slot of time `1` is `1`. -/
theorem slotOf_one : P₁.slotOf 1 = 1 := by decide

/-- (a) The validator proposes at time `1 = t_1`. -/
theorem proposes_at_one : Node.Proposes (P := P₁) (fun _ => v₀) v₀ 1 := by
  refine ⟨by rw [slotOf_one]; exact Nat.one_pos, by rw [slotOf_one]; rfl, ?_⟩
  rfl

/-- (a) The tick of time `1` is a step from the initial configuration, the validator proposes
there, `ac_proposal` returns a proposal after the AC's tick step, and genesis's root is its
digest: the hypotheses of `HonestBlockAccepted` hold together. -/
theorem proposer_tick :
    (P₁.genesisBlock rootAC.genesisPayload).RootOk dg₁ ∧
    Node.Step (fun _ => v₀) dg₁ v₀ (Node.Config.init rootAC) (.tick 0 true) 1
      ⟨(Node.exec (fun _ => v₀) dg₁ v₀ (Node.init rootAC) 1 (.tick 0 true)).1, 1, .post⟩ ∧
    Node.Proposes (P := P₁) (fun _ => v₀) v₀ 1 ∧
    ∃ d p, (Node.acProposal
      (Node.tickStep (fun _ => v₀) dg₁ v₀ (Node.init rootAC) 1 0 .acTick).1 1).2.2 =
      some (d, p) := by
  refine ⟨rfl, ⟨by decide, ⟨one_dvd _, by simp [Node.Phase.at, Node.Config.init]⟩, trivial, rfl,
    rfl, rfl⟩, proposes_at_one, _, (), rfl⟩

/-- (b) The configuration after the tick of time `1` is reachable. -/
theorem reachable_after_tick :
    Node.Reachable (fun _ => v₀) dg₁ v₀
      ⟨(Node.exec (fun _ => v₀) dg₁ v₀ (Node.init rootAC) 1 (.tick 0 true)).1, 1, .post⟩ :=
  Relation.ReflTransGen.single ⟨.tick 0 true, 1, proposer_tick.2.1⟩

/-- `rootAC` with no valid payload: requirement 5 fails. -/
def invalidAC : NodeAC P₁ := { rootAC with validPayload := fun _ => False }

/-- The own block of time `1`, on the initial FG state. -/
noncomputable def ownBlock : invalidAC.Blk :=
  Node.mkBlock dg₁ v₀ (Store.init (P := P₁) ()) 1 0 (P₁.genesisBlock ()) ()

theorem ownBlock_eq : ownBlock = ⟨1, some 0, 1, v₀, 0, [], ()⟩ := by
  simp only [ownBlock, Node.mkBlock, slotOf_one]
  rfl

/-- The finality gadget accepts the own block: it does not read the AC payload. -/
theorem init_onBlock : ∃ fg', (Store.init (P := P₁) ()).onBlock ownBlock = some fg' := by
  rw [ownBlock_eq]
  have hg : P₁.genesisBlock () ∈ (Store.init (P := P₁) ()).tree := rfl
  unfold Store.onBlock
  dsimp only
  split_ifs with hc
  · exfalso
    rcases hc with hc | hc | hc
    · cases hc
    · cases hc
    · exact hc (Relation.ReflTransGen.single ⟨Set.mem_insert_of_mem _ hg, Set.mem_insert _ _, rfl⟩)
  · split
    · rename_i hn
      unfold FG.FGParams.stateTransition at hn
      rw [ite_eq_left ⟨by decide, fun a ha => absurd ha List.not_mem_nil⟩] at hn
      cases hn
    · exact ⟨_, rfl⟩

/-- (r) At time `1` the validator proposes, its finality gadget accepts the block, and the node
calls `ac_on_block` with it. No set `U` and previous frame `Φ₀` make that call lawful, because the
payload is not valid. -/
theorem ownBlock_breaks_callLaw :
    ∃ Φ, .ac ⟨.block ownBlock, Φ, []⟩ ∈
        (Node.exec (fun _ => v₀) dg₁ v₀ (Node.init invalidAC) 1 (.tick 0 true)).2 ∧
      ∀ U Φ₀, ¬ invalidAC.CallOK U Φ₀ 1 (.block ownBlock) Φ := by
  obtain ⟨fg', hon⟩ := init_onBlock
  have hsl : ¬ P₁.slotOf (1 : Time) < ownBlock.slot := lt_irrefl _
  have hem : ∀ (s : invalidAC.State) (Φ : invalidAC.Frm) (t : Time) (c : invalidAC.Call),
      (invalidAC.step v₀ s Φ t c).2 = [] := fun _ _ _ c => by cases c <;> rfl
  have hprop : ∀ s Φ t, invalidAC.proposal s Φ t = (s, some (⟨Φ.F, Φ.F, ∅⟩, ())) :=
    fun _ _ _ => rfl
  have hfr : (Node.frame (Node.acCall v₀ (Node.init invalidAC) 1 .tick).1).F =
    P₁.genesisBlock () := rfl
  have hfg : (Node.acCall v₀ (Node.init invalidAC) 1 .tick).1.fg = Store.init () := rfl
  have hob : ∀ st : NodeState invalidAC, st.fg = Store.init () →
      (Node.onBlock v₀ st 1 ownBlock).2 = [.fg (.block ownBlock true),
        .ac ⟨.block ownBlock, Node.frame { st with fg := fg' }, []⟩] := by
    intro st hst
    simp only [Node.onBlock, hsl, ite_false, hst]
    split
    · next h => exact absurd (h.symm.trans hon) (by simp)
    · next fg'' h =>
      obtain rfl : fg'' = fg' := Option.some.inj (h.symm.trans hon)
      simp only [Node.acCall, hem]
  have hbad : ∀ Φ U Φ₀, ¬ invalidAC.CallOK U Φ₀ 1 (.block ownBlock) Φ :=
    fun _ _ _ h => h.2.2.1
  suffices h : ∃ Φ, .ac ⟨.block ownBlock, Φ, []⟩ ∈
      (Node.exec (fun _ => v₀) dg₁ v₀ (Node.init invalidAC) 1 (.tick 0 true)).2 from
    h.imp fun Φ h => ⟨h, hbad Φ⟩
  simp only [Node.exec, Node.onTick, Node.runSteps, Node.tickSteps, Node.tickStep,
    proposes_at_one, ite_true, List.foldl, Node.acProposal, hprop, Node.proposeBlock, hfr, hfg]
  erw [hob _ rfl]
  exact ⟨_, List.mem_of_getElem? (i := 3) rfl⟩

end Consensus.Goldilocks.Compose.Test

end

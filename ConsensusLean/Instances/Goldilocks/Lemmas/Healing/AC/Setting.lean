module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Healing.AC
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Nodes
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Node.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Groups
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Committee
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.CompatibleSides
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Compatible.Later
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Compatible.Unlocked

public section

/-! # Goldilocks Healing: the healthy setting (healthy driven AC traces)

The healthy premises over an AC trace up to a horizon (`HealthyBaseUpTo`), and the
`restart_time` of a state of an honest node: the time of its latest restart
(`restartTime_state`). -/

namespace Consensus.Goldilocks.AC

variable {FGP : Type} {sp : ACParams} {H : Set (Fin sp.n)}
  {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP} {g : Time} {proposer : Nat → Fin sp.n}

/-- Finite health with deadline-bounded service, for the slot committees `K`. Driven duties
remain conditional on actual awake witnesses, so they assert no activity beyond the horizon. The
run starts at `K`'s committee start (a node may vote exactly in its committees' slots), its pools
and merged views hold committee votes (P, T), and fewer than half of each slot committee from `ḡ`
through `b` is faulty. The stock committee is `CommitteeDict.full`. -/
structure HealthyBaseUpTo (K : CommitteeDict sp.n) (tr : GTrace sp FGP) (H : Set (Fin sp.n))
    (U : Set (Blk sp.n FGP)) (proposer : Nat → Fin sp.n) (g b : Time) : Prop where
  run : ACRun proposer tr H U (committeeStart sp.genesisRoot K)
  driven : Driven proposer tr H
  sync : SyncACWindowBefore H U (gbar g) b tr
  catchUp : CatchACWindowBefore tr H U (gbar g) (2 * sp.Δ) b
  awake : ∀ y ∈ H, ∀ t, gbar g ≤ t → t ≤ b → tr.awake y t
  hsize : ∀ s, (K.committee s).ncard = sp.committeeSize
  hP : CommitteeP K tr H
  hT : CommitteeT K tr H
  cs2 : ∀ s : Nat, gbar g ≤ sp.ts s → sp.ts s ≤ b →
    2 * (K.committee s ∩ Hᶜ).ncard < sp.committeeSize

theorem le_gbar (g : Time) : g ≤ gbar g := le_max_left g 0

theorem gbar_nonneg (g : Time) : 0 ≤ gbar g := le_max_right g 0

theorem ts_sub_one (sp : ACParams) (a : Int) : sp.ts (a - 1) = sp.ts a - 4 * sp.Δ := by
  simp only [ACParams.ts]; ring

/-! ### Restart time of a state -/

/-- **The restart time of a state**: the state of an honest node before cut `i` has `restart_time =
−∞`, or the time of a restart of the node at an earlier cut. -/
theorem restartTime_state
    {ini} (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    (hini : ∀ y, VoteStart sp.genesisRoot (ini y)) {y : Fin sp.n}
    (hy : y ∈ H) (i : Nat) :
    (tr.state y i).restartTime = ⊥ ∨
      ∃ k < i, tr.RestartAt y k ∧ (tr.state y i).restartTime = (tr.time k : WithBot Time) := by
  induction i with
  | zero =>
    left
    change (tr.init y).restartTime = ⊥
    obtain ⟨m, hm⟩ := voteStart_iff.1 (hini y)
    rw [hr.init y hy, hm]; rfl
  | succ i ih =>
    have keep (h : (tr.state y (i + 1)).restartTime = (tr.state y i).restartTime) :
        (tr.state y (i + 1)).restartTime = ⊥ ∨ ∃ k < i + 1, tr.RestartAt y k ∧
          (tr.state y (i + 1)).restartTime = (tr.time k : WithBot Time) := by
      rw [h]
      exact ih.imp_right fun ⟨k, hk, h⟩ => ⟨k, hk.trans (Nat.lt_succ_self i), h⟩
    by_cases hc : ∃ ℓ, tr.CallAt y i ℓ
    · obtain ⟨ℓ, hc⟩ := hc
      have he := hr.exec i ℓ hc.2 (hc.1 ▸ hy)
      rw [hc.1] at he
      by_cases hrs : ℓ.call = .restart
      · refine Or.inr ⟨i, Nat.lt_succ_self i, ⟨ℓ, hc, hrs⟩, ?_⟩
        rw [hrs] at he
        rw [state_succ_of_call hc, show tr.post i = _ from (congrArg Prod.fst he).symm]
        exact ((restart_state sp) FGP y (tr.state y i) ℓ.frame (tr.time i)
          (frameIn_of_callAt hr hy hc).1 (hr.time_nonneg i)).2.2.2.2.2.1
      · refine keep ?_
        rw [state_succ_of_call hc, show tr.post i = _ from (congrArg Prod.fst he).symm]
        exact step_restartTime y _ _ _ _ hrs
    · exact keep (by rw [tr.state_succ_of_not fun ℓ h => hc ⟨ℓ, h⟩])

end Consensus.Goldilocks.AC

end

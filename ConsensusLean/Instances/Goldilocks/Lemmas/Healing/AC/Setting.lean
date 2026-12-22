module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Healing.AC
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.TryVote
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Nodes
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Node.Handlers
import ConsensusLean.Lemmas.Tactic.Linarith
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Compatible.Same
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Compatible.Later
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Compatible.Unlocked

public section

/-! # Goldilocks Healing: the healthy setting (healthy driven AC traces)

The healthy premises over an AC trace up to a horizon (`HealthyBaseUpTo`), and two facts about the
states of an honest node: its `restart_time` is the time of its latest restart
(`restartTime_state`), and `try_vote` at the vote deadline casts a vote (`tryVote_votes`). -/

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

section RestartTime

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
    by_cases hn : tr.node i = y ∧ tr.label i ≠ none
    · obtain ⟨ℓ, hℓ⟩ := Option.ne_none_iff_exists'.1 hn.2
      have hc : tr.CallAt y i ℓ := ⟨hn.1, hℓ⟩
      have hst : tr.state y (i + 1) = tr.post i := by
        simp only [Trace.state]; exact ite_eq_left hn
      have he := hr.exec i ℓ hℓ (hn.1 ▸ hy)
      rw [hn.1] at he
      have hpost : tr.post i =
          ((goldilocksAC sp FGP).step y (tr.state y i) ℓ.frame (tr.time i) ℓ.call).1 := by
        rw [he]
      rw [hst, hpost]
      by_cases hrs : ℓ.call = .restart
      · right
        have hΦ := (frameIn_of_callAt hr hy hc).1
        refine ⟨i, Nat.lt_succ_self i, ⟨ℓ, hc, hrs⟩, ?_⟩
        rw [hrs]
        exact ((restart_state sp) FGP y (tr.state y i) ℓ.frame (tr.time i) hΦ
          (hr.time_nonneg i)).2.2.2.2.2.1
      · rw [step_restartTime y _ _ _ _ hrs]
        exact ih.imp_right fun ⟨k, hk, h⟩ => ⟨k, hk.trans (Nat.lt_succ_self i), h⟩
    · have hst : tr.state y (i + 1) = tr.state y i := by
        simp only [Trace.state]; exact ite_eq_right hn
      rw [hst]
      exact ih.imp_right fun ⟨k, hk, h⟩ => ⟨k, hk.trans (Nat.lt_succ_self i), h⟩

end RestartTime

/-! ### Voted slot of a state -/

section VotedSlot

/-- `try_vote` at `t_s + Δ` of a joined node that has not voted in slot `s = slot(t)` casts a
vote of slot `s`. -/
theorem tryVote_votes (x : Fin sp.n) {A : ACState sp.n} (Φ : Frm sp.n FGP) {t : Time}
    (hj : joined sp A t) (hv : A.votedSlot ≠ sp.slot t) (ht : t = sp.ts (sp.slot t) + sp.Δ)
    (hp : A.mayVote (sp.slot t) = true) :
    ∃ e ∈ (tryVote sp x A Φ t).2, e.msg.slot = sp.slot t :=
  tryVote_casts x Φ hj hv ht hp

end VotedSlot

end Consensus.Goldilocks.AC

end

module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.MergedSplit

@[expose] public section

/-! # Run kit: a delivered envelope is held and stamped

After an AC call that delivers an envelope of a non-genesis root, the node holds the envelope
(`env_step`) and has a stamp of its payload (`obs_step`). -/

namespace Consensus.EpbsGoldilocks.Kit

open Goldilocks.AC (ACParams)

variable {sp : ACParams}

/-! ## Restart time and observations

`ObsKeep t A B`: `B` keeps `A`'s restart time and observations and records new observations
only at `t`. -/

def ObsKeep (t : Time) (A B : State sp.n) : Prop :=
  B.restartTime = A.restartTime ∧ (∀ e ∈ A.observations, e ∈ B.observations) ∧
    ∀ e ∈ B.observations, e ∈ A.observations ∨ e.2 = t

theorem ObsKeep.refl' {t : Time} {A B : State sp.n} (hr : B.restartTime = A.restartTime)
    (ho : B.observations = A.observations) : ObsKeep t A B :=
  ⟨hr, fun _ he => ho ▸ he, fun _ he => Or.inl (ho ▸ he)⟩

theorem ObsKeep.trans {t : Time} {A B C : State sp.n} (h1 : ObsKeep t A B) (h2 : ObsKeep t B C) :
    ObsKeep t A C :=
  ⟨h2.1.trans h1.1, fun e he => h2.2.1 e (h1.2.1 e he), fun e he =>
    (h2.2.2 e he).elim (h1.2.2 e) Or.inr⟩

theorem obsKeep_receive (A : State sp.n) (t : Time) (m : Message sp.n) :
    ObsKeep t A (AC.receive sp A t m) := by
  cases m <;> dsimp only [AC.receive]
  case envelope p =>
    split_ifs
    · exact .refl' rfl rfl
    · exact .refl' rfl rfl
    · exact ⟨rfl, fun e he => List.mem_cons_of_mem _ he, fun e he => by
        rcases List.mem_cons.1 he with rfl | he
        · exact Or.inr rfl
        · exact Or.inl he⟩
  all_goals first | exact .refl' rfl rfl | (split_ifs <;> exact .refl' rfl rfl)

/-- Receiving a new envelope stamps its payload, from its first stamp. -/
theorem obs_receive (A : State sp.n) (t : Time) (p : Envelope sp.n) (hn : ¬ A.holds p)
    (hg : p.root ≠ sp.genesisRoot) :
    ∃ u, ((⟨p.slot, p.root, p.payload⟩ : SampleObs), u) ∈
        (AC.receive sp A t (.envelope p)).observations ∧
      ((⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations ∨ u = t) := by
  dsimp only [AC.receive]
  split_ifs with h h'
  · exact (h.elim hn hg).elim
  · obtain ⟨u, hu⟩ := h'; exact ⟨u, hu, Or.inl hu⟩
  · exact ⟨t, List.mem_cons_self, Or.inr rfl⟩

theorem obsKeep_optimistic (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    ObsKeep t A (AC.optimistic sp A Φ t) := by
  classical
  unfold AC.optimistic AC.record; dsimp only
  split <;> split_ifs <;> exact .refl' rfl rfl

theorem obsKeep_tryHead (A : State sp.n) (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) :
    ObsKeep t A (AC.tryHead sp A Φ t self).1 := by
  classical
  unfold AC.tryHead; dsimp only
  generalize hw : AC.walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  have hU : U.restartTime = A.restartTime ∧ U.observations = A.observations := by
    have : (AC.walk sp A Φ t false false).1.restartTime = A.restartTime ∧
      (AC.walk sp A Φ t false false).1.observations = A.observations := ⟨rfl, rfl⟩
    rw [hw] at this; exact this
  split
  · exact .refl' rfl rfl
  split
  · exact .refl' rfl rfl
  split
  · exact .refl' hU.1 hU.2
  refine ObsKeep.trans ?_ ((obsKeep_receive _ _ _).trans (obsKeep_optimistic _ _ _))
  exact .refl' hU.1 hU.2

/-- A new envelope delivered to the node has its payload stamped after the call, from its first
stamp. -/
theorem obs_step (self : Fin sp.n) (A : State sp.n) (Φ : Frame sp.n) (t : Time) (p : Envelope sp.n)
    (hn : ¬ A.holds p) (hg : p.root ≠ sp.genesisRoot) :
    ∃ u, ((⟨p.slot, p.root, p.payload⟩ : SampleObs), u) ∈
        ((epbsAC sp).step self A Φ t (.message (.envelope p))).1.observations ∧
      ((⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations ∨ u = t) := by
  obtain ⟨u, hu, hu'⟩ := obs_receive (eraseState A) t p hn hg
  exact ⟨u, ((obsKeep_optimistic _ _ _).trans (obsKeep_tryHead ..)).2.1 _ hu, hu'⟩

/-! ## Held envelopes are kept

`EnvKeep A B`: `B` holds every envelope `A` holds, with its stamp. A delivered envelope of a
non-genesis root is held afterwards (`env_step`). -/

def EnvKeep (A B : State sp.n) : Prop := ∀ e ∈ A.envelopes, e ∈ B.envelopes

theorem EnvKeep.refl' {A B : State sp.n} (h : B.envelopes = A.envelopes) : EnvKeep A B :=
  fun _ he => h ▸ he

theorem EnvKeep.trans {A B C : State sp.n} (h1 : EnvKeep A B) (h2 : EnvKeep B C) :
    EnvKeep A C := fun e he => h2 e (h1 e he)

theorem envKeep_receive (A : State sp.n) (t : Time) (m : Message sp.n) :
    EnvKeep A (AC.receive sp A t m) := by
  cases m <;> dsimp only [AC.receive]
  case envelope o =>
    split_ifs
    · exact .refl' rfl
    all_goals exact fun e he => List.mem_cons_of_mem _ he
  all_goals first | exact .refl' rfl | (split_ifs <;> exact .refl' rfl)

theorem env_receive (A : State sp.n) (t : Time) (p : Envelope sp.n)
    (hg : p.root ≠ sp.genesisRoot) :
    ∃ u, (p, u) ∈ (AC.receive sp A t (.envelope p)).envelopes ∧ ((p, u) ∈ A.envelopes ∨ u = t) := by
  dsimp only [AC.receive]
  split_ifs with h
  · obtain ⟨u, hu⟩ := h.resolve_right hg; exact ⟨u, hu, Or.inl hu⟩
  all_goals exact ⟨t, List.mem_cons_self, Or.inr rfl⟩

theorem envKeep_optimistic (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    EnvKeep A (AC.optimistic sp A Φ t) := by
  classical
  unfold AC.optimistic AC.record; dsimp only
  split <;> split_ifs <;> exact .refl' rfl

theorem envKeep_tryHead (A : State sp.n) (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) :
    EnvKeep A (AC.tryHead sp A Φ t self).1 := by
  classical
  unfold AC.tryHead; dsimp only
  generalize hw : AC.walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  have hU : U.envelopes = A.envelopes := by
    have : (AC.walk sp A Φ t false false).1.envelopes = A.envelopes := rfl
    rw [hw] at this; exact this
  split
  · exact .refl' rfl
  split
  · exact .refl' rfl
  split
  · exact .refl' hU
  refine EnvKeep.trans ?_ ((envKeep_receive _ _ _).trans (envKeep_optimistic _ _ _))
  exact .refl' hU

/-- A delivered envelope is held after the call, from its first receipt. -/
theorem env_step (self : Fin sp.n) (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (p : Envelope sp.n) (hg : p.root ≠ sp.genesisRoot) :
    ∃ u, (p, u) ∈ ((epbsAC sp).step self A Φ t (.message (.envelope p))).1.envelopes ∧
      ((p, u) ∈ A.envelopes ∨ u = t) := by
  obtain ⟨u, hu, hu'⟩ := env_receive (eraseState A) t p hg
  exact ⟨u, ((envKeep_optimistic _ _ _).trans (envKeep_tryHead _ _ _ _)) _ hu, hu'⟩

end Consensus.EpbsGoldilocks.Kit

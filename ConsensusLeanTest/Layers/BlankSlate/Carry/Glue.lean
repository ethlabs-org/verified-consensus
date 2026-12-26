module
public import ConsensusLeanTest.Layers.BlankSlate.Carry.Laws
public import Mathlib.Data.Set.Card

public section

/-! # The claims follow from the laws

Proved once, for every member of the carrying family. `followedFrom` is the heart: what a node found
in a slot is voted for by all in every later slot. Safety, progress and survival are short after it.

A run that is good from the start (`g = 0`) needs no `RecoveryLaws`: there every lock rests on a
result, and results are voted for. -/

namespace Consensus.Slate.Carry

variable {V B : Type} [PartialOrder B] {S : Sys V B} {span life hold : Nat}

theorem OneChain.symm {C D : B} (h : OneChain C D) : OneChain D C := Or.symm h

/-- Blocks below two results on one chain are on one chain. -/
theorem StepLaws.below (h : StepLaws S) {C D R R' : B} (hRR : OneChain R R') (hC : C ≤ R)
    (hD : D ≤ R') : OneChain C D :=
  hRR.elim (fun hle => h.tree C D R' (hC.trans hle) hD) fun hle => h.tree C D R hC (hD.trans hle)

/-- What all voters of a good slot vote for is below every result of the slot. -/
theorem StepLaws.all_result (h : StepLaws S) {s : Nat} {C : B} (hg : S.good s)
    (hall : S.AllVoteFor s C) {v : V} {R : B} (hR : S.result v s = some R) : C ≤ R := by
  obtain ⟨R', h1, h2⟩ := h.found s C hg hall v (h.resultAwake v s R hR)
  exact Option.some.inj (h1.symm.trans hR) ▸ h2

/-- **What a node found is voted for by all, in every later slot** of a good stretch from `g`. -/
theorem followedFrom (h : StepLaws S) (hl : LockLaws life S) {g : Nat}
    (hr : g ≠ 0 → RecoveryLaws span S) :
    ∀ s', (∀ i, g ≤ i → i < s' → S.good i) → ∀ s u R C, g ≤ s →
      (g = 0 ∨ g + (span + life) ≤ s + 2) → s < s' → S.result u s = some R → C ≤ R →
        S.AllVoteFor s' C := by
  intro s'
  induction s' using Nat.strong_induction_on with
  | _ s' ih =>
  intro hs s u R C hgs hg hss hR hC
  obtain ⟨t, rfl⟩ : ∃ t, s' = t + 1 := ⟨s' - 1, by omega⟩
  have hgt := hs t (by omega) (by omega)
  have hs' : ∀ m, m ≤ t → ∀ i, g ≤ i → i < m → S.good i := fun m hm i h1 h2 => hs i h1 (by omega)
  intro v hv
  obtain ⟨u', R', hR', hC'⟩ : ∃ u' R', S.result u' t = some R' ∧ C ≤ R' := by
    rcases Nat.lt_or_ge s t with hst | hst
    · obtain ⟨R', h1, h2⟩ := h.found t C hgt
        (ih t (by omega) (hs' t le_rfl) s u R C hgs hg hst hR hC) v (h.joined t hv)
      exact ⟨v, R', h1, h2⟩
    · obtain rfl : s = t := by omega
      exact ⟨u, R, hR, hC⟩
  refine h.carried t v u' R' C hgt hv hR' hC' fun X hX => ?_
  obtain ⟨j, h1, h2, hw, Rj, hRj, hXR⟩ := hl.held v (t + 1) X hX
  rcases Nat.lt_trichotomy s j with hsj | rfl | hjs
  · exact h.tree C X Rj (h.all_result (hs j (by omega) (by omega))
      (ih j (by omega) (hs' j (by omega)) s u R C hgs hg hsj hR hC) hRj) hXR
  · exact h.below (h.agree s u v R Rj (hs s hgs (by omega)) hR hRj) hC hXR
  · have hall : S.AllVoteFor s X := by
      rcases Nat.eq_zero_or_pos g with rfl | hpos
      · exact ih s (by omega) (hs' s (by omega)) j v Rj X (Nat.zero_le _) (Or.inl rfl) hjs hRj hXR
      · exact (hr (by omega)).lasting g j s v X (hs' s (by omega)) (by omega) hjs hw
    exact (h.tree X C R (h.all_result (hs s hgs (by omega)) hall hR) hC).symm

/-- A lock held after a settled slot is voted for by all from the slot before it on. -/
theorem lock_voted (h : StepLaws S) (hl : LockLaws life S) {g : Nat}
    (hr : g ≠ 0 → RecoveryLaws span S) {s t s' : Nat} (hs : ∀ i, g ≤ i → i < s' → S.good i)
    (hg : g = 0 ∨ g + (span + life) ≤ s + 2) (hst : s < t) (hts : t ≤ s' + 1) {w : V} {X : B}
    (hX : S.bound w t X) : S.AllVoteFor s' X := by
  obtain ⟨j, h1, h2, hw, Rj, hRj, hXR⟩ := hl.held w t X hX
  rcases Nat.eq_zero_or_pos g with rfl | hpos
  · exact followedFrom h hl hr s' hs j w Rj X (Nat.zero_le _) (Or.inl rfl) (by omega) hRj hXR
  · exact (hr (by omega)).lasting g j s' w X hs (by omega) (by omega) hw

/-- **Safety**, from a first good slot `g`. -/
theorem safeAt (h : StepLaws S) (hl : LockLaws life S) {g : Nat}
    (hr : g ≠ 0 → RecoveryLaws span S) : S.SafeAt (span + life) g := by
  intro s v C ⟨hs, hgs, hg⟩ ⟨⟨R, hR, hC⟩, _⟩
  have key : ∀ {s s' : Nat} {v v' : V} {C C' R R' : B}, S.Settled (span + life) g s → s ≤ s' →
      S.result v s = some R → C ≤ R → S.result v' s' = some R' → C' ≤ R' → OneChain C C' := by
    intro s s' v v' C C' R R' ⟨hs, hgs, hg⟩ hle hR hC hR' hC'
    rcases hle.lt_or_eq with hlt | rfl
    · exact h.tree C C' R' (h.all_result (hs s' (by omega))
        (followedFrom h hl hr s' (fun i h1 _ => hs i h1) s v R C hgs hg hlt hR hC) hR') hC'
    · exact h.below (h.agree s v v' R R' (hs s hgs) hR hR') hC hC'
  have all : ∀ s' > s, S.AllVoteFor s' C := fun s' hss =>
    followedFrom h hl hr s' (fun i h1 _ => hs i h1) s v R C hgs hg hss hR hC
  refine ⟨all, fun s' hss w hw => ?_, ?_⟩
  · obtain ⟨R', hR', hCR'⟩ := h.found s' C (hs s' (by omega)) (all s' hss) w hw
    refine ⟨⟨R', hR', hCR'⟩, fun X hX => ?_⟩
    have hX' := lock_voted h hl hr (s := s) (s' := s') (fun i h1 _ => hs i h1) hg (by omega)
      le_rfl hX
    exact h.tree C X R' hCR' (h.all_result (hs s' (by omega)) hX' hR')
  · intro s' v' C' hs' ⟨⟨R', hR', hC'⟩, _⟩
    rcases le_total s s' with hle | hle
    · exact key ⟨hs, hgs, hg⟩ hle hR hC hR' hC'
    · exact (key hs' hle hR' hC' hR hC).symm

/-- **Progress**, from a first good slot `g`. -/
theorem liveAt (h : StepLaws S) (hl : LockLaws life S) {g : Nat}
    (hr : g ≠ 0 → RecoveryLaws span S) (hp : LeadLaws S) : S.LiveAt (span + life) g := by
  intro s b ⟨hs, hgs, hg⟩ hled v hv
  have hall : S.AllVoteFor (s + 1) b := hp.followed s b (hs s hgs) hled fun w X hX =>
    lock_voted h hl hr (s := s) (s' := s) (fun i h1 _ => hs i h1) hg (by omega) le_rfl hX
  obtain ⟨R, hR, hbR⟩ := h.found (s + 1) b (hs _ (by omega)) hall v hv
  refine ⟨⟨R, hR, hbR⟩, fun X hX => ?_⟩
  have hX' := lock_voted h hl hr (s := s) (s' := s + 1) (fun i h1 _ => hs i h1) hg (by omega)
    le_rfl hX
  exact h.tree b X R hbR (h.all_result (hs _ (by omega)) hX' hR)

/-- **The output survives an outage.** -/
theorem survives (h : StepLaws S) (hl : LockLaws life S) (ho : OutageLaws span hold S) :
    S.Survives span hold := by
  intro m e v s C O hsm ⟨⟨R, hR, hCR⟩, _⟩
  have hr : (0 : Nat) ≠ 0 → RecoveryLaws span S := fun h0 => absurd rfl h0
  have h0 := O.short
  have early : ∀ i, s < i → i ≤ m + 1 → S.AllVoteFor i C := fun i h1 h2 =>
    followedFrom h hl hr i (fun i' _ h3 => O.before i' (by omega)) s v R C (Nat.zero_le _)
      (Or.inl rfl) h1 hR hCR
  have locked : ∀ w, (∀ i, m ≤ i + span → i ≤ m → w ∈ S.awake i) → ∀ t, m + 2 ≤ t → t ≤ e →
      (∀ i, m < i → i < t → S.AllVoteFor i C) → S.bound w t C := fun w hw t h1 h2 hall =>
    ho.kept w m C (fun i h4 h5 => h.found i C (O.before i h5) (early i (by omega) (by omega)) w
      (hw i (by omega) h5)) (by omega) t h1 (by omega) hall
  have all : ∀ s', s < s' → S.AllVoteFor s' C := by
    intro s'
    induction s' using Nat.strong_induction_on with
    | _ s' ih =>
    intro hs'
    rcases Nat.lt_or_ge (m + 1) s' with hm | hm
    swap
    · exact early s' hs' hm
    obtain ⟨t, rfl⟩ : ∃ t, s' = t + 1 := ⟨s' - 1, by omega⟩
    intro w hw
    rcases Nat.lt_or_ge e (t + 1) with he | he
    · have hgt := O.after t (by omega)
      obtain ⟨Rt, hRt, hCRt⟩ := h.found t C hgt (ih t (by omega) (by omega)) w (h.joined t hw)
      refine h.carried t w w Rt C hgt hw hRt hCRt fun X hX => ?_
      obtain ⟨j, h1, h2, hX, -⟩ := hl.held w (t + 1) X hX
      exact ho.written m e s C O (by omega) j (fun i h3 h4 => ih i (by omega) h3) w X hX
    · exact ho.obeyed (t + 1) w C hw
        (locked w (O.stayed (t + 1) (by omega) he w hw) (t + 1) (by omega) he
          fun i h1 h2 => ih i h2 (by omega))
  refine ⟨fun s' hs' => all s' hs', fun s' hs' w hw => ?_, fun w hw s' h1 h2 D hD => ?_⟩
  · obtain ⟨R', hR', hCR'⟩ := h.found s' C (O.after s' hs') (all s' (by omega)) w hw
    refine ⟨⟨R', hR', hCR'⟩, fun X hX => ?_⟩
    obtain ⟨j, h1, h2, hX, -⟩ := hl.held w (s' + 1) X hX
    exact ho.written m e s C O (by omega) j (fun i h3 _ => all i h3) w X hX
  · exact (hD.2 C (locked w hw (s' + 1) (by omega) (by omega) fun i h3 _ =>
      all i (by omega))).symm

end Consensus.Slate.Carry

end

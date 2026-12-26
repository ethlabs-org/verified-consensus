module
public import ConsensusLeanTest.Layers.BlankSlate.Models.Engine

public section

/-! # The generic statement is today's statement, for the engine

`correct_iff`: today's three statements together hold of a protocol exactly if `Correct` holds of
the engine model with it, for every finite set of validators. Each lemma takes one group of
guarantees across, in both directions, on one run. Nothing is proved about any protocol here. -/

namespace Consensus.Slate.Engine

open Consensus Consensus.Model

variable {O : OutputSchema} {V : Type} [Fintype V] [DecidableEq V] {F : ProtocolFamily O}
  {txs : ∀ pub, (F pub).Object → List Tx} {E : Env V} {rho : Run F E} {L : Leaders F}
  {K : Consensus.Advert} {α : ℚ}

theorem read_of {c : Capability} {g : O.Id} (h : O.output c = some g) :
    (behaviour txs rho).read c = some (rho.readIdx g) := by
  simp [behaviour, h]

theorem of_read {c : Capability} {rd : V → Nat → List Tx}
    (h : (behaviour txs rho).read c = some rd) : ∃ g, O.output c = some g ∧ rho.readIdx g = rd :=
  Option.map_eq_some_iff.mp h

theorem getD_available (g : O.Id) :
    ((behaviour txs rho).read .available).getD (rho.readIdx g) =
      rho.readIdx ((O.output .available).getD g) := by
  change ((O.output .available).map _).getD _ = _
  cases O.output .available <;> rfl

theorem watched_eq :
    (advert L K α V).watched (behaviour txs rho).luck = committee L rho := by
  funext t
  change watched L V ⟨E, rho.key, rho.sel⟩ t = committee L rho t
  unfold watched committee
  cases L.committee (pubOf E) t <;> rfl

theorem sleepy_iff : Slate.Sleepy (behaviour txs rho).toWorld (advert L K α V) (sleepyAd L K V) ↔
    Consensus.Sleepy L K rho := by
  unfold Slate.Sleepy Consensus.Sleepy
  rw [watched_eq]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩, fun h => ⟨h.1, h.2.1, h.2.2, trivial⟩⟩

theorem outage_iff {T b₀ b₁ : Time} :
    Slate.Outage (behaviour txs rho).toWorld (advert L K α V) (sleepyAd L K V) (outageAd K) T b₀
      b₁ ↔ Consensus.Outage L K rho T b₀ b₁ := by
  unfold Slate.Outage Consensus.Outage
  rw [watched_eq]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, trivial⟩⟩

theorem healthy_iff {g : Time} :
    Slate.Healthy (behaviour txs rho).toWorld (advert L K α V) (healthyAd L K V) g ↔
      Consensus.Healthy L K rho g := by
  unfold Slate.Healthy Consensus.Healthy
  rw [watched_eq]
  exact Iff.rfl

theorem always_of (h : AlwaysRun rho (txs (pubOf E)) (Accountable α rho)) :
    Always (behaviour txs rho) (advert L K α V) ∧ AlwaysTx (behaviour txs rho) := by
  refine ⟨⟨?_, ?_, ?_, ?_, h.nonFraming⟩, ⟨?_, ?_⟩⟩
  · intro c₁ c₂ rd₁ rd₂ hr h₁ h₂
    obtain ⟨g₁, hg₁, rfl⟩ := of_read h₁
    obtain ⟨g₂, hg₂, rfl⟩ := of_read h₂
    exact h.nested c₁ c₂ g₁ g₂ hr hg₁ hg₂
  · intro rd hrd
    obtain ⟨g, hg, rfl⟩ := of_read hrd
    exact h.finalMonotone g hg
  · intro rd hrd
    obtain ⟨g, hg, rfl⟩ := of_read hrd
    exact h.finalAccountable g hg
  · intro β rd hβ
    cases hβ
  · intro c rd hrd
    obtain ⟨g, hg, rfl⟩ := of_read hrd
    exact h.noRepeats c g hg
  · refine h.noneInvented.imp_left fun hh c rd hrd => ?_
    obtain ⟨g, hg, rfl⟩ := of_read hrd
    exact hh c g hg

theorem always_to (h : Always (behaviour txs rho) (advert L K α V))
    (ht : AlwaysTx (behaviour txs rho)) : AlwaysRun rho (txs (pubOf E)) (Accountable α rho) where
  nested c₁ c₂ _ _ hr h₁ h₂ := h.nested c₁ c₂ _ _ hr (read_of h₁) (read_of h₂)
  finalMonotone _ hg := h.finalGrows _ (read_of hg)
  noRepeats c _ hg := ht.noRepeats c _ (read_of hg)
  noneInvented := ht.noneInvented.imp_left fun hh c _ hg => hh c _ (read_of hg)
  finalAccountable _ hg := h.accountable _ (read_of hg)
  nonFraming := h.noFraming

theorem sleepy_of (h : SleepyRun L K rho (Consensus.Sleepy L K rho) (Consensus.Outage L K rho)) :
    WhenSleepy (behaviour txs rho) (advert L K α V) (sleepyAd L K V) ∧
      ThroughOutage (behaviour txs rho) (advert L K α V) (sleepyAd L K V) (outageAd K) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro c rd hne hrd hs
    obtain ⟨g, hg, rfl⟩ := of_read hrd
    exact h.sleepySafe c g hne hg (sleepy_iff.mp hs)
  · intro c rd hne hrd i hs hch
    obtain ⟨g, hg, rfl⟩ := of_read hrd
    exact h.sleepyLive c g hne hg i (sleepy_iff.mp hs) hch
  · intro rd hrd T b₀ b₁ ho
    obtain ⟨g, hg, rfl⟩ := of_read hrd
    rw [getD_available]
    exact h.persists g hg T b₀ b₁ (outage_iff.mp ho)

theorem sleepy_to (h : WhenSleepy (behaviour txs rho) (advert L K α V) (sleepyAd L K V))
    (ho : ThroughOutage (behaviour txs rho) (advert L K α V) (sleepyAd L K V) (outageAd K)) :
    SleepyRun L K rho (Consensus.Sleepy L K rho) (Consensus.Outage L K rho) where
  sleepySafe c _ hne hg hs := h.safe c _ hne (read_of hg) (sleepy_iff.mpr hs)
  sleepyLive c _ hne hg i hs hled :=
    h.live c _ hne (read_of hg) i (sleepy_iff.mpr hs) hled
  persists g hg T b₀ b₁ hout := by
    have := ho _ (read_of hg) T b₀ b₁ (outage_iff.mpr hout)
    rw [getD_available] at this
    exact this

theorem healthy_of (h : HealthyRun L K rho (Consensus.Healthy L K rho)) :
    WhenHealthy (behaviour txs rho) (advert L K α V) (healthyAd L K V) := by
  refine ⟨?_, ?_⟩
  · intro c rd hrd i gst hh hch
    obtain ⟨g, hg, rfl⟩ := of_read hrd
    exact h.healthyLive c g hg i gst (healthy_iff.mp hh) hch
  · intro c rd hne hrd i gst hh hch
    obtain ⟨g, hg, rfl⟩ := of_read hrd
    exact h.healedSafe c g hne hg i gst (healthy_iff.mp hh) hch

theorem healthy_to (h : WhenHealthy (behaviour txs rho) (advert L K α V) (healthyAd L K V)) :
    HealthyRun L K rho (Consensus.Healthy L K rho) where
  healthyLive c _ hg i gst hh hled := h.live c _ (read_of hg) i gst (healthy_iff.mpr hh) hled
  healedSafe c _ hne hg i gst hh hled :=
    h.healed c _ hne (read_of hg) i gst (healthy_iff.mpr hh) hled

/-- **Today's statements are the generic statement of the engine model.** -/
theorem correct_iff (F : ProtocolFamily O) (L : Leaders F) (K : Consensus.Advert)
    (txs : ∀ pub, (F pub).Object → List Tx) (α : ℚ) :
    (AlwaysCorrect F txs α ∧ SleepyCorrect L K ∧ HealthyCorrect L K) ↔
      ∀ (V : Type) [Fintype V] [DecidableEq V], Correct (model F V txs) (advert L K α V) := by
  constructor
  · rintro ⟨hA, hS, hH⟩ V _ _
    refine ⟨fun r hr => (always_of (hA V r.1 r.2 hr)).1,
      fun r hr => (always_of (L := L) (K := K) (hA V r.1 r.2 hr)).2, ?_, ?_, ?_⟩
    · intro s hs r hr
      obtain rfl := Option.some.inj hs
      exact (hS V r.1 r.2 hr).imp_left fun h => (sleepy_of h).1
    · intro s o hs ho r hr
      obtain rfl := Option.some.inj hs
      obtain rfl := Option.some.inj ho
      exact (hS V r.1 r.2 hr).imp_left fun h => (sleepy_of h).2
    · intro h hh r hr
      obtain rfl := Option.some.inj hh
      exact (hH V r.1 r.2 hr).imp_left healthy_of
  · intro h
    refine ⟨fun V _ _ E rho hv => ?_, fun V _ _ E rho hv => ?_, fun V _ _ E rho hv => ?_⟩
    · exact always_to ((h V).always ⟨E, rho⟩ hv) ((h V).alwaysTx ⟨E, rho⟩ hv)
    · rcases (h V).sleepy _ rfl ⟨E, rho⟩ hv with h1 | h1
      · rcases (h V).outage _ _ rfl rfl ⟨E, rho⟩ hv with h2 | h2
        · exact Or.inl (sleepy_to h1 h2)
        · exact Or.inr h2
      · exact Or.inr h1
    · exact ((h V).healthy _ rfl ⟨E, rho⟩ hv).imp_left healthy_to

end Consensus.Slate.Engine

end

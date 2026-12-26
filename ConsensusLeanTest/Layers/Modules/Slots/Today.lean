module
public import ConsensusLeanTest.Layers.Modules.Slots.Draws
public import ConsensusLeanTest.Layers.Modules.Generic.Occurs
public import ConsensusLean.Spec.Occurs

public section

/-! # The new statement is today's

A slot-based protocol is correct in the sense of `Generic/Engine` if and only if it is correct in
the sense of `ConsensusLean/Spec/Correct`. So no claim about ledgers is lost, and what is proved
today about Goldilocks and ePBS holds for the new statement. -/

namespace Consensus.Layers.Modules.Slots

open Model Blocks Engine

variable {O : OutputSchema} {F : ProtocolFamily O} {L : Leaders F} {K : Advert}
  {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {rho : Run F E}

/-- The engine service of a capability. -/
def service : Capability → Service
  | .final => .final
  | .stable => .stable
  | .available => .available

theorem cap_service (c : Capability) : cap (service c) = c := by cases c <;> rfl

theorem out_eq {c : Capability} {g : O.Id} (h : O.output c = some g) :
    (system F E).out (service c) =
      some fun rho v i x => List.IsPrefix (α := Tx) x (rho.1.readIdx g v i) := by
  simp only [system, cap_service, h]
  rfl

omit [DecidableEq V] in
theorem cutTime_nonneg (hv : rho.StructuralValid) (i : Nat) :
    0 ≤ rho.cutTime i := by
  unfold Run.cutTime
  split
  · exact le_rfl
  · split
    · next h => exact (hv.in_horizon _ (List.mem_of_getElem? h)).1
    · exact le_rfl

/-- **The guarantees of every run.** -/
theorem always {txs : (protoOf F E).Object → List Tx} (m : Meets (system F E) (terms (offer L K) E))
    (hv : rho.StructuralValid) (h : Honesty rho txs) :
    AlwaysRun rho txs (Consensus.Accountable K.params.α rho) where
  nested c₁ c₂ g₁ g₂ hc h₁ h₂ v i hi hh := m.nested (service c₁) (service c₂) _ _
    (by cases c₁ <;> cases c₂ <;> simp_all [service, Service.rank, Capability.rank])
    (out_eq h₁) (out_eq h₂) ⟨rho, hv⟩ v i _ ⟨hi, hh⟩ (List.prefix_refl _)
  finalMonotone g hg v i j hi hij hj h₁ h₂ := m.keep .final _ (out_eq hg) ⟨rho, hv⟩ v i v j _
    ⟨rfl, hij, ⟨hi.1, h₁⟩, hj.1, h₂⟩ (List.prefix_refl _)
  noRepeats c g hg v i hi hh := h.noRepeats c g hg v i ⟨hi, hh⟩
  noneInvented := h.noneInvented.elim
    (fun h => Or.inl fun c g hg v i hi hh => h c g hg v i ⟨hi, hh⟩)
    fun h => Or.inr (by unfold Clean at h; tauto)
  finalAccountable g hg := by
    by_cases hc : rho.HashCollision
    · exact Or.inr hc
    refine Or.inl fun u v i j hi hj hu hw => or_iff_not_imp_right.2 fun hn => ?_
    exact m.agree .final _ (out_eq hg) ⟨rho, hv⟩ u i v j _ _
      ⟨⟨hi.1, hu⟩, ⟨hj.1, hw⟩, hc, hn⟩ (List.prefix_refl _) (List.prefix_refl _)
  nonFraming v d hd := (h.nonFraming v d hd).imp_left fun hs hc => hs <| by
    obtain ⟨o, ⟨u, i, h1, h2, h3, h4⟩, o', ⟨u', i', h1', h2', h3', h4'⟩, h5⟩ := hc
    exact ⟨o, ⟨u, i, ⟨h1, h3⟩, h2, h4⟩, o', ⟨u', i', ⟨h1', h3'⟩, h2', h4'⟩, h5⟩

/-- Safety from a time on from which reads are covered. -/
theorem ready_safe (m : Meets (system F E) (terms (offer L K) E)) (hv : rho.StructuralValid)
    (hc : Clean rho) {c : Capability} {g : O.Id} (hf : c ≠ .final) (hg : O.output c = some g)
    {t : Time} (ht : SafeFrom (offer L K) rho c t) :
    (reads rho).ReadySafe (Consensus.delays rho K.params.catchUp) g t := by
  have key : ∀ v i w j, (reads rho).InCuts t i → (reads rho).InCuts t j →
      rho.point.Ready (Consensus.delays rho K.params.catchUp) v (rho.cutTime i) →
      rho.point.Ready (Consensus.delays rho K.params.catchUp) w (rho.cutTime j) →
      BothSafe (offer L K) rho c v i w j := fun v i w j hi hj h₁ h₂ =>
    ⟨hc, t, ht, ⟨hi.1, hi.2, h₁⟩, hj.1, hj.2, h₂⟩
  constructor
  · intro u v i j hi hj hu hw
    have := key u i v j hi hj hu hw
    refine m.agree (service c) _ (out_eq hg) ⟨rho, hv⟩ u i v j _ _ ?_
      (List.prefix_refl _) (List.prefix_refl _)
    cases c
    exacts [this, this, absurd rfl hf]
  · intro v i j hi hij hj h₁ h₂
    have := key v i v j hi hj h₁ h₂
    refine m.keep (service c) _ (out_eq hg) ⟨rho, hv⟩ v i v j _ ?_ (List.prefix_refl _)
    cases c
    exacts [⟨rfl, hij, this⟩, ⟨rfl, hij, this⟩, absurd rfl hf]

/-- Liveness from a time on from which transactions get in. -/
theorem tx_live (m : Meets (system F E) (terms (offer L K) E)) (hv : rho.StructuralValid)
    (hc : Clean rho) {c : Capability} {g : O.Id} (hg : O.output c = some g) {t d : Time}
    (ht : LiveFrom (offer L K) rho c t d) :
    (reads rho).TxLive (Consensus.delays rho K.params.catchUp) g t d := by
  intro x s s' hx hs hh v hr
  obtain ⟨l, hl, hxl⟩ := m.live (service c) _ (out_eq hg) ⟨rho, hv⟩ x v (cutAt rho s')
    ⟨hc, t, d, s, s', (cap_service c).symm ▸ ht, hx, hs, hh, rfl, hr⟩
  exact List.IsPrefix.subset hl hxl

/-- **Today's correctness follows from the new one.** -/
theorem today {txs : ∀ pub, (F pub).Object → List Tx} (h : Correct F (offer L K) txs) :
    AlwaysCorrect F txs K.params.α ∧ SleepyCorrect L K ∧ HealthyCorrect L K := by
  refine ⟨fun V _ _ E rho hv => always (h V E).1 hv ((h V E).2 rho hv), fun V _ _ E rho hv => ?_,
    fun V _ _ E rho hv => ?_⟩ <;> by_cases hc : Clean rho
  · refine Or.inl ⟨fun c g hf hg hs => ready_safe (h V E).1 hv hc hf hg (Or.inl ⟨hs, rfl⟩),
      fun c g hf hg i hs hl => tx_live (h V E).1 hv hc hg ⟨i, rfl, Or.inl ⟨hf, hs, hl, rfl⟩⟩, ?_⟩
    intro g hg T b₀ b₁ ho v h₁ t h₂ h₃ w h₄
    have key := (h V E).1.survive _ (out_eq hg) ⟨rho, hv⟩ v (cutAt rho T) w (cutAt rho t) _
      ⟨hc, by simp [hg], T, b₀, b₁, t, ho, rfl, h₁, h₂, h₃, rfl, h₄⟩ (List.prefix_refl _)
    cases ha : O.output .available with
    | none =>
      have : (system F E).out .available = none := by simp [system, cap, ha]
      rw [this] at key
      exact key
    | some a =>
      have e : (system F E).out .available = _ := out_eq (c := .available) ha
      rw [e] at key
      exact key
  · exact Or.inr (by unfold Clean at hc; tauto)
  · exact Or.inl ⟨fun c g hg i gst hh hl => tx_live (h V E).1 hv hc hg
        ⟨i, rfl, Or.inr ⟨gst, hh, rfl, hl⟩⟩,
      fun c g hf hg i gst hh hl => ready_safe (h V E).1 hv hc hf hg
        (Or.inr ⟨i, gst, hh, rfl, hl⟩)⟩
  · exact Or.inr (by unfold Clean at hc; tauto)

theorem out_some {c : Service} {o} (h : (system F E).out c = some o) :
    ∃ g, O.output (cap c) = some g ∧
      o = fun rho v i x => List.IsPrefix (α := Tx) x (rho.1.readIdx g v i) := by
  obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨g, hg, rfl⟩

/-- **The new correctness follows from today's.** -/
theorem from_today {txs : ∀ pub, (F pub).Object → List Tx} (hα : AlwaysCorrect F txs K.params.α)
    (hs : SleepyCorrect L K) (hh : HealthyCorrect L K) : Correct F (offer L K) txs := by
  intro V _ _ E
  have run := fun (rho : (system F E).Run) (hc : Clean rho.1) =>
    And.intro ((hs V E rho.1 rho.2).resolve_right (by unfold Clean at hc; tauto))
      ((hh V E rho.1 rho.2).resolve_right (by unfold Clean at hc; tauto))
  have safe : ∀ (rho : (system F E).Run) (c : Capability) g v i w j, c ≠ .final →
      O.output c = some g → BothSafe (offer L K) rho.1 c v i w j →
      Compatible (rho.1.readIdx g v i) (rho.1.readIdx g w j) ∧
        (v = w → i ≤ j → rho.1.readIdx g v i <+: rho.1.readIdx g w j) := by
    rintro rho c g v i w j hf hg ⟨hc, t, ht, ⟨hi, hi', h₁⟩, hj, hj', h₂⟩
    have key : (reads rho.1).ReadySafe (Consensus.delays rho.1 K.params.catchUp) g t := by
      rcases ht with ⟨ht, rfl⟩ | ⟨a, b, ht, rfl, hl⟩
      · exact (run rho hc).1.sleepySafe c g hf hg ht
      · exact (run rho hc).2.healedSafe c g hf hg a b ht hl
    refine ⟨key.1 v w i j ⟨hi, hi'⟩ ⟨hj, hj'⟩ h₁ h₂, ?_⟩
    rintro rfl hij
    exact key.2 v i j ⟨hi, hi'⟩ hij ⟨hj, hj'⟩ h₁ h₂
  have chain : ∀ {a b x y : List Tx}, Compatible a b → x <+: a → y <+: b →
      OneChain (P := Book) x y := fun h hx hy => h.elim
    (fun h => List.prefix_or_prefix_of_prefix (hx.trans h) hy)
    fun h => List.prefix_or_prefix_of_prefix hx (hy.trans h)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun rho hv => ?_⟩
  · intro c c' o o' hc ho ho' rho v i x hr hx
    obtain ⟨g, hg, rfl⟩ := out_some ho
    obtain ⟨g', hg', rfl⟩ := out_some ho'
    exact List.IsPrefix.trans hx ((hα V E rho.1 rho.2).nested _ _ g g'
      (by cases c <;> cases c' <;> simp_all [cap, Service.rank, Capability.rank]) hg hg' v i hr.1
      hr.2)
  · intro c o ho rho v i w j x y hr hx hy
    obtain ⟨g, hg, rfl⟩ := out_some ho
    cases c
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hr
      have h := ((hα V E rho.1 rho.2).finalAccountable g hg).resolve_right h₃
      by_cases h0 : 0 ≤ rho.1.cutTime i ∧ 0 ≤ rho.1.cutTime j
      · exact chain ((h v w i j ⟨h₁.1, h0.1⟩ ⟨h₂.1, h0.2⟩ h₁.2 h₂.2).resolve_right h₄) hx hy
      · exact absurd ⟨cutTime_nonneg rho.2 _, cutTime_nonneg rho.2 _⟩ h0
    · exact chain (safe rho _ g v i w j (by simp [cap]) hg hr).1 hx hy
    · exact chain (safe rho _ g v i w j (by simp [cap]) hg hr).1 hx hy
  · intro c o ho rho v i w j x hr hx
    obtain ⟨g, hg, rfl⟩ := out_some ho
    cases c
    · obtain ⟨rfl, hij, h₁, h₂⟩ := hr
      exact List.IsPrefix.trans hx ((hα V E rho.1 rho.2).finalMonotone g hg v i j
        ⟨h₁.1, cutTime_nonneg rho.2 _⟩ hij ⟨h₂.1, cutTime_nonneg rho.2 _⟩ h₁.2 h₂.2)
    · exact List.IsPrefix.trans hx ((safe rho _ g v i w j (by simp [cap]) hg hr.2.2).2 hr.1 hr.2.1)
    · exact List.IsPrefix.trans hx ((safe rho _ g v i w j (by simp [cap]) hg hr.2.2).2 hr.1 hr.2.1)
  · intro o ho rho v i w j x hr hx
    obtain ⟨g, hg, rfl⟩ := out_some ho
    obtain ⟨hc, _, T, b₀, b₁, t, h₁, rfl, h₂, h₃, h₄, rfl, h₅⟩ := hr
    have key := List.IsPrefix.trans hx ((run rho hc).1.persists g hg T b₀ b₁ h₁ v h₂ t h₃ h₄ w h₅)
    cases ha : O.output .available with
    | none =>
      have e : (system F E).out .available = none := by simp [system, cap, ha]
      rw [e]
      rw [ha] at key
      exact key
    | some a =>
      have e : (system F E).out .available = _ := out_eq (c := .available) ha
      rw [e]
      rw [ha] at key
      exact key
  · intro c o ho rho x v i hr
    obtain ⟨g, hg, rfl⟩ := out_some ho
    obtain ⟨hc, s, d, t, t', ⟨a, rfl, h⟩, h₁, h₂, h₃, rfl, h₄⟩ := hr
    refine ⟨_, List.prefix_refl _, ?_⟩
    rcases h with ⟨hf, h, hl, rfl⟩ | ⟨b, h, rfl, hl⟩
    · exact (run rho hc).1.sleepyLive _ g hf hg a h hl x t t' h₁ h₂ h₃ v h₄
    · exact (run rho hc).2.healthyLive _ g hg a b h hl x t t' h₁ h₂ h₃ v h₄
  · have h := hα V E rho hv
    refine ⟨fun c g hg v i hi => h.noRepeats c g hg v i hi.1 hi.2, ?_, fun v d hd =>
      (h.nonFraming v d hd).imp_left fun hs hc => hs ?_⟩
    · refine h.noneInvented.elim (fun h => Or.inl fun c g hg v i hi => h c g hg v i hi.1 hi.2)
        fun h => Or.inr (by unfold Clean; tauto)
    · obtain ⟨o, ⟨u, i, h1, h2, h4⟩, o', ⟨u', i', h1', h2', h4'⟩, h5⟩ := hc
      exact ⟨o, ⟨u, i, h1.1, h2, h1.2, h4⟩, o', ⟨u', i', h1'.1, h2', h1'.2, h4'⟩, h5⟩

/-- **The regimes occur** in the new sense if and only if they do in today's, for a protocol with a
stable output. Without one, today's statement asks for outages that nothing is claimed about. -/
theorem occurs_today (st : (O.output .stable).isSome) :
    Engine.Occurs (offer L K) V ↔ Consensus.Occurs L K (regimes L K) V := by
  refine ⟨fun h => ⟨h.sleepy, h.sleepyGrowth, h.fewAwake, h.healthy, h.healthyGrowth,
    fun Δ k hΔ => ?_, fun Δ k hΔ => ?_⟩, fun h => ⟨h.sleepy, h.sleepyGrowth, h.fewAwake, h.healthy,
      h.healthyGrowth, fun _ Δ k hΔ => ?_, fun _ Δ k hΔ => ?_⟩⟩
  · obtain ⟨E, rho, T, a, b, h1, h2, h3, h4, h5⟩ := h.outage st Δ k hΔ
    exact ⟨E, rho, T, a, b, h1, h2, h3, h4, h5⟩
  · obtain ⟨E, rho, T, a, b, u, κ, h1, ⟨h2, h3, h4⟩, h5⟩ := h.outageGrowth st Δ k hΔ
    exact ⟨E, rho, T, a, b, u, κ, h1, h2, h3, h4, h5⟩
  · obtain ⟨E, rho, T, a, b, h1, h2, h3, h4, h5⟩ := h.outage Δ k hΔ
    exact ⟨E, rho, T, a, b, h1, h2, h3, h4, h5⟩
  · obtain ⟨E, rho, T, a, b, u, κ, h1, h2, h3, h4, h5⟩ := h.outageGrowth Δ k hΔ
    exact ⟨E, rho, T, a, b, u, κ, h1, ⟨h2, h3, h4⟩, h5⟩

end Consensus.Layers.Modules.Slots
end

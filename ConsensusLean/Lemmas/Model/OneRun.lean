module
public import ConsensusLean.Milestones.Leaders
public import ConsensusLean.Spec.Occurs
public import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Adequate
import ConsensusLean.Lemmas.Model.SysLog

public section

/-! # One-run correctness and the system-level definition

`Spec/Correct` states the guarantees on single runs of the execution model; `CorrectProtocol`
(`Milestones/CorrectProtocol`) states them on an abstract system with a progress reader, on which
the protocol proofs work. For leaders that observe the family's own participation role
(`Leaders.Observes`), the system-level table gives the sleepy and the healthy guarantees on every
run (`SleepyCorrect.of_system`, `HealthyCorrect.of_system`), and each guarantee of `AlwaysRun` that
it covers on the runs without a forged signature. `Occurs` gives the system-level witnesses
(`realizable_of_occurs`). They give it back together with its two outage fields
(`OutagesOccur`, `occurs_of_realizable`), which ask for a late message and for a read. -/

namespace Consensus

open Model Blocks

variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V} {L : Leaders F} {K : Advert}

/-- The committee the leaders name is the one the protocol declares. -/
abbrev Model.Leaders.Observes (L : Leaders F) : Prop :=
  ∀ pub t, L.committee pub t = (F pub).participationRole t

/-- The system-level contract with the same numbers and leader patterns. -/
abbrev Advert.contract (K : Advert) : Contract ProgressReq :=
  ⟨K.Idx, K.idx_nonempty, K.params, fun c i => .recur (K.progress c i)⟩

/-- The observed committee is the selected population of the system's external data. -/
theorem selected_eq (hL : L.Observes) (rho : Run F E) :
    (sysExternal O F V).selected E (rho.key, rho.sel) = committee L rho := by
  funext t
  unfold committee
  rw [hL]
  rfl

theorem sleepy_iff (hL : L.Observes) (rho : Run F E) :
    (sysOf O F V).Sleepy (L.progress V).toExternal K.contract ⟨E, rho⟩ ↔ Sleepy L K rho := by
  unfold Sleepy
  rw [← selected_eq hL rho]
  exact and_congr (sysOf_delivers_iff rho _ _) Iff.rfl

theorem healthy_iff (hL : L.Observes) (rho : Run F E) (g : Time) :
    (sysOf O F V).Healthy (L.progress V).toExternal K.contract g ⟨E, rho⟩ ↔
      Healthy L K rho g := by
  unfold Healthy
  rw [← selected_eq hL rho]
  exact and_congr (sysOf_delivers_iff rho _ _)
    (and_congr Iff.rfl (and_congr (sysOf_slowWithin_iff rho _ _) Iff.rfl))

theorem outage_iff (hL : L.Observes) (rho : Run F E) (T b₀ b₁ : Time) :
    (sysOf O F V).Outage (L.progress V).toExternal K.contract T b₀ b₁ ⟨E, rho⟩ ↔
      Outage L K rho T b₀ b₁ := by
  unfold Outage
  rw [← selected_eq hL rho]
  exact and_congr Iff.rfl (and_congr
    (and_congr (sysOf_delivers_iff rho _ _) (sysOf_delivers_iff rho _ _)) Iff.rfl)

private theorem untag (rho : Run F E) (v : V) (i : Nat) :
    {o' | (⟨E, o'⟩ : (sysOf O F V).Obs) ∈ (sysOf O F V).view ⟨E, rho⟩ v i} = rho.ViewIdx v i := by
  ext o; constructor
  · rintro ⟨o', h, he⟩; cases he; exact h
  · intro h; exact ⟨o, h, rfl⟩

private theorem untag_evidence (rho : Run F E) (d : Time) :
    {o' | (⟨E, o'⟩ : (sysOf O F V).Obs) ∈ (sysOf O F V).honestEvidenceBy ⟨E, rho⟩ d} =
      evidenceBy rho d := by
  ext o; constructor
  · rintro ⟨v, i, h1, h2, h3, o', h, he⟩; cases he; exact ⟨v, i, h1, h2, h3, h⟩
  · rintro ⟨v, i, h1, h2, h3, h⟩; exact ⟨v, i, h1, h2, h3, o, h, rfl⟩

omit [DecidableEq V] in
private theorem slash_iff (rho : Run F E) {A B : Set (protoOf F E).Object} (e : A = B) (x : V) :
    rho.Slashable A x ↔ rho.Slashable B x := e ▸ Iff.rfl

private theorem convicted_eq (rho : Run F E) (u v : V) (i j : Nat) :
    convicted ((sysOf O F V).convicts ⟨E, rho⟩)
      ((sysOf O F V).view ⟨E, rho⟩ u i ∪ (sysOf O F V).view ⟨E, rho⟩ v j) =
    convicted rho.Slashable (rho.ViewIdx u i ∪ rho.ViewIdx v j) := by
  have e : {o' | (⟨E, o'⟩ : (sysOf O F V).Obs) ∈ (sysOf O F V).view ⟨E, rho⟩ u i ∪
      (sysOf O F V).view ⟨E, rho⟩ v j} = rho.ViewIdx u i ∪ rho.ViewIdx v j := by
    rw [← untag rho u i, ← untag rho v j]; rfl
  ext x; simp only [convicted, Finset.mem_filter]
  exact and_congr Iff.rfl (slash_iff rho e x)

private theorem nonfinal {cap : Capability} (h : cap ≠ .final) :
    cap = .available ∨ cap = .stable := by
  cases cap <;> simp_all

/-- Non-framing on one run, from the system-level row. -/
theorem nonFraming_of_system (hn : (sysOf O F V).HoldsAlways (sysOf O F V).NonFraming)
    (rho : Run F E) (hv : rho.ExecutionValid) (v : V) (d : Time) (hd : rho.point.HonestAt v d) :
    ¬ rho.Slashable (evidenceBy rho d) v :=
  fun hc => hn ⟨E, rho⟩ hv v d hd ((slash_iff rho (untag_evidence rho d) v).2 hc)

/-- Accountability on one run, from the system-level row. -/
theorem finalAccountable_of_system {α : ℚ} {g : O.Id}
    (ha : (sysOf O F V).Holds (fun _ => True) (fun r => (sysOf O F V).AccountablySafe r α g 0))
    (rho : Run F E) (hv : rho.ExecutionValid) : Accountable α rho g ∨ rho.HashCollision := by
  refine (ha ⟨E, rho⟩ hv trivial).imp_left fun ha u v i j a b c d => ?_
  exact (ha u v i j a b c d).imp_right fun hc => (convicted_eq rho u v i j) ▸ hc

/-- The sleepy guarantees on a run without a forgery or a collision, from the three system-level
rows. -/
theorem sleepyRun_of_rows (hL : L.Observes)
    (safe : ∀ cap g, (cap = .available ∨ cap = .stable) →
      (sysOf O F V).schema.output cap = some g →
      (sysOf O F V).Holds ((sysOf O F V).Sleepy (L.progress V).toExternal K.contract)
        (fun r => ((sysOf O F V).trace r).ReadySafe ((sysOf O F V).cDur K.contract r) g 0))
    (live : ∀ cap g, (cap = .available ∨ cap = .stable) →
      (sysOf O F V).schema.output cap = some g → ∀ i, (sysOf O F V).Holds
        (fun r => (sysOf O F V).Sleepy (L.progress V).toExternal K.contract r ∧
          (sysOf O F V).prog (L.progress V) K.contract cap i 0 ((sysOf O F V).pt r).horizon r)
        (fun r => ((sysOf O F V).trace r).TxLive ((sysOf O F V).cDur K.contract r) g 0
          ((sysOf O F V).lat K.contract cap i r)))
    (persists : ∀ g, (sysOf O F V).schema.output .stable = some g → ∀ T b₀ b₁,
      (sysOf O F V).Holds ((sysOf O F V).Outage (L.progress V).toExternal K.contract T b₀ b₁)
        (fun r => ((sysOf O F V).trace r).ProtectedReadyFrom ((sysOf O F V).cDur K.contract r) g
          (resilienceTarget (sysOf O F V).schema g) T ((sysOf O F V).recoveryAt K.contract b₁ r)))
    (rho : Run F E) (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision) :
    SleepyRun L K rho (Sleepy L K rho) (Outage L K rho) where
  sleepySafe cap g hf hg hS := (safe cap g (nonfinal hf) hg ⟨E, rho⟩ hv
    ((sleepy_iff hL rho).2 hS)).resolve_right hc
  sleepyLive cap g hf hg i hS hP := (live cap g (nonfinal hf) hg i ⟨E, rho⟩ hv
    ⟨(sleepy_iff hL rho).2 hS, hP⟩).resolve_right hc
  persists g hg T b₀ b₁ hO := (persists g hg T b₀ b₁ ⟨E, rho⟩ hv
    ((outage_iff hL rho _ _ _).2 hO)).resolve_right hc

/-- The healthy guarantees on a run without a forgery or a collision, from the system-level
table. -/
theorem healthyRun_of_behaviour (hL : L.Observes)
    (h : Behaviour (sysOf O F V) (L.progress V) K.contract) (rho : Run F E)
    (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision) :
    HealthyRun L K rho (Healthy L K rho) where
  healthyLive cap g hg i gst hH hP := (h.healthyLive cap g hg i gst ⟨E, rho⟩ hv
    ⟨(healthy_iff hL rho gst).2 hH, hP⟩).resolve_right hc
  healedSafe cap g hf hg i gst hH hP := (h.healedSafe cap g (nonfinal hf) hg i gst ⟨E, rho⟩ hv
    ⟨(healthy_iff hL rho gst).2 hH, hP⟩).resolve_right hc

/-- What holds on every run without a forgery or a collision holds on every run up to a forgery or a
collision. -/
theorem or_failure_of_valid {rho : Run F E} {P : Prop} (hs : rho.StructuralValid)
    (h : rho.ExecutionValid → ¬ rho.HashCollision → P) :
    P ∨ rho.Forgery ∨ rho.HashCollision := by
  by_cases hf : rho.Forgery
  · exact .inr (.inl hf)
  by_cases hc : rho.HashCollision
  · exact .inr (.inr hc)
  exact .inl (h ⟨hs, hf⟩ hc)

/-- The sleepy guarantees from system-level correctness on every finite validator type. -/
theorem SleepyCorrect.of_system (hL : L.Observes)
    (h : ∀ (V : Type) [Fintype V] [DecidableEq V],
      Behaviour (sysOf O F V) (L.progress V) K.contract) : SleepyCorrect L K :=
  fun V _ _ _ rho hs => or_failure_of_valid hs
    (sleepyRun_of_rows hL (h V).sleepySafe (h V).sleepyLive (h V).persists rho)

/-- The healthy guarantees from system-level correctness on every finite validator type. -/
theorem HealthyCorrect.of_system (hL : L.Observes)
    (h : ∀ (V : Type) [Fintype V] [DecidableEq V],
      Behaviour (sysOf O F V) (L.progress V) K.contract) : HealthyCorrect L K :=
  fun V _ _ _ rho hs => or_failure_of_valid hs (healthyRun_of_behaviour hL (h V) rho)

/-- The system's log is eager exactly when the run's is. -/
theorem sysOf_eagerFrom_iff (rho : Run F E) (g : Time) :
    ((sysOf O F V).log ⟨E, rho⟩).EagerFrom ((sysOf O F V).pt ⟨E, rho⟩) g ↔
      rho.log.EagerFrom rho.point g := by
  refine ⟨fun h => ⟨?_, ?_, h.txs⟩, sysOf_eagerFrom rho⟩
  · intro v o t hs hv w a ha hah hw haw
    exact (sysOf_recv_iff ⟨E, rho⟩ w o a).1
      (h.recv v ⟨E, o⟩ t ((sysOf_sent_iff ⟨E, rho⟩ v o t).2 hs) hv w a ha hah hw haw)
  · intro w o t hr
    exact h.quiet w ⟨E, o⟩ t ((sysOf_recv_iff ⟨E, rho⟩ w o t).2 hr)

omit [Fintype V] [DecidableEq V] in
/-- Growth activity contains an active liveness claim. -/
private theorem GrowthActive.txLiveActive {p : EnvPoint V} {c start D : Time}
    (h : GrowthActive c start D p) : p.TxLiveActive c start D := by
  obtain ⟨u, w, x, τ, t₁, κ, t', hne, h0, hτ, -, -, -, hH, hd, hu, ha, hx, ho, -, -, -, hw⟩ := h
  exact ⟨x, τ, t', u, w, h0, fun hf => hu.1 (p.faultyAt_mono hτ hf), ha, hx, hne.symm,
    fun s hs => hne.symm (ho w s hs), hd, hH, hw⟩

/-- The system `S` with the runs `W` as its valid runs. -/
abbrev System.withValid {V : Type} (S : System V) (W : S.Run → Prop) : System V :=
  { S with Valid := W }

/-- A progress reader does not look at which runs are valid. -/
abbrev Progress.withValid {V Prog : Type} {S : System V} (X : Progress S Prog) (W : S.Run → Prop) :
    Progress (S.withValid W) Prog :=
  ⟨⟨X.Ext, X.ext, X.Admits, X.selected⟩, X.holds, X.mono, X.shrink, X.submit_irrel⟩

/-- Witnesses among the runs `W` are witnesses among more runs. -/
theorem Realizable.of_withValid {Prog : Type} {S : System V} {X : Progress S Prog}
    {K : Contract Prog} {W : S.Run → Prop} (hW : ∀ r, W r → S.Valid r)
    (h : Realizable (S.withValid W) (X.withValid W) K) : Realizable S X K where
  sleepy cap i Δ h₁ := by
    obtain ⟨r, ⟨⟨hv, hc⟩, he⟩, hl⟩ := h.sleepy cap i Δ h₁
    exact ⟨r, ⟨⟨hW r hv, hc⟩, he⟩, hl⟩
  healthy cap i Δ g h₁ h₂ := by
    obtain ⟨r, ⟨⟨hv, hc⟩, he⟩, hl⟩ := h.healthy cap i Δ g h₁ h₂
    exact ⟨r, ⟨⟨hW r hv, hc⟩, he⟩, hl⟩
  sleepyStress cap hc ho k hk hθ := by
    obtain ⟨i, hi⟩ := h.sleepyStress cap hc ho k hk hθ
    refine ⟨i, fun Δ h₁ => ?_⟩
    obtain ⟨r, ⟨⟨hv, hc⟩, he⟩, hl⟩ := hi Δ h₁
    exact ⟨r, ⟨⟨hW r hv, hc⟩, he⟩, hl⟩
  outage Δ k h₁ := by
    obtain ⟨r, T, b₀, b₁, ⟨⟨hv, hc⟩, he⟩, hl⟩ := h.outage Δ k h₁
    exact ⟨r, T, b₀, b₁, ⟨⟨hW r hv, hc⟩, he⟩, hl⟩
  sleepyGrowth cap i Δ h₁ := by
    obtain ⟨r, hv, hl⟩ := h.sleepyGrowth cap i Δ h₁
    exact ⟨r, hW r hv, hl⟩
  healthyGrowth cap i Δ g h₁ h₂ := by
    obtain ⟨r, hv, hl⟩ := h.healthyGrowth cap i Δ g h₁ h₂
    exact ⟨r, hW r hv, hl⟩
  outageGrowth Δ k h₁ := by
    obtain ⟨r, T, b₀, b₁, u, κ, hv, hl⟩ := h.outageGrowth Δ k h₁
    exact ⟨r, T, b₀, b₁, u, κ, hW r hv, hl⟩

/-- The two outage fields of `Occurs`. The system-level witnesses do not give them: they ask neither
for a late message nor for a read. -/
structure OutagesOccur (L : Leaders F) (K : Advert) (R : Regimes F) (V : Type) [Fintype V]
    [DecidableEq V] : Prop where
  outage : ∀ (Δ : Time) (k : Nat), 1 < Δ →
    ∃ (E : Env V) (rho : Run F E) (T b₀ b₁ : Time) (u : V),
      CleanAt Δ rho ∧ StaticFaults rho.point ∧ R.outage rho T b₀ b₁ ∧ (k : Time) * Δ ≤ T ∧
      OutageActive (delays rho K.params.catchUp) (delays rho K.params.recovery) T b₀ b₁ rho.point ∧
      LateMessage rho b₀ b₁ ∧ ReadsSomething K rho T u
  outageGrowth : ∀ (Δ : Time) (k : Nat), 1 < Δ →
    ∃ (E : Env V) (rho : Run F E) (T b₀ b₁ : Time) (u : V) (κ : Time),
      CleanAt Δ rho ∧ R.outage rho T b₀ b₁ ∧ (k : Time) * Δ ≤ T ∧
      OutageActive (delays rho K.params.catchUp) (delays rho K.params.recovery) T b₀ b₁ rho.point ∧
      LateMessage rho b₀ b₁ ∧ ReadsSomething K rho T u ∧ T < κ ∧ u ∈ rho.point.faultyAt κ ∧
      ∃ w t, b₁ + delays rho K.params.recovery ≤ t ∧ κ ≤ t ∧ t ≤ rho.horizon ∧
        rho.point.Ready (delays rho K.params.catchUp) w t

/-- System-level witnesses among the runs `W`, with the outage fields, give the one-run ones for all
regimes `R` that contain the clean runs of `W` in the regimes of a fixed validator set. -/
theorem occurs_of_realizable_on (hL : L.Observes) {W : (sysOf O F V).Run → Prop}
    (hW : ∀ r, W r → r.2.ExecutionValid)
    (h : Realizable ((sysOf O F V).withValid W) ((L.progress V).withValid W) K.contract)
    {R : Regimes F}
    (healthy : ∀ {E : Env V} (rho : Run F E) g, W ⟨E, rho⟩ → ¬ rho.HashCollision →
      Healthy L K rho g → R.healthy rho g)
    (sleepy : ∀ {E : Env V} (rho : Run F E), W ⟨E, rho⟩ → ¬ rho.HashCollision →
      Sleepy L K rho → R.sleepy rho)
    (outages : OutagesOccur L K R V) : Occurs L K R V where
  sleepy cap i Δ h₁ := by
    obtain ⟨⟨E, rho⟩, ⟨⟨hv, hc, hst⟩, ha⟩, ⟨hs, hp, ht⟩⟩ := h.sleepy cap i Δ h₁
    exact ⟨E, rho, ⟨ha, (hW _ hv).toStructuralValid, (hW _ hv).unforged, hc⟩, hst,
      ⟨sleepy rho hv hc ((sleepy_iff hL rho).1 hs), hp⟩, ht⟩
  sleepyGrowth cap i Δ h₁ := by
    obtain ⟨⟨E, rho⟩, hv, hc, ha, ⟨hs, hp, -⟩, hg⟩ := h.sleepyGrowth cap i Δ h₁
    exact ⟨E, rho, ⟨ha, (hW _ hv).toStructuralValid, (hW _ hv).unforged, hc⟩,
      ⟨sleepy rho hv hc ((sleepy_iff hL rho).1 hs), hp⟩, hg⟩
  fewAwake cap hc ho k hk hθ := by
    obtain ⟨i, hi⟩ := h.sleepyStress cap (nonfinal hc) ho k hk hθ
    refine ⟨i, fun Δ h₁ => ?_⟩
    obtain ⟨⟨E, rho⟩, ⟨⟨hv, hx, hst⟩, ha⟩, ⟨hs, hp, ht⟩, hw⟩ := hi Δ h₁
    exact ⟨E, rho, ⟨ha, (hW _ hv).toStructuralValid, (hW _ hv).unforged, hx⟩, hst,
      ⟨sleepy rho hv hx ((sleepy_iff hL rho).1 hs), hp⟩, ht, hw⟩
  healthy cap i Δ g h₁ h₂ := by
    obtain ⟨⟨E, rho⟩, ⟨⟨hv, hc, hst⟩, ha⟩, ⟨he, hs, hp, ht⟩, hg⟩ :=
      h.healthy cap i Δ g h₁ h₂
    exact ⟨E, rho, ⟨ha, (hW _ hv).toStructuralValid, (hW _ hv).unforged, hc⟩, hst,
      ⟨(sysOf_eagerFrom_iff rho g).1 he,
        healthy rho g hv hc ((healthy_iff hL rho g).1 hs), hp⟩, ht, hg⟩
  healthyGrowth cap i Δ g h₁ h₂ := by
    obtain ⟨⟨E, rho⟩, hv, hc, ha, ⟨he, hs, hp, -⟩, hg⟩ :=
      h.healthyGrowth cap i Δ g h₁ h₂
    exact ⟨E, rho, ⟨ha, (hW _ hv).toStructuralValid, (hW _ hv).unforged, hc⟩,
      ⟨(sysOf_eagerFrom_iff rho g).1 he,
        healthy rho g hv hc ((healthy_iff hL rho g).1 hs), hp⟩, hg⟩
  outage := outages.outage
  outageGrowth := outages.outageGrowth

/-- The system-level witnesses give the one-run ones, except for the outage fields. -/
theorem occurs_of_realizable (hL : L.Observes)
    (h : Realizable (sysOf O F V) (L.progress V) K.contract)
    (outages : OutagesOccur L K (regimes L K) V) : Occurs L K (regimes L K) V :=
  occurs_of_realizable_on hL (W := (sysOf O F V).Valid) (fun _ h => h) h
    (fun _ _ _ _ h => h) (fun _ _ _ h => h) outages

/-- The one-run witnesses give the system-level ones: `Occurs` drops nothing. -/
theorem realizable_of_occurs (hL : L.Observes) (h : Occurs L K (regimes L K) V) :
    Realizable (sysOf O F V) (L.progress V) K.contract where
  sleepy cap i Δ h₁ := by
    obtain ⟨E, rho, ⟨ha, hs₀, hf, hc⟩, hst, ⟨hs, hp⟩, ht⟩ := h.sleepy cap i Δ h₁
    exact ⟨⟨E, rho⟩, ⟨⟨⟨hs₀, hf⟩, hc, hst⟩, ha⟩, (sleepy_iff hL rho).2 hs, hp, ht⟩
  sleepyGrowth cap i Δ h₁ := by
    obtain ⟨E, rho, ⟨ha, hs₀, hf, hc⟩, ⟨hs, hp⟩, hg⟩ := h.sleepyGrowth cap i Δ h₁
    exact ⟨⟨E, rho⟩, ⟨hs₀, hf⟩, hc, ha, ⟨(sleepy_iff hL rho).2 hs, hp, hg.txLiveActive⟩, hg⟩
  sleepyStress cap hc ho k hk hθ := by
    obtain ⟨i, hi⟩ := h.fewAwake cap (by rcases hc with rfl | rfl <;> decide) ho k hk hθ
    refine ⟨i, fun Δ h₁ => ?_⟩
    obtain ⟨E, rho, ⟨ha, hs₀, hf, hx⟩, hst, ⟨hs, hp⟩, ht, hw⟩ := hi Δ h₁
    exact ⟨⟨E, rho⟩, ⟨⟨⟨hs₀, hf⟩, hx, hst⟩, ha⟩, ⟨(sleepy_iff hL rho).2 hs, hp, ht⟩, hw⟩
  healthy cap i Δ g h₁ h₂ := by
    obtain ⟨E, rho, ⟨ha, hs₀, hf, hc⟩, hst, ⟨he, hs, hp⟩, ht, hg⟩ :=
      h.healthy cap i Δ g h₁ h₂
    exact ⟨⟨E, rho⟩, ⟨⟨⟨hs₀, hf⟩, hc, hst⟩, ha⟩,
      ⟨(sysOf_eagerFrom_iff rho g).2 he, (healthy_iff hL rho g).2 hs, hp, ht⟩, hg⟩
  healthyGrowth cap i Δ g h₁ h₂ := by
    obtain ⟨E, rho, ⟨ha, hs₀, hf, hc⟩, ⟨he, hs, hp⟩, hg⟩ :=
      h.healthyGrowth cap i Δ g h₁ h₂
    exact ⟨⟨E, rho⟩, ⟨hs₀, hf⟩, hc, ha,
      ⟨(sysOf_eagerFrom_iff rho g).2 he, (healthy_iff hL rho g).2 hs, hp, hg.txLiveActive⟩, hg⟩
  outage Δ k h₁ := by
    obtain ⟨E, rho, T, b₀, b₁, -, ⟨ha, hs₀, hf, hc⟩, hst, ho, hk, hact, -⟩ := h.outage Δ k h₁
    subst ha
    exact ⟨⟨E, rho⟩, T, b₀, b₁, ⟨⟨⟨hs₀, hf⟩, hc, hst⟩, rfl⟩, (outage_iff hL rho _ _ _).2 ho,
      hact, hk⟩
  outageGrowth Δ k h₁ := by
    obtain ⟨E, rho, T, b₀, b₁, u, κ, ⟨ha, hs₀, hf, hc⟩, ho, hk, hact, -, ⟨hu, -⟩, hκ, huf, w, t, h3,
      h5, h4, h6⟩ := h.outageGrowth Δ k h₁
    subst ha
    exact ⟨⟨E, rho⟩, T, b₀, b₁, u, κ, ⟨hs₀, hf⟩, hc, rfl, (outage_iff hL rho _ _ _).2 ho, hact, hk,
      hu, hκ, huf, w, t, h3, h4, h5, h6⟩

/-- A progress reader over the model's external data is the leaders' one if it reads each leader
pattern, and each bound on the validators not ready, as they do. -/
theorem Model.Leaders.progress_eq {h m s u}
    (hh : ∀ π c a b p x, h π c a b p x = (L.progress V).holds π c a b p x) :
    (⟨sysExternal O F V, h, m, s, u⟩ : Progress (sysOf O F V) ProgressReq) = L.progress V := by
  obtain rfl : h = (L.progress V).holds := by funext π c a b p x; exact hh π c a b p x
  rfl

end Consensus

end

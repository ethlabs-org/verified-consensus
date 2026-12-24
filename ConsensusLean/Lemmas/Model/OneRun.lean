module
public import ConsensusLean.Milestones.Leaders
public import ConsensusLean.Spec.Occurs
public import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Adequate
import ConsensusLean.Lemmas.Model.SysLog
import ConsensusLean.Lemmas.Problem.SleepyIn

public section

/-! # One-run correctness and the system-level definition

`Spec/Correct` states the guarantees on single runs of the execution model; `CorrectProtocol`
(`Milestones/CorrectProtocol`) states them on an abstract system with a progress reader, on which
the protocol proofs work. The system-level table gives the sleepy and the healthy guarantees on
every run (`SleepyCorrect.of_system`, `HealthyCorrect.of_system`), and each guarantee of
`AlwaysRun` that it covers on the runs without a forged signature. The witnesses agree in both
directions (`occurs_of_realizable`, `realizable_of_occurs`). -/

namespace Consensus

open Model Blocks

variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V} {L : Leaders F} {K : Advert}

/-- The system-level contract with the same numbers and leader patterns. -/
abbrev Advert.contract (K : Advert) : Contract ProgressReq :=
  ⟨K.Idx, K.idx_nonempty, K.params, fun c i => .recur (K.progress c i)⟩

/-- The observed committee is the selected population of the system's external data. -/
theorem selected_eq (rho : Run F E) :
    (sysExternal O F V).selected E (rho.key, rho.sel) = committee rho := by rfl

theorem Sleepy.of_system {rho : Run F E}
    (h : (sysOf O F V).Sleepy (sysExternal O F V) K.contract ⟨E, rho⟩) : Sleepy K rho := by
  unfold Sleepy
  rw [← selected_eq rho]
  exact ⟨(sysOf_delivers_iff rho _ _).1 h.1, h.2.1.sleepyIn,
    EnvPoint.sleepyIn_iff_committee.2 h.2.2⟩

theorem sleepy_iff [Nonempty V] (rho : Run F E) :
    (sysOf O F V).Sleepy (sysExternal O F V) K.contract ⟨E, rho⟩ ↔ Sleepy K rho := by
  refine ⟨Sleepy.of_system, fun h => ?_⟩
  unfold Sleepy at h
  rw [← selected_eq rho] at h
  exact ⟨(sysOf_delivers_iff rho _ _).2 h.1, EnvPoint.sleepyIn_univ_iff.1 h.2.1,
    EnvPoint.sleepyIn_iff_committee.1 h.2.2⟩

theorem healthy_iff (rho : Run F E) (g : Time) :
    (sysOf O F V).Healthy (sysExternal O F V) K.contract g ⟨E, rho⟩ ↔
      Healthy K rho g := by
  unfold Healthy
  rw [← selected_eq rho]
  exact and_congr (sysOf_delivers_iff rho _ _)
    (and_congr Iff.rfl (and_congr (sysOf_slowWithin_iff rho _ _) Iff.rfl))

theorem Outage.of_system {rho : Run F E} {T b₀ b₁ : Time}
    (h : (sysOf O F V).Outage (sysExternal O F V) K.contract T b₀ b₁ ⟨E, rho⟩) :
    Outage K rho T b₀ b₁ := by
  unfold Outage
  rw [← selected_eq rho]
  exact ⟨h.1, h.2.1.imp (sysOf_delivers_iff rho _ _).1 (sysOf_delivers_iff rho _ _).1,
    h.2.2.1.sleepyIn, fun δ h0 h1 => EnvPoint.sleepyIn_iff_committee.2 (h.2.2.2 δ h0 h1)⟩

theorem outage_iff [Nonempty V] (rho : Run F E) (T b₀ b₁ : Time) :
    (sysOf O F V).Outage (sysExternal O F V) K.contract T b₀ b₁ ⟨E, rho⟩ ↔
      Outage K rho T b₀ b₁ := by
  refine ⟨Outage.of_system, fun h => ?_⟩
  unfold Outage at h
  rw [← selected_eq rho] at h
  exact ⟨h.1, h.2.1.imp (sysOf_delivers_iff rho _ _).2 (sysOf_delivers_iff rho _ _).2,
    EnvPoint.sleepyIn_univ_iff_eta.1 h.2.2.1,
    fun δ h0 h1 => EnvPoint.sleepyIn_iff_committee.1 (h.2.2.2 δ h0 h1)⟩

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
theorem sleepyRun_of_rows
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
    SleepyRun L K rho (Sleepy K rho) (Outage K rho) := by
  rcases isEmpty_or_nonempty V with _ | _
  · exact ⟨fun _ _ _ _ _ => ⟨fun v => isEmptyElim v, fun v => isEmptyElim v⟩,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ v => isEmptyElim v, fun _ _ _ _ _ _ v => isEmptyElim v⟩
  exact {
    sleepySafe := fun cap g hf hg hS => (safe cap g (nonfinal hf) hg ⟨E, rho⟩ hv
      ((sleepy_iff rho).2 hS)).resolve_right hc
    sleepyLive := fun cap g hf hg i hS hP => (live cap g (nonfinal hf) hg i ⟨E, rho⟩ hv
      ⟨(sleepy_iff rho).2 hS, hP⟩).resolve_right hc
    persists := fun g hg T b₀ b₁ hO => (persists g hg T b₀ b₁ ⟨E, rho⟩ hv
      ((outage_iff rho _ _ _).2 hO)).resolve_right hc }

/-- The healthy guarantees on a run without a forgery or a collision, from the system-level
table. -/
theorem healthyRun_of_behaviour
    (h : Behaviour (sysOf O F V) (L.progress V) K.contract) (rho : Run F E)
    (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision) :
    HealthyRun L K rho (Healthy K rho) where
  healthyLive cap g hg i gst hH hP := (h.healthyLive cap g hg i gst ⟨E, rho⟩ hv
    ⟨(healthy_iff rho gst).2 hH, hP⟩).resolve_right hc
  healedSafe cap g hf hg i gst hH hP := (h.healedSafe cap g (nonfinal hf) hg i gst ⟨E, rho⟩ hv
    ⟨(healthy_iff rho gst).2 hH, hP⟩).resolve_right hc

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
theorem SleepyCorrect.of_system
    (h : ∀ (V : Type) [Fintype V] [DecidableEq V],
      Behaviour (sysOf O F V) (L.progress V) K.contract) : SleepyCorrect L K :=
  fun V _ _ _ rho hs => or_failure_of_valid hs
    (sleepyRun_of_rows (h V).sleepySafe (h V).sleepyLive (h V).persists rho)

/-- The healthy guarantees from system-level correctness on every finite validator type. -/
theorem HealthyCorrect.of_system
    (h : ∀ (V : Type) [Fintype V] [DecidableEq V],
      Behaviour (sysOf O F V) (L.progress V) K.contract) : HealthyCorrect L K :=
  fun V _ _ _ rho hs => or_failure_of_valid hs (healthyRun_of_behaviour (h V) rho)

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

/-- System-level witnesses among the runs `W` give the one-run ones for all regimes `R` that
contain the clean runs of `W` in the regimes of a fixed validator set. -/
theorem occurs_of_realizable_on {W : (sysOf O F V).Run → Prop}
    (hW : ∀ r, W r → r.2.ExecutionValid)
    (h : Realizable ((sysOf O F V).withValid W) ((L.progress V).withValid W) K.contract)
    {R : Regimes F}
    (healthy : ∀ {E : Env V} (rho : Run F E) g, W ⟨E, rho⟩ → ¬ rho.HashCollision →
      Healthy K rho g → R.healthy rho g)
    (sleepy : ∀ {E : Env V} (rho : Run F E), W ⟨E, rho⟩ → ¬ rho.HashCollision →
      Sleepy K rho → R.sleepy rho)
    (outage : ∀ {E : Env V} (rho : Run F E) T b₀ b₁, W ⟨E, rho⟩ → ¬ rho.HashCollision →
      Outage K rho T b₀ b₁ → R.outage rho T b₀ b₁) : Occurs L K R V where
  sleepy cap i Δ h₁ := by
    obtain ⟨⟨E, rho⟩, ⟨⟨hv, hc, hst⟩, ha⟩, ⟨hs, hp, ht⟩⟩ := h.sleepy cap i Δ h₁
    exact ⟨E, rho, ⟨ha, (hW _ hv).toStructuralValid, (hW _ hv).unforged, hc⟩, hst,
      ⟨sleepy rho hv hc (Sleepy.of_system hs), hp⟩, ht⟩
  sleepyGrowth cap i Δ h₁ := by
    obtain ⟨⟨E, rho⟩, hv, hc, ha, ⟨hs, hp, -⟩, hg⟩ := h.sleepyGrowth cap i Δ h₁
    exact ⟨E, rho, ⟨ha, (hW _ hv).toStructuralValid, (hW _ hv).unforged, hc⟩,
      ⟨sleepy rho hv hc (Sleepy.of_system hs), hp⟩, hg⟩
  fewAwake cap hc ho k hk hθ := by
    obtain ⟨i, hi⟩ := h.sleepyStress cap (nonfinal hc) ho k hk hθ
    refine ⟨i, fun Δ h₁ => ?_⟩
    obtain ⟨⟨E, rho⟩, ⟨⟨hv, hx, hst⟩, ha⟩, ⟨hs, hp, ht⟩, hw⟩ := hi Δ h₁
    exact ⟨E, rho, ⟨ha, (hW _ hv).toStructuralValid, (hW _ hv).unforged, hx⟩, hst,
      ⟨sleepy rho hv hx (Sleepy.of_system hs), hp⟩, ht, hw⟩
  healthy cap i Δ g h₁ h₂ := by
    obtain ⟨⟨E, rho⟩, ⟨⟨hv, hc, hst⟩, ha⟩, ⟨he, hs, hp, ht⟩, hg⟩ :=
      h.healthy cap i Δ g h₁ h₂
    exact ⟨E, rho, ⟨ha, (hW _ hv).toStructuralValid, (hW _ hv).unforged, hc⟩, hst,
      ⟨(sysOf_eagerFrom_iff rho g).1 he,
        healthy rho g hv hc ((healthy_iff rho g).1 hs), hp⟩, ht, hg⟩
  healthyGrowth cap i Δ g h₁ h₂ := by
    obtain ⟨⟨E, rho⟩, hv, hc, ha, ⟨he, hs, hp, -⟩, hg⟩ :=
      h.healthyGrowth cap i Δ g h₁ h₂
    exact ⟨E, rho, ⟨ha, (hW _ hv).toStructuralValid, (hW _ hv).unforged, hc⟩,
      ⟨(sysOf_eagerFrom_iff rho g).1 he,
        healthy rho g hv hc ((healthy_iff rho g).1 hs), hp⟩, hg⟩
  outage Δ k h₁ := by
    obtain ⟨⟨E, rho⟩, T, b₀, b₁, ⟨⟨hv, hc, hst⟩, ha⟩, ho, hact, hk⟩ := h.outage Δ k h₁
    subst ha
    exact ⟨E, rho, T, b₀, b₁, ⟨rfl, (hW _ hv).toStructuralValid, (hW _ hv).unforged, hc⟩, hst,
      outage rho T b₀ b₁ hv hc (Outage.of_system ho), hk, hact⟩
  outageGrowth Δ k h₁ := by
    obtain ⟨⟨E, rho⟩, T, b₀, b₁, u, κ, hv, hc, ha, ho, hact, hk, hu, hκ, huf, w, t, h3, h4, h5,
      h6⟩ := h.outageGrowth Δ k h₁
    subst ha
    exact ⟨E, rho, T, b₀, b₁, u, κ, ⟨rfl, (hW _ hv).toStructuralValid, (hW _ hv).unforged, hc⟩,
      outage rho T b₀ b₁ hv hc (Outage.of_system ho), hk, hact, hu, hκ, huf, w, t,
      h3, h5, h4, h6⟩

/-- The system-level witnesses give the one-run ones. -/
theorem occurs_of_realizable
    (h : Realizable (sysOf O F V) (L.progress V) K.contract) : Occurs L K (regimes K) V :=
  occurs_of_realizable_on (W := (sysOf O F V).Valid) (fun _ h => h) h
    (fun _ _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ _ _ _ h => h)

/-- The one-run witnesses give the system-level ones: `Occurs` drops nothing. -/
theorem realizable_of_occurs [Nonempty V] (h : Occurs L K (regimes K) V) :
    Realizable (sysOf O F V) (L.progress V) K.contract where
  sleepy cap i Δ h₁ := by
    obtain ⟨E, rho, ⟨ha, hs₀, hf, hc⟩, hst, ⟨hs, hp⟩, ht⟩ := h.sleepy cap i Δ h₁
    exact ⟨⟨E, rho⟩, ⟨⟨⟨hs₀, hf⟩, hc, hst⟩, ha⟩, (sleepy_iff rho).2 hs, hp, ht⟩
  sleepyGrowth cap i Δ h₁ := by
    obtain ⟨E, rho, ⟨ha, hs₀, hf, hc⟩, ⟨hs, hp⟩, hg⟩ := h.sleepyGrowth cap i Δ h₁
    exact ⟨⟨E, rho⟩, ⟨hs₀, hf⟩, hc, ha, ⟨(sleepy_iff rho).2 hs, hp, hg.txLiveActive⟩, hg⟩
  sleepyStress cap hc ho k hk hθ := by
    obtain ⟨i, hi⟩ := h.fewAwake cap (by rcases hc with rfl | rfl <;> decide) ho k hk hθ
    refine ⟨i, fun Δ h₁ => ?_⟩
    obtain ⟨E, rho, ⟨ha, hs₀, hf, hx⟩, hst, ⟨hs, hp⟩, ht, hw⟩ := hi Δ h₁
    exact ⟨⟨E, rho⟩, ⟨⟨⟨hs₀, hf⟩, hx, hst⟩, ha⟩, ⟨(sleepy_iff rho).2 hs, hp, ht⟩, hw⟩
  healthy cap i Δ g h₁ h₂ := by
    obtain ⟨E, rho, ⟨ha, hs₀, hf, hc⟩, hst, ⟨he, hs, hp⟩, ht, hg⟩ :=
      h.healthy cap i Δ g h₁ h₂
    exact ⟨⟨E, rho⟩, ⟨⟨⟨hs₀, hf⟩, hc, hst⟩, ha⟩,
      ⟨(sysOf_eagerFrom_iff rho g).2 he, (healthy_iff rho g).2 hs, hp, ht⟩, hg⟩
  healthyGrowth cap i Δ g h₁ h₂ := by
    obtain ⟨E, rho, ⟨ha, hs₀, hf, hc⟩, ⟨he, hs, hp⟩, hg⟩ :=
      h.healthyGrowth cap i Δ g h₁ h₂
    exact ⟨⟨E, rho⟩, ⟨hs₀, hf⟩, hc, ha,
      ⟨(sysOf_eagerFrom_iff rho g).2 he, (healthy_iff rho g).2 hs, hp, hg.txLiveActive⟩, hg⟩
  outage Δ k h₁ := by
    obtain ⟨E, rho, T, b₀, b₁, ⟨ha, hs₀, hf, hc⟩, hst, ho, hk, hact⟩ := h.outage Δ k h₁
    subst ha
    exact ⟨⟨E, rho⟩, T, b₀, b₁, ⟨⟨⟨hs₀, hf⟩, hc, hst⟩, rfl⟩, (outage_iff rho _ _ _).2 ho,
      hact, hk⟩
  outageGrowth Δ k h₁ := by
    obtain ⟨E, rho, T, b₀, b₁, u, κ, ⟨ha, hs₀, hf, hc⟩, ho, hk, hact, hu, hκ, huf, w, t, h3, h5, h4,
      h6⟩ := h.outageGrowth Δ k h₁
    subst ha
    exact ⟨⟨E, rho⟩, T, b₀, b₁, u, κ, ⟨hs₀, hf⟩, hc, rfl, (outage_iff rho _ _ _).2 ho, hact, hk,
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

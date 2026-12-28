module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.DeepQuarantine
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.PreparationReset
public import ConsensusLeanLayers.Slots.TodayRenewal
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockProvenance
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Requirements
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Attest
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Frontier.QueryCover
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SnapshotHeight
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.FinalResetPremises
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.HSSharedOfQuery
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.PreparationGap
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Queries.HealthyRunStock
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.LocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.SignGap
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.SignCalendar
import ConsensusLean.Lemmas.Model.OneRun
import ConsensusLean.Lemmas.Model.SysLog
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Groups
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.HealingCut
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

public section

/-! # A healthy run of today's Goldilocks is renewed in time: the proof

Today's library shows that the first honest vote above the old heights comes in time
(`reset_premises_of_proposal_gap_at`). It takes as old what a node had up to 3 slots after the start
of the healthy time. Here that must reach the end of slot `s₀`, so the start is put at slot
`s₀ - 2`. The leaders are those of the original healthy time: the heal point leaves room for the
delay. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots

open Consensus Model Shape Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation

/-! ## A run that is healthy from one time on is healthy from any later one -/

section Later
variable {V M : Type} {p : EnvPoint V} {L : CommLog V M} {g g' : Time}

theorem arrives_later {C : M → Prop} {D cut : Time} (hg : g ≤ g') (h : L.Arrives p C (fun a => max a g + D - 1) cut) :
    L.Arrives p C (fun a => max a g' + D - 1) cut := by
  intro v m t hs hv hC w a ht h1 h2 h3 h4
  have e : max (max a g') g = max a g' := max_eq_left (hg.trans (le_max_right _ _))
  have := h v m t hs hv hC w (max a g') (ht.trans (le_max_left _ _))
  simp only [e] at this
  exact this h1 h2 h3 fun u hu => h4 u ((le_max_left _ _).trans hu)

theorem psync_later (hg : g ≤ g') (h : L.PSync p g) : L.PSync p g' := by
  refine ⟨arrives_later hg h.msgs, fun u x τ h0 hu ha hx w a ht h1 h2 h3 h4 => ?_⟩
  have e : max (max a g') g = max a g' := max_eq_left (hg.trans (le_max_right _ _))
  have := h.txs u x τ h0 hu ha hx w (max a g') (ht.trans (le_max_left _ _))
  simp only [e] at this
  exact this h1 h2 h3 fun u hu => h4 u ((le_max_left _ _).trans hu)

theorem healthy_later {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {O : OutputSchema} {F : ProtocolFamily O} {K : Advert}
    {rho : Run F E} {g g' : Time} (hg : g ≤ g') (h : Healthy K rho g) : Healthy K rho g' :=
  have h0 : max g 0 ≤ max g' 0 := max_le_max_right 0 hg
  ⟨psync_later hg h.1, ⟨h.2.1.1, fun v t ht => h.2.1.2 v t (h0.trans ht)⟩, arrives_later hg h.2.2.1, fun t ht => h.2.2.2 t (h0.trans ht)⟩

end Later

/-! ## What a signature says about the locks of the signer -/

section Sign
variable {sp : Goldilocks.AC.ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Goldilocks.AC.Payload sp.n)} {ini : Fin sp.n → (goldilocksNode sp).State}

/-- The source of a signature, at the signer's state just before it signs. -/
theorem sign_source (hrun : Goldilocks.Growing.GoldilocksRun proposer dg H tr ini) (hnc : Compose.NoCollRun dg tr) {y : Fin sp.n} {i : Nat} {att : FG.Att sp.n}
    (hy : y ∈ H (tr.time i)) (hs : tr.SignAt y i att) :
    ∃ C, C ∈ (tr.state y i).fg.tree ∧ (∃ T ∈ (tr.state y i).fg.tree, T.root = att.T ∧ Today.height tr y i T = att.h ∧ (tr.state y i).fg.Anc T C) ∧
      Today.height tr y i C = att.h ∧
      ((∃ D, Today.Locked tr y i D ∧ (tr.state y i).fg.Anc C D) ∨ (tr.state y i).fg.Anc C (tr.state y i).fg.F) ∧
      ∃ j ell, tr.time j = tr.time i ∧ Goldilocks.AC.ToFGAt tr.projAC y j ell C ∧ (tr.state y j).fg = (tr.state y i).fg ∧
        (tr.state y j).ac.locks = (tr.state y i).ac.locks ∧ ell.frame = Node.frame (tr.state y i) := by
  obtain ⟨C, hc⟩ := hs
  obtain ⟨j, rfl, ell, hj, hcall, ht, hret, hfg⟩ := Compose.Growing.attest_source hrun hy hc
  have hyj : y ∈ H (tr.time j) := ht ▸ hy
  have hpc : tr.projAC.CallAt y j ell := Compose.projAC_callAt.2 hj
  have hfr : ell.frame = Node.frame (tr.state y j) := Compose.Growing.frame_of_projAC_at hrun hyj hpc
  have hfr' : ell.frame = Node.frame (tr.state y (j + 1)) := hfr.trans (congrArg Store.toFrame hfg.symm)
  have hto : Goldilocks.AC.ToFGAt tr.projAC y j ell C := ⟨hpc, hcall, by rw [Compose.Growing.projAC_state_at hrun hyj]; exact hret⟩
  -- the call that gives the source moves no lock
  have hlocks : (tr.state y j).ac.locks = (tr.state y (j + 1)).ac.locks := by
    have h := (hrun.cutLaw y j _ hj hyj).2.1
    rw [Goldilocks.Trace.state_succ_of_call _ hj]
    rw [hcall] at h
    have h := congrArg (fun x => x.1.locks) h
    exact (Goldilocks.AC.toFG_locks _ _).symm.trans h
  have hle : ∀ q < j + 1, tr.time q ≤ tr.time (j + 1) := fun q hq => hrun.time_mono hq.le
  have hin : ell.frame.tree ⊆ (tr.state y (j + 1)).fg.tree := by rw [hfr']; exact fun _ h => h.1
  have hC : C ∈ (tr.state y (j + 1)).fg.tree := hin (Goldilocks.AC.toFG_mem_frame hret)
  have hsigned := (hrun.cutLaw y (j + 1) _ hc hy).1
  obtain ⟨T, hT, hTr, hTC, -, -, hTh, hCa⟩ := ProtocolBlocks.entry_of_createAtt (Goldilocks.Growing.LocalRun.reachable_at hrun.toLocalRun (hrun.time_nonneg _) hle hy) hC hsigned
  refine ⟨C, hC, ⟨T, hT, hTr, hTh.trans hCa, hTC⟩, hCa, ?_, j, ell, ht, hto, hfg.symm, hlocks, hfr'⟩
  have hsrc := (Goldilocks.AC.toFG_source_below_lock_or_finalized (Compose.Growing.frameIn_at hrun hnc hyj hpc).1 hret).2
  rcases hsrc with ⟨D, hD, hCD⟩ | ⟨-, D, -, hD⟩
  · refine Or.inl ⟨D, ?_, hCD.mono hin⟩
    rw [hfr', hlocks, ht] at hD
    exact hD
  · refine Or.inr ?_
    have h := hD.2.1.mono hin
    rwa [show ell.frame.F = (tr.state y (j + 1)).fg.F by rw [hfr']; rfl] at h

end Sign

/-! ## The renewal -/

theorem todaySigns : TodaySigns := by
  intro V _ _ E S rho hn hv hnc y i att hy hs
  obtain ⟨C, -, ⟨T, hT, hTr, hTh, hTC⟩, -, hlock, -⟩ := sign_source (simTraceAt_goldilocksRun S rho hn hv) (noCollRun_simTraceAt S rho hn hv hnc) hy hs
  exact ⟨T, hT, hTr, hTh, hlock.imp (fun ⟨D, hD, hCD⟩ => ⟨D, hD, hTC.trans hCD⟩) fun h => hTC.trans h⟩

theorem todayRenews : TodayRenews := by
  intro V _ _ E S A rho hn X gst s₀ hq hv hnc L K ready heal start hh hled hhor hs1 hs2
  have : S.Stock := ⟨hq⟩
  have hk := S.two_le_k
  have hΔ : 0 < E.ΔAC := E.ΔAC_pos
  let sp := S.params (pubOf E) hn
  -- the later start of the healthy time
  have hready : ready = max gst 0 + 19 * E.ΔAC + 1 := by
    change max gst 0 + ((healthyCatchUp S A.healthy : Nat) : Time) * E.ΔAC + 1 = _
    rw [Obligations.healthyCatchUp_val]; rfl
  have hmax : 0 ≤ max gst 0 := le_max_right _ _
  obtain ⟨m, hm⟩ : ∃ m, m + 2 = s₀ := by
    refine ⟨s₀ - 2, Nat.sub_add_cancel ?_⟩
    by_contra h
    have h : (s₀ : Time) ≤ 1 := by exact_mod_cast (by omega : s₀ ≤ 1)
    have : start ≤ 4 * E.ΔAC * 1 := mul_le_mul_of_nonneg_left h (by linarith)
    linarith
  let g : Time := 4 * E.ΔAC * (m : Time)
  have hg0 : 0 ≤ g := by positivity
  have hgs : g = start - 8 * E.ΔAC := by
    change 4 * E.ΔAC * (m : Time) = 4 * E.ΔAC * (s₀ : Time) - _
    rw [← hm]; push_cast; ring
  have hheal : heal = max gst 0 + (19 + (healthyMargin S A.healthy X.1 : Time)) * E.ΔAC := by
    change max gst 0 + ((healthyHeal S A.healthy .available X.1 : Nat) : Time) * E.ΔAC = _
    rw [Obligations.healthyHeal_val, Obligations.healthyCatchUp_val]; push_cast; ring
  have hgst : gst ≤ g := by linarith [le_max_left gst 0]
  have hgb : Goldilocks.AC.gbar g = g := max_eq_left hg0
  have h' := healthy_later (g' := g) hgst hh
  have hβ : (Obligations.K S A.healthy).params.β ≤ 1 / 3 := (Obligations.meetsObligations_optimalFaultTolerance S A.healthy).β_eq.le
  let Q : Obligations.Growing.HealthyPreparationQueryAt S A.healthy V :=
    { run := ⟨E, rho⟩, hn := hn, cap := .available, nonfinal := .inl rfl, index := X, gst := g, bound := rho.horizon, valid := hv, noCollision := hnc
      bound_le := le_rfl
      healthy := .of_healthyOn (run := ⟨E, rho⟩) hβ hn hv le_rfl ((Model.sysOf_delivers_iff rho _ _).2 h'.1) h'.2.1
        ((Model.sysOf_slowWithin_iff rho _ _).2 h'.2.2.1) (by
          have com := h'.2.2.2
          rw [← selected_eq rho] at com
          exact com) }
  have hQr : Q.ready = g + 19 * E.ΔAC + 1 := by
    change max g 0 + ((healthyCatchUp S A.healthy : Nat) : Time) * E.ΔAC + 1 = _
    rw [Obligations.healthyCatchUp_val, max_eq_left hg0]; rfl
  -- the bound on the reset, in message delays
  have hδ : (6 : Time) ≤ (S.δt : Time) := by exact_mod_cast A.healthy.six_le_δt
  have hX : (1 : Time) ≤ ((X.1 : Nat) : Time) := by exact_mod_cast X.1.pos
  have hR : (Obligations.healthyResetCoeff S X.1 : Time) = 16 * (S.k : Time) + 32 * ((X.1 : Nat) : Time) + 16 * (S.δt : Time) + 40 := by
    rw [Obligations.healthyResetCoeff_val]; push_cast; ring
  have hM : (healthyMargin S A.healthy X.1 : Time) = 40 * (S.k : Time) + 44 * ((X.1 : Nat) : Time) + 28 * (S.δt : Time) + 56 + 5 * (A.signGap : Time) := by
    rw [Obligations.healthyMargin_val, Obligations.healthyDrainLen_val]; push_cast; ring
  have hB : Q.ready + ((Obligations.healthyResetCoeff S X.1 : Time) + 4 * (S.k : Time)) * E.ΔAC + 5 * (0 + (A.signGap : Time) * E.ΔAC) ≤
      start + (32 * (S.k : Time) + 40 * ((X.1 : Nat) : Time) + 24 * (S.δt : Time) + 5 * (A.signGap : Time) + 51) * E.ΔAC + 1 := by
    have : 0 ≤ (12 * (S.k : Time) + 8 * ((X.1 : Nat) : Time) + 8 * (S.δt : Time)) * E.ΔAC := by positivity
    rw [hQr, hR, hgs]; linarith
  have hfit : start + (32 * (S.k : Time) + 40 * ((X.1 : Nat) : Time) + 24 * (S.δt : Time) + 5 * (A.signGap : Time) + 51) * E.ΔAC + 1 ≤ heal := by
    have h1 : 0 ≤ (8 * (S.k : Time) + 4 * ((X.1 : Nat) : Time) + 4 * (S.δt : Time) - 28) * E.ΔAC := mul_nonneg (by linarith) hΔ.le
    rw [hheal, hM]
    linarith [Int.add_one_le_iff.2 hΔ]
  have hrun := simTraceAt_goldilocksRun S rho hn hv
  have hnc' : Compose.NoCollRun (digestOf S rho) (simTraceAt S rho hn) := Q.noCollision |> noCollRun_simTraceAt S rho hn Q.valid
  have hprog : (Sys (goldilocks S) V).prog (shapeProgress (goldilocks S) V) (Obligations.K S A.healthy) .available X ready heal ⟨E, rho⟩ := by
    have hp : (Sys (goldilocks S) V).prog ((shapeLeaders S).progress V) (Obligations.K S A.healthy) .available X ready heal ⟨E, rho⟩ := hled
    rwa [shapeLeaders_progress] at hp
  have htimeout : 6 * Q.params.Δ + (0 + (A.signGap : Time) * Q.params.Δ) +
      (Obligations.slowDur (Obligations.K S A.healthy) E + (A.releaseGap : Time) * Q.params.Δ) ≤ 4 * Q.params.Δ * (S.δt : Time) := by
    have hd : 6 * Q.params.Δ + _ ≤ 4 * Q.params.Δ * (A.fgSlots : Time) := Obligations.slowDur_delivery A.healthy E
    have hc : (4 : Time) * A.fgSlots + A.releaseGap + A.signGap ≤ 4 * S.δt := by exact_mod_cast A.healthy.fgSlots_releaseGap_signGap_le
    linarith [mul_le_mul_of_nonneg_right hc (show (0 : Time) ≤ Q.params.Δ from hΔ.le)]
  have hbound : Q.ready + ((Obligations.healthyResetCoeff S X.1 : Time) + 4 * (S.k : Time)) * E.ΔAC + 5 * (0 + (A.signGap : Time) * E.ΔAC) ≤ heal := hB.trans hfit
  obtain ⟨a, -, hab, hpr⟩ := Obligations.Growing.reset_premises_of_proposal_gap_at S A.healthy V Q (Obligations.Growing.healthy_query_hsSharedUpTo_at S A.healthy V Q) le_rfl
    (Goldilocks.Generic.voteLatency_zero_from hrun.toLocalRun) htimeout (simTraceAt_signCalendar S rho hn _) (Obligations.signGapAt_of_assumptions A.healthy _ _)
    (Obligations.signGap_δt A.healthy) (by
      have h1 : 0 ≤ (16 * (S.k : Time) + 12 * (S.δt : Time) + 12 * ((X.1 : Nat) : Time) - 9) * E.ΔAC := mul_nonneg (by linarith) hΔ.le
      change 5 * (0 : Time) + 1 + (5 * (A.signGap : Time) + 8) * E.ΔAC ≤ (16 * (S.k : Time) + 12 * (S.δt : Time) + 12 * ((X.1 : Nat) : Time) + 5 * (A.signGap : Time)) * E.ΔAC
      linarith [Int.add_one_le_iff.2 hΔ])
    (hbound.trans hhor)
    (fun s₁ N hs₁ hN c hc hcN => by
      -- the leaders of the original healthy time cover the whole search
      have hs₁ : Q.ready + 4 * E.ΔAC ≤ sp.ts s₁ := hs₁
      have hN : sp.ts N + 2 * E.ΔAC < Q.ready + ((Obligations.healthyResetCoeff S X.1 : Time) + 4 * (S.k : Time)) * E.ΔAC + 5 * (0 + (A.signGap : Time) * E.ΔAC) := hN
      obtain ⟨x, hxl, hxr, k, B, hx, hP, -, hPs⟩ := Obligations.Growing.healthy_preparation_gap_at S A.healthy V ⟨E, rho⟩ hn hv hnc (.inl rfl) hhor hprog (s₀ := s₁) (N := N)
        (by
          change max ready 0 + 4 * E.ΔAC ≤ sp.ts s₁
          rw [max_eq_left (by rw [hready]; positivity)]
          rw [hQr] at hs₁
          linarith) (by change sp.ts N ≤ heal; linarith) c hc hcN
      exact ⟨x, hxl, hxr, by rw [Q.params.slotTime_eq]; exact hx, k, B, hP, hPs⟩)
    fun _ _ hpT hT hd hTb => Obligations.Growing.healthy_query_cover_at Q hpT hT hd hTb
  have hab : a ≤ Q.ready + (Obligations.healthyResetCoeff S X.1 : Time) * E.ΔAC + 5 * (0 + (A.signGap : Time) * E.ΔAC) := hab
  -- the cut after which signatures are new
  have hslot : sp.slot (Goldilocks.AC.gbar g) = m := by
    rw [hgb]
    refine Goldilocks.AC.slot_of_mem sp m ?_ ?_
    · change 4 * E.ΔAC * ((m : Int) : Time) ≤ g; exact le_rfl
    · change g < 4 * E.ΔAC * (((m + 1 : Nat) : Int) : Time)
      push_cast
      change 4 * E.ΔAC * (m : Time) < _
      linarith
  have cut : ∀ {t}, sp.slot t ≤ s₀ → 0 ≤ t → t ≤ Goldilocks.Healing.cutZ sp.toParams g := by
    intro t ht h0
    rw [ProtocolBlocks.cutZ_eq, hslot]
    by_contra hlt
    have := (Goldilocks.AC.ts_le_iff_le_slot sp h0 _).1 (not_le.1 hlt).le
    omega
  -- the reset comes at most `k` slots after `a`
  obtain ⟨t, ⟨⟨y, i, att, hy, hsig, hatt, hti⟩, -⟩, hta, -⟩ := hpr.reset.reset
  have hta : t ≤ a + 4 * (S.k : Time) * E.ΔAC := hta
  have htb : t ≤ Q.ready + ((Obligations.healthyResetCoeff S X.1 : Time) + 4 * (S.k : Time)) * E.ΔAC + 5 * (0 + (A.signGap : Time) * E.ΔAC) := by linarith
  have hy' : y ∈ honestKeysAt S rho ((simTraceAt S rho hn).time i) := hrun.antitone (le_max_right _ _) hy
  refine ⟨Goldilocks.Healing.Growing.HZ (simTraceAt S rho hn) (honestKeysAt S rho) g, t, ⟨fun y i t h0 hy hle ht D hD => ?_, y, i, hy', hti, ?_⟩, htb.trans hbound,
    (htb.trans hB).trans_eq (by push_cast; rfl)⟩
  · obtain ⟨jZ, hZ, -⟩ := hpr.snapshot
    exact ((Goldilocks.Store.cache_invariants _ _ _ _ (Goldilocks.Growing.LocalRun.reachable_at hrun.toLocalRun h0 hle hy)).2.2.2.2.1 D hD).trans (Goldilocks.Healing.Growing.hmax_le_HZ hZ h0 (cut ht h0) hle hy)
  · obtain ⟨C, -, -, hCh, -, j, ell, ht, hto, hfg, hlocks, hfr⟩ := sign_source hrun hnc' hy' hsig
    -- no block this high is old enough to be a deep source yet
    have hquar : Goldilocks.Healing.Growing.ResetPremisesUpTo.InQuarantine sp g ((simTraceAt S rho hn).time j) := by
      intro D hD
      have hadm : 11 + (healthyMargin S A.healthy X.1 : Time) ≤ 4 * (D : Time) := by exact_mod_cast X.2 D hD
      have hadm := mul_le_mul_of_nonneg_right hadm hΔ.le
      have hcz := ProtocolBlocks.lt_cutZ (sp := sp) g
      rw [hgb] at hcz
      have hcz : g + 8 * E.ΔAC < Goldilocks.Healing.cutZ sp.toParams g := hcz
      rw [ht, hti]
      change t ≤ _ + 4 * (D : Time) * E.ΔAC
      rw [hQr, hR] at htb
      rw [hM] at hadm
      have h1 : 0 ≤ (12 * ((X.1 : Nat) : Time) + 12 * (S.δt : Time) - 9) * E.ΔAC := mul_nonneg (by linarith) hΔ.le
      have h2 : 0 ≤ (20 * (S.k : Time)) * E.ΔAC := by positivity
      linarith [Int.add_one_le_iff.2 hΔ]
    have hfast := Goldilocks.Healing.Growing.KernelProof.high_toFG_fast_at hrun hnc' (hpr.snapshot.imp fun _ h => h.1) (by rw [ht]; exact hy) hto
      (by rw [hfg]; exact (hatt.symm.trans hCh.symm).le) hquar
    refine ⟨C, ⟨?_, ?_⟩, ?_⟩
    · rw [← hfr]; exact hfast.1.1
    · obtain ⟨-, l, hl, hlb, -⟩ := hfast
      rw [hlocks, hfr, ht] at hl
      exact ⟨l, hl, hlb⟩
    · rw [hCh, hatt]; exact Nat.lt_succ_self _

end Consensus.Layers.Slots
end

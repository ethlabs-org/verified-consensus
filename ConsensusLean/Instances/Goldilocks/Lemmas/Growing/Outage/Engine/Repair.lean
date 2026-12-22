module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Engine.Premises
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.StockFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedAssembly
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Population
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Induction
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.StockGeometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.ReceiverService
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}
  {ini : Fin sp.n → (goldilocksNode sp).State}

/-- A confirmed read survives the outage for any quorum rule. At first acceptance,
`FaultyFail` gives an earlier honest signature for each cache and height crossing. -/
theorem outage_lock_protected
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    {T b₀ b₁ hor a z : Time} {A₀ W : Set (Fin sp.n)} {r : Nat}
    (hT0 : 0 ≤ T) (hlag : T + (4 * sp.k + 6) * sp.Δ ≤ b₀) (hsh : b₀ ≤ hor)
    (hcall : ∀ x k, tr.IsCall x k → tr.time k ≤ hor)
    (service : SleepyServiceBefore tr H sp.Δ b₀) (hpost : Generic.PostStopService tr H b₁)
    (hF : FaultyFail tr H hor) (hBK : ∀ b ≤ hor, CommitteeBoundsFrom tr H K 0 b)
    (hnum : sp.ts (coverLabel sp b₀) + 2 * sp.Δ ≤ b₀ ∧
      b₀ < sp.ts (coverLabel sp b₀ + 1 : Nat) + 2 * sp.Δ ∧
      b₁ - b₀ ≤ (4 * (sp.k : Time) - 5) * sp.Δ ∧ b₀ ≤ b₁ ∧
      b₁ ≤ sp.ts (coverLabel sp b₀ + sp.k : Nat) + sp.Δ ∧
      sp.ts (coverLabel sp b₀ : Nat) + sp.Δ < b₁ ∧
      ∀ t, t ≤ sp.ts (coverLabel sp b₀ + sp.k : Nat) + 6 * sp.Δ → t ≤ hor → t ≤ z)
    (hr : b₁ ≤ sp.ts r + sp.Δ ∧ ∀ s : Nat, b₁ ≤ sp.ts s + sp.Δ → r ≤ s)
    (ha0 : 0 ≤ a) (haj : a ≤ sp.ts ((coverLabel sp b₀ : Int) - sp.k))
    (hA₀ : A₀ ⊆ H z) (hW : W ⊆ H z) (hdisj : Disjoint A₀ W)
    (hawake : ∀ x ∈ A₀, ∀ u, a ≤ u → u ≤ z → tr.awake x u)
    (hclass : ∀ x u, a ≤ u → u ≤ z → x ∈ H z → tr.awake x u → x ∈ A₀ ∪ W)
    (hopp : ∀ m, coverLabel sp b₀ ≤ m → m ≤ coverLabel sp b₀ + sp.k → sp.ts m ≤ hor →
      (K.committee m ∩ ((H z)ᶜ ∪ W)).ncard < (K.committee m ∩ A₀).ncard)
    (hz : z ≤ hor)
    {x : Fin sp.n} {i : Nat} (hR : Generic.HonestReadPoint tr H hor x i T)
    {b c t : Time} (hc : Regimes.catchUp sp ≤ c) (hrec : b₁ + 9 * sp.Δ ≤ t)
    {y : Fin sp.n} {j : Nat} (hy : Generic.ReadyReadPoint tr H b c y j t)
    (hstrict : t < tr.time j) (hth : t ≤ hor) :
    Anc (tr.HonestBlocksAt H) (Regimes.readAfter tr x i T) (Regimes.readAfter tr y j t) := by
  classical
  have facts := SleepyKernel.historical_facts hrun hnc hF
  have hTs : T ≤ b₀ := by
    have := sp.toParams.hΔ
    have : (0 : Time) ≤ (4 * sp.k + 6) * sp.Δ := by positivity
    linarith
  have pre := fun u (hu : 0 ≤ u) (hub : u ≤ b₀) =>
    sleepy_invariant_at hrun hnc hKB hu (service.mono hub)
      (fun y k X Y hacc hk => hF y k X Y hacc (hk.trans (hub.trans hsh))) (hBK u (hub.trans hsh))
  have hpre := pre b₀ (hT0.trans hTs) le_rfl
  obtain ⟨ar⟩ := outage_arming_with facts.run facts.calendar facts.acRun facts.coherent hKB hlag
    hcall (fun u _ => SleepyKernel.stock_geometry hrun hnc u) service
    (by rw [min_eq_left hsh]; exact hpre) (pre T hT0 hTs) hBK haj
    (fun d hd => hnum.2.2.2.2.2.2 _ (by
      have := (AC.ts_le_iff sp).2 (show (coverLabel sp b₀ : Int) ≤
        (coverLabel sp b₀ + sp.k : Nat) by omega)
      linarith)) hz hA₀ hawake hclass (fun m h₁ h₂ hq _ => by
      rw [← hKB.hsize m]
      exact two_mul_opponents_lt_of_disjoint hA₀ hdisj (hopp m h₁ h₂ hq)) hR
  obtain ⟨D, hstop, hK, hP⟩ := outageLockPremisesWith_of_arming facts.run facts.calendar
    facts.eventLaws facts.acRun facts.coherent hKB hT0 hlag hcall facts.store facts.sources
    facts.cacheSigned
    (by
      intro v k u hu hub hk hv st B hB m hm hlt
      obtain ⟨E, hE, hEB, he, hT⟩ := facts.store.entry_at_height v k u hu hub hk hv B hB m hm hlt.le
      obtain ⟨Z, hZ, a, ha, hs, haT⟩ := SleepyKernel.left_rows hrun hnc hF hu hub hk hv
        E hE B hB hEB (he.trans_lt hlt)
      exact ⟨E, hE, hEB, he, hT, Z, hZ, a, ha, haT.trans hT, hs⟩)
    service hpre hpost hBK hnum hr ha0 haj hA₀ hW hdisj hawake hclass hopp ar
  exact outage_lock_protected_from_service_with D
    (by rw [hstop]; exact Simulation.receiverServiceAfterAt_of_postStop hrun hpost)
    hP hc (by rw [hstop]; exact hrec) hy hstrict hth
    (by rw [hK]; exact fun d hd => hBK d (hd.trans hth))

end Consensus.Goldilocks.Compose.Growing

end

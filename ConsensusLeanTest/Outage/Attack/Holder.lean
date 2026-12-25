module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.ReadPoint
import all ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Engine.Premises
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Population
import all ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Population
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedAssembly
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
import ConsensusLean.ProtocolBlocks.Lemmas.Outage.Population
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedInduction
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.StockFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.StockGeometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Induction
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.ReceiverService
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # In an outage a node that was ready before keeps voting for the stable block

The locks do this, not the votes that arrive. `holder_votes`: a node that is awake long before the
outage and until well after it votes, in every slot of the outage, for a block that extends what any
ready node read as confirmed at the arming time `T`. The premises are those of
`OutageReadPoint.protection`, without its later reader. -/

namespace Consensus.Goldilocks.Attack

open AC (ACParams)
open Compose Compose.Growing Generic

variable {sp : ACParams}

/-- What `holder_votes` says of a local supplier. -/
@[expose] def HolderVotes {sg : (goldilocksNode sp).Msg → Fin sp.n} {fgHold : Time}
    (C : ACCorrectLocal (goldilocksNode sp) sg fgHold) : Prop :=
  ∀ {cm : Time → Finset (Fin sp.n)} {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)} {H : Time → Set (Fin sp.n)}
    {tr : GoldilocksTrace sp} {p : EnvPoint (Fin sp.n)} {ΔF T b₀ b₁ : Time},
    C.run.Run cm proposer dg H tr → NoCollRun dg tr → RunPointBinding tr H p →
    0 ≤ T → T + C.outageLag ≤ b₀ → b₀ ≤ b₁ → b₁ ≤ b₀ + C.outageBudget → b₀ ≤ p.horizon →
    ACServiceBefore C tr H ΔF b₀ → PostStopService tr H b₁ →
    p.EtaSleepyOn C.θ C.outageEta (max C.catchUp (C.outageEta - 1)) C.look 0 p.horizon →
    (∀ δ, 0 ≤ δ → δ ≤ C.outageEta →
      p.CommitteeSleepyOn (fun t => cm (max 0 (t - δ))) C.θ C.outageEta
        (max C.catchUp (C.outageEta - 1)) C.committeeLook 0 p.horizon) →
    FaultyFail tr H p.horizon → ∀ {x : Fin sp.n} {i : Nat}, HonestReadPoint tr H p.horizon x i T →
    ∀ {v : Fin sp.n}, (∀ t, v ∈ H t ∧ (0 ≤ t → t ≤ p.horizon → p.env.awake v t = true)) →
    ∀ {k : Nat} {e : AC.Em sp (List (FG.Att sp.n))}, HVoteAt tr H v k e → b₀ ≤ tr.time k →
      tr.time k < b₁ → AC.VoteExtends (tr.HonestBlocksAt H) e.msg (Regimes.readAfter tr x i T)

theorem holder_votes {fgHold : Time}
    (C : ACCorrectLocal (goldilocksNode sp) (fun v => v.val) fgHold)
    {sign : Fin sp.n → Time → Bool} {G Rg : Nat} (hC : GoldilocksLocalData sp C sign G Rg) :
    HolderVotes C := by
  intro cm proposer dg H tr p ΔF T b₀ b₁ hrun hnc hb hT hlag hb01 hbud hsh hs hpost hp hK hF x i hR
    v hv' k e he hk hk1
  classical
  have hΔ := sp.toParams.hΔ
  obtain ⟨hcu, hη, hL, hbudg, hrecov⟩ := outage_durations_of_local hC
  rw [hL] at hlag
  rw [hbudg] at hbud
  obtain ⟨⟨ini, hgr⟩, hKB, hcall, service⟩ := outage_inputs_of_local hC hrun hnc hb hs
  have hθ : C.θ = 1 / 2 := hC.θ
  have hpos : 0 < sp.committeeSize := by
    have h := hrun
    rw [hC.healing.1.1] at h
    exact h.2.1
  have hTs : T ≤ b₀ := by
    have : (0 : Time) ≤ (4 * sp.k + 6) * sp.Δ := by positivity
    linarith
  have hhor : 0 ≤ p.horizon := (hT.trans hTs).trans hsh
  obtain ⟨hnum, ⟨ha0, haj, -⟩, hlook⟩ :=
    outage_window_numbers (hor := p.horizon) hT hlag hb01 hbud hhor
  rw [← hη] at hlook
  set j₀ := Compose.coverLabel sp b₀
  set a := outageWinStart sp b₀ p.horizon
  set z := outageWinEnd sp b₁ p.horizon
  set c := max C.catchUp (C.outageEta - 1)
  have hzh : z ≤ p.horizon := outageWinEnd_le_horizon sp b₁ p.horizon
  have hzdef : z = min (b₁ + (4 * sp.k + 6) * sp.Δ) p.horizon := outageWinEnd_eq sp b₁ _
  have hz0 : 0 ≤ z := by
    have : (0 : Time) ≤ (4 * sp.k + 6) * sp.Δ := by positivity
    rw [hzdef]
    exact le_min (by linarith) hhor
  have hBK := fun b (hb' : b ≤ p.horizon) => (outage_bounds_of_local hC hrun hb hp hK hb').2
  have hclass : ∀ x u, a ≤ u → u ≤ z → x ∈ H z → tr.awake x u →
      x ∈ outageHolders p c z ∪ outageOpponents p C.outageEta c z :=
    fun _ _ hau huz hx haw => outage_classify hb hlook hau huz hx haw
  have hawake : ∀ x ∈ outageHolders p c z, ∀ u, a ≤ u → u ≤ z → tr.awake x u :=
    fun _ hx _ hau huz => outage_holder_awake hb
      (le_trans (max_le_max le_rfl (by linarith [le_max_right C.catchUp (C.outageEta - 1)]))
        hlook) hx hau huz
  have hne : ∀ s : Nat, (cm (sp.ts s)).Nonempty := by
    intro s
    have hs : (cm (sp.ts s) : Set (Fin sp.n)).ncard = sp.committeeSize := by
      simpa only [dictOfTime, sp.slotTime_eq, AC.ACParams.ts] using hKB.hsize s
    exact Finset.card_pos.mp (by simpa using (hpos.trans_eq hs.symm))
  have hKθ : ∀ δ, 0 ≤ δ → δ ≤ C.outageEta →
      p.CommitteeSleepyOn (fun t => cm (max 0 (t - δ))) (1 / 2) C.outageEta c
        C.committeeLook 0 p.horizon := by
    simpa only [hθ] using hK
  have hcl : 0 ≤ C.committeeLook := by rw [hC.committeeLook]; positivity
  have hη0 : 0 < C.outageEta := by rw [hη]; positivity
  have hA₀ := outageHolders_subset (c := c) (z := z) hb
  have hdisj := outageHolders_disjoint (p := p) (η := C.outageEta) (c := c) (z := z)
  have hopp : ∀ m, j₀ ≤ m → m ≤ j₀ + sp.k → sp.ts m ≤ p.horizon →
      ((dictOfTime sp cm).committee m ∩ ((H z)ᶜ ∪ outageOpponents p C.outageEta c z)).ncard <
        ((dictOfTime sp cm).committee m ∩ outageHolders p c z).ncard := by
    intro m h₁ h₂ hq
    obtain ⟨hl, hu⟩ := outage_slot_in_lookBack hT hlag hb01 hbud hhor h₁ h₂ hq
    exact outage_opponents_lt_committee hb hη0 hcl hz0 hzh hKθ (hne m)
      (by rw [hη]; exact hl) hu
  have hr := outageRestoredLabel_spec hT hlag hb01 hbud
  have facts := SleepyKernel.historical_facts hgr hnc hF
  have pre := fun u (hu : 0 ≤ u) (hub : u ≤ b₀) =>
    sleepy_invariant_at hgr hnc hKB hu (service.mono hub)
      (fun y k X Y hacc hk => hF y k X Y hacc (hk.trans (hub.trans hsh))) (hBK u (hub.trans hsh))
  have hpre := pre b₀ (hT.trans hTs) le_rfl
  obtain ⟨ar⟩ := outage_arming_with facts.run facts.calendar facts.acRun facts.coherent hKB hlag
    hcall (fun u _ => SleepyKernel.stock_geometry hgr hnc u) service
    (by rw [min_eq_left hsh]; exact hpre) (pre T hT hTs) hBK haj
    (fun d hd => hnum.2.2.2.2.2.2 _ (by
      have := (AC.ts_le_iff sp).2 (show (coverLabel sp b₀ : Int) ≤
        (coverLabel sp b₀ + sp.k : Nat) by omega)
      linarith)) hzh hA₀ hawake hclass (fun m h₁ h₂ hq _ => by
      rw [← hKB.hsize m]
      exact two_mul_opponents_lt_of_disjoint hA₀ hdisj (hopp m h₁ h₂ hq)) hR
  have hkj : sp.k < j₀ := (Compose.armed_label_lt (σ := 0) hT hlag
    (by simp only [AC.ACParams.ts]; simpa using hT)).2
  let D : OutageLockPremisesWith _ _ p.horizon tr H proposer dg ini := {
    b₀ := b₀
    b₁ := b₁
    a := a
    z := z
    P := ar.origin
    σ := if ar.origin.root = sp.genesisRoot then 0 else ar.σ
    j₀ := j₀
    r := outageRestoredLabel sp b₁
    A₀ := outageHolders p c z
    W := outageOpponents p C.outageEta c z
    hrun := facts.run
    call_le_horizon := hcall
    K := dictOfTime sp cm
    facts := hKB
    hj₀ := ⟨hnum.1, hnum.2.1⟩
    hr := hr
    hσ := arming_label_lt ar hkj
    hrk := arming_restored_band hnum.2.2.2.2.1 hnum.2.2.2.2.2.1 hr
    hgap := hnum.2.2.1
    hb₀ := hnum.2.2.2.1
    hP := arming_origin_held ar hTs
    hpre := hpre
    hpreSvc := service
    hBK := fun b ⟨_, _, _, hc, hle⟩ => hBK b (hle.trans (hcall _ _ hc))
    hA₀ := hA₀
    hW := ⟨outageOpponents_subset hb, hdisj⟩
    hopponentsK := fun m h₁ h₂ ⟨_, _, _, hc, hle⟩ => hopp m h₁ h₂ (hle.trans (hcall _ _ hc))
    hawake := hclass
    hA₀awake := hawake
    hA₀join := arming_holders_join facts.run ha0 hA₀ hawake
    ha := arming_window_start hkj haj
    hzc := fun t ht ⟨_, _, _, hc, hle⟩ => hnum.2.2.2.2.2.2 t ht (hle.trans (hcall _ _ hc))
    lockPrev := fun x hx hg ⟨_, _, _, hc, hle⟩ => by
      obtain ⟨c, ℓ, hu, hb⟩ := ar.lockPrev x hx hg (hle.trans (hcall _ _ hc))
      exact ⟨c, ℓ, hu, prevBaseAt_iff.2 hb⟩
    lockCover := fun x hx hg ⟨_, _, _, hc, hle⟩ => by
      obtain ⟨c, ℓ, hu, hfirst, hcond⟩ := ar.lockCover x hx hg (hle.trans (hcall _ _ hc))
      exact ⟨c, ℓ, hu, hfirst, fun hF hVA hN => coverBaseAt_iff.2 (hcond hF hVA hN)⟩
    PG := fun w c m ℓ hw hu hrm x i e hve hes =>
      Simulation.outage_pool_delivery_with facts.run facts.acRun hpost w c m ℓ hw hu (hr.1.trans (by
        have := (AC.ts_le_iff sp).2 (show (outageRestoredLabel sp b₁ : Int) ≤ m by
          exact_mod_cast hrm)
        linarith)) x i e (hVoteAt_iff.1 hve).1 (hVoteAt_iff.1 hve).2 hes
    coherent := facts.coherent
    geometry := facts.store
    acRun := facts.acRun
    calendar := facts.calendar
    eventLaws := facts.eventLaws
    signingSources := facts.sources
    cacheSigned := facts.cacheSigned
    crossing := by
      intro v k u hu hub hk hv st B hB m hm hlt
      obtain ⟨E, hE, hEB, he, hT⟩ := facts.store.entry_at_height v k u hu hub hk hv B hB m hm hlt.le
      obtain ⟨Z, hZ, a, ha, hs, haT⟩ := SleepyKernel.left_rows hgr hnc hF hu hub hk hv
        E hE B hB hEB (he.trans_lt hlt)
      exact ⟨E, hE, hEB, he, hT, Z, hZ, a, ha, haT.trans hT, hs⟩ }
  have hS : ∀ y, ReceiverServiceAfterAt H (tr.HonestBlocksAt H) D.b₁ y tr.projAC :=
    Simulation.receiverServiceAfterAt_of_postStop hgr hpost
  have hv : v ∈ outageHolders p c z := ProtocolBlocks.mem_outageHolders.2
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, (hb.2.1 v z).1 (hv' z).1, fun t h0 hz =>
      (hv' t).2 ((le_max_left _ _).trans h0) (hz.trans hzh)⟩)
  have hslot : e.msg.slot ≤ j₀ + sp.k := by
    obtain ⟨hxi, ℓ, hc⟩ := hVoteAt_iff.mp he
    rw [(SleepyKernel.castAt_spec_at facts.run facts.acRun hxi hc).2.1]
    by_contra hlt
    have h1 := (AC.ts_le_iff_le_slot sp (hgr.time_nonneg k) (j₀ + sp.k + 1 : Nat)).2 (by omega)
    have h3 := AC.ts_succ (sp := sp) (j₀ + sp.k)
    have h4 := hnum.2.2.2.2.1
    linarith
  have hσ : D.σ < e.msg.slot := by
    refine lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) D.hσ) ?_
    obtain ⟨hxi, ℓ, hc⟩ := hVoteAt_iff.mp he
    rw [(SleepyKernel.castAt_spec_at facts.run facts.acRun hxi hc).2.1]
    exact_mod_cast (AC.ts_le_iff_le_slot sp (hgr.time_nonneg k) (j₀ : Int)).1 (by linarith [hnum.1])
  exact voteExtends_of_anc ((outage_lock_inv_with D hS (k + 1)).votes v k (Nat.lt_succ_self k) e he
    hσ hslot (Or.inr hv)) (ar.tip_eq ▸ ar.tip_anc)

end Consensus.Goldilocks.Attack
end

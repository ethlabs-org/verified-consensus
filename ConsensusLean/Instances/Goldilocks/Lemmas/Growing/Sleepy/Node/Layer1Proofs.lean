module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Layer1
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Provenance
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Regimes.Outputs
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.FrameGeometry
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Requirements
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Network.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Family.ServiceEquivalence
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Service.Inclusion
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Regimes
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Outage.RetainedCount

public section

/-! # The sleepy claims from the windows

`sleepy_read_safety_of_windows` and `sleepy_proposal_coverage_of_windows` read safety and proposal
coverage from `GoldilocksWindowPremises`, for any quorum rule. -/

namespace Consensus.Goldilocks.Generic.SleepyLayer1

open AC (ACParams)
open Compose.Growing

variable {sp : ACParams}
  {sign : Fin sp.n → Time → Bool} {G : Nat}


/-- The finite sleepy service at `Δ` from the generic AC service at the Goldilocks
retained-evidence `served`: the AC message service is fresh processing
(`messageServedBefore_iff_old`), and the AC relay is derived from the node relay with the run
(`sleepyServiceBefore_of_message_relay_at`). -/
theorem sleepyServiceBefore_of_acService {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)}
    {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)} {ini ΔF b}
    (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    {sg : (goldilocksNode sp).Msg → Fin sp.n}
    {fgHold : Time} {C : ACCorrectLocal (goldilocksNode sp) sg fgHold}
    (hserved : C.served = fun tr y j τ m => AC.FamilyFacts.MessageServedBefore tr.projAC y j τ m)
    (hs : ACServiceBefore C tr H ΔF b) : SleepyServiceBefore tr H sp.Δ b :=
  Obligations.Growing.sleepyServiceBefore_of_message_relay_at hrun
    (fun x i v hx hv h0 y j ℓ hy hj hb' hd => by
      have hsrc : tr.SendOrAdmitAt x i v := by
        obtain ⟨ℓ₀, hc, hm⟩ := hv
        refine ⟨ℓ₀, Compose.projAC_callAt.mp hc, ?_⟩
        rw [projAC_state_at hrun hx] at hm
        exact hm
      have h := hs.message x i v hx hsrc h0 y j ℓ hy (Compose.projAC_callAt.mp hj)
        (by rwa [Compose.projAC_deadline] at hb') (by rwa [Compose.projAC_deadline] at hd)
      rw [hserved] at h
      exact (AC.FamilyFacts.messageServedBefore_iff_old ..).mp h)
    (fun x i B hx hi h0 y j hy hj hb' hd hanc => hs.relay x i B hx hi h0 y j hy hj hb' hd hanc)

/-- The concrete bridge from the generic sleepy service: at the Goldilocks retained-evidence
service, `SleepyServicePrefix` gives the finite sleepy service
(`sleepyServiceBefore_of_acService`) at the prefix's own `ΔF`. -/
theorem sleepyServiceBefore_of_prefix {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)}
    {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)} {ini ΔF look b}
    (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    {sg : (goldilocksNode sp).Msg → Fin sp.n}
    {fgHold : Time} {C : ACCorrectLocal (goldilocksNode sp) sg fgHold}
    (hserved : C.served = fun tr y j τ m => AC.FamilyFacts.MessageServedBefore tr.projAC y j τ m)
    (h : SleepyServicePrefix C tr H ΔF look b) :
    0 ≤ b ∧ SleepyServiceBefore tr H ΔF b := by
  obtain ⟨hb, hs, -⟩ := h
  have service := sleepyServiceBefore_of_acService hrun hserved hs
  exact ⟨hb, hs.deltaF, service.message, service.acRelay, service.relay⟩

/-- **The retained count over any node's run**: a strict half of the ready validators against the
faults charged at `d` gives fewer faults at `d` than validators honest at `d` and awake and
joined at `t ≤ d`, from antitone honesty and a joining law at `t` (a validator honest at `t` and
awake through the catch-up window before `t` is awake and joined at `t`). -/
theorem retained_count_of_join {A : NodeAC sp.toParams} {tr : RunTrace A}
    {H : Time → Set (Fin sp.n)} (hanti : Antitone H)
    {p : EnvPoint (Fin sp.n)} (hbind : RunPointBinding tr H p)
    {c t d : Time} (htd : t ≤ d)
    (hjoin : ∀ y, y ∈ H t → (∀ u, max 0 (t - c - 1) ≤ u → u ≤ t → tr.awake y u) →
      tr.awake y t ∧ tr.JoinedAt y t)
    (S : Finset (Fin sp.n))
    (h : (1 / 2 : ℚ) * ((((p.retain d).readyAt c t ∩ S).card +
      (p.faultyAt d ∩ S).card : Nat) : ℚ) < ((p.retain d).readyAt c t ∩ S).card) :
    ((S : Set (Fin sp.n)) ∩ (H d)ᶜ).ncard <
      ((S : Set (Fin sp.n)) ∩ {y | y ∈ H d ∧ tr.awake y t ∧ tr.JoinedAt y t}).ncard := by
  exact Consensus.ProtocolBlocks.retained_count_of_join hanti hbind htd hjoin S h

/-- The sleepy catch-up covers joining: `catchUp ≤ c` gives `8Δ ≤ c + 1`. -/
theorem join_le_of_catchUp {c : Time} (hc : Regimes.catchUp sp ≤ c) : 8 * sp.Δ ≤ c + 1 := by
  dsimp only [Regimes.catchUp] at hc
  linarith [sp.toParams.hΔ]

theorem retained_count {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)}
    {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)} {ini}
    (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    {p : EnvPoint (Fin sp.n)} (hbind : RunPointBinding tr H p)
    {c t d : Time} (hc : Regimes.catchUp sp ≤ c) (ht : 0 ≤ t) (htd : t ≤ d)
    (S : Finset (Fin sp.n))
    (h : (1 / 2 : ℚ) * ((((p.retain d).readyAt c t ∩ S).card +
      (p.faultyAt d ∩ S).card : Nat) : ℚ) < ((p.retain d).readyAt c t ∩ S).card) :
    ((S : Set (Fin sp.n)) ∩ (H d)ᶜ).ncard <
      ((S : Set (Fin sp.n)) ∩ {y | y ∈ H d ∧ tr.awake y t ∧ tr.JoinedAt y t}).ncard := by
  exact retained_count_of_join hrun.antitone hbind htd
    (fun _ hy hw => Obligations.Growing.ready_implies_joined_at hrun.toLocalRun hy ht
      (join_le_of_catchUp hc) hw) S h

/-- The committee bounds of the window premises. Positivity and slot sizes are explicit. -/
private theorem committee_bounds_of_windows {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)}
    {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)} {ini}
    (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    {cm : Time → Finset (Fin sp.n)} (hpos : 0 < sp.committeeSize)
    (hsize : ∀ s, ((dictOfTime sp cm).committee s).ncard = sp.committeeSize)
    {p : EnvPoint (Fin sp.n)} {c committeeLook ΔF b : Time}
    (hw : GoldilocksWindowPremises tr H p cm c committeeLook ΔF b) :
    CommitteeBoundsFrom tr H (dictOfTime sp cm) 0 b := by
  classical
  obtain ⟨hbind, hbh, hc, hclook, hcm, -, -, hcommittee, -⟩ := goldilocksWindowPremises_iff.mp hw
  have hΔ := sp.toParams.hΔ
  have hslotNonempty : ∀ s : Nat, (cm (sp.ts s)).Nonempty := by
    intro s
    have hs : (cm (sp.ts s) : Set (Fin sp.n)).ncard = sp.committeeSize := by
      simpa only [dictOfTime, sp.slotTime_eq, AC.ACParams.ts] using hsize s
    exact Finset.card_pos.mp (by simpa using (hpos.trans_eq hs.symm))
  have hcommitteeCount : ∀ t d, (cm t).Nonempty →
      0 ≤ t → t ≤ d → d ≤ b → d ≤ t + committeeLook →
      ((cm t : Set (Fin sp.n)) ∩ (H d)ᶜ).ncard <
        ((cm t : Set (Fin sp.n)) ∩ {y | y ∈ H d ∧ tr.awake y t ∧ tr.JoinedAt y t}).ncard := by
    intro t d hne ht htd hdb hdl
    apply retained_count hrun hbind hc ht htd (cm t)
    exact hcommittee t d ht htd (le_min hdb (le_min hdl (hdb.trans hbh))) hne
  refine ⟨?_, ?_⟩
  · intro s d _ htd hdb h6
    have ht := ts_natCast_nonneg (sp := sp) s
    have hne : (cm (sp.ts s + sp.Δ)).Nonempty := by
      rw [hcm s]
      exact hslotNonempty s
    have h := hcommitteeCount (sp.ts s + sp.Δ) d hne
      (by linarith) htd hdb (by linarith)
    rw [hcm s] at h
    simp only [AC.FaultBoundK, dictOfTime, sp.slotTime_eq]
    apply h.trans_le
    apply Set.ncard_le_ncard (ht := Set.toFinite _)
    intro y hy
    exact ⟨hy.1, hy.2.1, (mem_awakeJoined_projAC hrun).mpr hy.2.2⟩
  · intro s d _ htd hdb h2
    have ht := ts_natCast_nonneg (sp := sp) s
    have h := hcommitteeCount (sp.ts s) d (hslotNonempty s) ht htd hdb (by linarith)
    simp only [dictOfTime, sp.slotTime_eq]
    exact AC.cs2_of_cs _ (fun _ hy => hy.1) h

private theorem ready_of_window {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
    {c t : Time} {y : Fin sp.n} (hc : Regimes.catchUp sp ≤ c)
    (hy : y ∈ H t)
    (hawake : ∀ u, max 0 (t - c - 1) ≤ u → u ≤ t → tr.awake y u) :
    Regimes.Growing.ReadyAt tr H (Regimes.catchUp sp) y t := by
  refine ⟨hy, fun u hu hut => hawake u ?_ hut⟩
  exact (max_le_max_left 0 (by linarith)).trans hu

/-- Proposal ancestry from the shared windows, with positivity explicit. -/
theorem sleepy_proposal_coverage_of_windows {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)}
    {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)} {ini}
    (hrun : Growing.GoldilocksRun proposer dg H tr ini) (hnc : Compose.NoCollRun dg tr)
    {cm : Time → Finset (Fin sp.n)} (hpos : 0 < sp.committeeSize)
    (hKB : CommitteeFacts tr H (dictOfTime sp cm))
    {p : EnvPoint (Fin sp.n)} {c committeeLook ΔF b hold margin : Time}
    (hw : GoldilocksWindowPremises tr H p cm c committeeLook ΔF b)
    (hhold : sp.Δ ≤ hold) (hmargin : 6 * sp.Δ ≤ margin)
    {B : AC.Blk sp.n (List (FG.Att sp.n))} {k y j t}
    (hP : ReadyProposal tr H c hold B k) (hkt : tr.time k + margin ≤ t)
    (hy : ReadyReadPoint tr H b c y j t) (hjt : t < tr.time j) :
    Anc (tr.HonestBlocksAt H) B (confirmedRead tr y j t) := by
  have hBK := committee_bounds_of_windows hrun hpos hKB.hsize hw
  obtain ⟨-, -, hc, -, -, hb, hsync, -, hF⟩ := goldilocksWindowPremises_iff.mp hw
  obtain ⟨hprop, hready, hhonest⟩ := hP
  have hp' : Regimes.Growing.ReadyProposalAt tr H (Regimes.catchUp sp)
      (tr.time k) (Regimes.Growing.hold sp) B := by
    refine ⟨B.proposer, k, ready_of_window hc hready.1 hready.2, ?_, hprop, rfl⟩
    have hh : tr.time k + Regimes.Growing.hold sp ≤ tr.time k + hold := by
      simpa only [Regimes.Growing.hold] using add_le_add_right hhold (tr.time k)
    exact hrun.antitone hh hhonest
  exact Regimes.Growing.include_sleepy_at hrun hnc hb hsync hF hp'
    (by linarith) hy.1.2.2.2 (ready_of_window hc hy.1.1 hy.2) ⟨hy.1.2.1.1, hjt⟩ hKB hBK

/-- Ready-read safety from the shared windows, with positivity explicit: agreement of two readers
and extension of one. -/
theorem sleepy_read_safety_of_windows {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)}
    {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)} {ini}
    (hrun : Growing.GoldilocksRun proposer dg H tr ini) (hnc : Compose.NoCollRun dg tr)
    {cm : Time → Finset (Fin sp.n)} (hpos : 0 < sp.committeeSize)
    (hKB : CommitteeFacts tr H (dictOfTime sp cm))
    {p : EnvPoint (Fin sp.n)} {c committeeLook ΔF b : Time}
    (hw : GoldilocksWindowPremises tr H p cm c committeeLook ΔF b) :
    (∀ y z i j t u, ReadyReadPoint tr H b c y i t → ReadyReadPoint tr H b c z j u →
      ReadBoundary tr y i → ReadBoundary tr z j →
      Compatible (tr.HonestBlocksAt H) (confirmedRead tr y i t) (confirmedRead tr z j u)) ∧
    (∀ y i j t u, ReadyReadPoint tr H b c y i t → ReadyReadPoint tr H b c y j u →
      ReadBoundary tr y i → ReadBoundary tr y j → i ≤ j → t ≤ u →
      Anc (tr.HonestBlocksAt H) (confirmedRead tr y i t) (confirmedRead tr y j u)) := by
  have hBK := committee_bounds_of_windows hrun hpos hKB.hsize hw
  obtain ⟨-, -, hc, -, -, hb, hsync, -, hF⟩ := goldilocksWindowPremises_iff.mp hw
  have hs := Regimes.Growing.sleepy_safe_at hrun hnc hb hsync hF hKB hBK
  exact ⟨fun y z i j t u hi hj hbi hbj => hs.agree y z i j t u hi.1.2.1 hj.1.2.1 hbi hbj
      hi.1.2.2.1 hi.1.2.2.2 hj.1.2.2.1 hj.1.2.2.2 (ready_of_window hc hi.1.1 hi.2)
      (ready_of_window hc hj.1.1 hj.2),
    fun y i j t u hi hj hbi hbj hij htu => hs.mono y i j t u hi.1.2.1 hj.1.2.1 hbi hbj hij htu
      hi.1.2.2.1 hj.1.2.2.2 (ready_of_window hc hi.1.1 hi.2) (ready_of_window hc hj.1.1 hj.2)⟩

end Consensus.Goldilocks.Generic.SleepyLayer1

end

module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.SelectedSourceCalls
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HeldStoreGeometry
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.SleepyLayer1
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.Effective
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Healing.Growing.Run
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ResetCoefficients
import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingRounds
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Relay
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.High
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Rows
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Projection.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Provenance
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Timing
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.Components
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SnapshotHeight
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Emission
import ConsensusLean.ProtocolBlocks.Lemmas.Growing.Compose.Retention
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Arith

public section

/-! # Held entries at selected source calls

Actual report frames and signing cuts identify held self-entries without stock FG reachability.
Source coverage and healing conclusions are derived separately.
-/

namespace Consensus.Goldilocks.Generic

variable {sp : AC.ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
  {horizon : Time} {law : OnBlockLaw sp.toParams (AC.Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  {ownOrigin : Fin sp.n → Nat → AC.Blk sp.n (List (FG.Att sp.n)) → Prop}

/-- A successful selected attestation names its actual held self-entry. -/
theorem selected_signed_entry_of_geometry
    (G : HeldStoreGeometry horizon tr H)
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {v : Fin sp.n} {q : Nat} {C : AC.Blk sp.n (List (FG.Att sp.n))}
    {att : FG.Att sp.n} (hv : v ∈ H (tr.time q)) (hqb : tr.time q ≤ horizon)
    (hc : tr.CallAt v q (.fg (.attest C (some att))))
    (hC : C ∈ (tr.state v q).fg.tree) :
    ∃ B ∈ (tr.state v q).fg.tree, B.root = att.T ∧ (tr.state v q).fg.Anc B C ∧
      ((tr.state v q).fg.σ B.root).h = att.h ∧
      ((tr.state v q).fg.σ B.root).Th = B.root := by
  obtain ⟨⟨B, hB, hBr, hBC, hBh, hBT⟩, _⟩ :=
    G.entry v q (tr.time q) (hrun.time_nonneg q) hqb
      (fun _ hk => hrun.time_mono hk.le) hv C hC
  obtain ⟨hh, hT⟩ := Healing.Store.createAtt_eq (hrun.cutLaw v q _ hc hv).1
  change att.h = ((tr.state v q).fg.σ ((tr.state v q).fg.σ C.root).Th).h at hh
  change att.T = ((tr.state v q).fg.σ ((tr.state v q).fg.σ C.root).Th).Th at hT
  rw [← hBr] at hh hT
  exact ⟨B, hB, (hT.trans (hBT.trans hBr.symm)).symm,
    hBC, hh.symm, hBT.trans hBr.symm⟩

/-- Actual report frames and shared geometry give source heldness. -/
theorem selected_report_held_of_geometry
    (G : HeldStoreGeometry horizon tr H) (S : SelectedSourceCalls tr H horizon)
    {y : Fin sp.n} {i : Nat} {C : AC.Blk sp.n (List (FG.Att sp.n))}
    (ht : 0 ≤ tr.time i) (htb : tr.time i ≤ horizon)
    (hle : ∀ q < i, tr.time q ≤ tr.time i) (hy : y ∈ H (tr.time i))
    (hR : ReportAt tr y i C) : C ∈ (tr.state y i).fg.tree := by
  obtain ⟨ell, hc, _, hr⟩ := hR
  have hfr := S.frame y i ell hy htb hc
  have hok : FrameOK ell.frame := hfr ▸ G.frameOK y i (tr.time i) ht htb hle hy
  have hm := (AC.toFG_source hok hr).1.1
  rw [hfr] at hm
  exact hm.1

/-- Signing provenance retains the preceding report's exact entry and root. -/
theorem selected_sign_from_report_of_geometry
    (G : HeldStoreGeometry horizon tr H) (S : SelectedSourceCalls tr H horizon)
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {v : Fin sp.n} {q : Nat} {C : AC.Blk sp.n (List (FG.Att sp.n))}
    {att : FG.Att sp.n} (hv : v ∈ H (tr.time q)) (hqb : tr.time q ≤ horizon)
    (hc : tr.CallAt v q (.fg (.attest C (some att)))) :
    ∃ i < q, ReportAt tr v i C ∧ tr.time i = tr.time q ∧
      ∃ B ∈ (tr.state v i).fg.tree, B.root = att.T ∧ (tr.state v i).fg.Anc B C ∧
        ((tr.state v i).fg.σ B.root).h = att.h ∧
        ((tr.state v i).fg.σ B.root).Th = B.root := by
  obtain ⟨i, rfl, hR, ht, hfg⟩ := S.source v q C att hv hqb hc
  have hvi : v ∈ H (tr.time i) := ht ▸ hv
  have hib : tr.time i ≤ horizon := ht ▸ hqb
  have hC := selected_report_held_of_geometry G S (hrun.time_nonneg i) hib
    (fun _ hk => hrun.time_mono hk.le) hvi hR
  obtain ⟨B, hB, hBr, hBC, hBh, hBT⟩ :=
    selected_signed_entry_of_geometry G hrun hv hqb hc (hfg ▸ hC)
  rw [hfg] at hB hBC hBh hBT
  exact ⟨i, Nat.lt_succ_self i, hR, ht, B, hB, hBr, hBC, hBh, hBT⟩

/-- AC projection state equality uses only the selected run's honest cut law. -/
theorem selected_ac_state_at
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {y : Fin sp.n} {i : Nat} {t : Time} (ht : 0 ≤ t)
    (hle : ∀ q < i, tr.time q ≤ t) (hy : y ∈ H t) :
    tr.projAC.state y i = (tr.state y i).ac := by
  have he := Compose.projAC_stateWith (hrun.upTo ht) hy i
  rw [RunTrace.upTo_projAC, Trace.upTo_state tr.projAC y hle,
    Trace.upTo_state tr y hle] at he
  exact he

/-- An actual selected AC call preserves the FG frame and exposes its post-record. -/
theorem selected_effective_record_after_ac_call_at
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j))
    {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y j ell)
    {O : AC.Blk sp.n (List (FG.Att sp.n))}
    (hO : Anc (tr.HonestBlocksAt H) O
      ((AC.lookup ell.frame (tr.projAC.post j).latestConfirmed).getD ell.frame.F)) :
    Anc (tr.HonestBlocksAt H) O
      ((AC.lookup (Node.frame (tr.state y (j + 1)))
        (tr.state y (j + 1)).ac.latestConfirmed).getD (tr.state y (j + 1)).fg.F) := by
  have hcall := Compose.projAC_callAt.mp hc
  have hlaw := hrun.cutLaw y j _ hcall hy
  have hframe : Node.frame (tr.state y (j + 1)) = ell.frame := by
    rw [tr.state_succ_of_call hcall, hlaw.1]
    exact congrArg Store.toFrame hlaw.2.2.1
  have hstate : tr.projAC.post j = (tr.state y (j + 1)).ac := by
    have h := selected_ac_state_at hrun (hrun.time_nonneg j)
      (i := j + 1) (fun k hk => hrun.time_mono (by omega)) hy
    rw [tr.projAC.state_succ_of_call hc] at h
    exact h
  change Anc (tr.HonestBlocksAt H) O
    ((AC.lookup (Node.frame (tr.state y (j + 1)))
      (tr.state y (j + 1)).ac.latestConfirmed).getD (Node.frame (tr.state y (j + 1))).F)
  rw [hframe, ← hstate]
  exact hO

/-- Actual selected AC calls supply guarded record writes over a bounded interval.
Only the AC local run is used; its native supplier need not supply FG reachability. -/
theorem selected_effective_record_interval_of_candidates_at
    (S : SelectedSourceCalls tr H horizon)
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {acIni : Fin sp.n → AC.ACState sp.n}
    (hac : Growing.ACLocalRun (goldilocksNode sp) H (tr.HonestBlocksAt H) tr.projAC acIni)
    {y : Fin sp.n} {i j : Nat} {t : Time}
    (ht : 0 ≤ t) (htb : t ≤ horizon) (hle : ∀ q < j, tr.time q ≤ t) (hy : y ∈ H t)
    {O : AC.Blk sp.n (List (FG.Att sp.n))}
    (hcandidates : ∀ q, i ≤ q → q < j → ∀ D s CV,
      AC.ResultAt tr.projAC y q s D CV ∨ AC.OptimisticLockAt tr.projAC y q s D CV →
      Compatible (tr.HonestBlocksAt H) O D)
    (hframes : ∀ q, i ≤ q → q < j →
      Compatible (tr.HonestBlocksAt H) (tr.state y (q + 1)).fg.F O) :
    Obligations.Growing.EffectiveRecordIntervalAt tr H y i j O := by
  refine ⟨fun q hiq hqj => Or.inl ?_⟩
  have hpre : ∀ k < q, tr.time k ≤ t := fun k hk => hle k (by omega)
  have hpost : ∀ k < q + 1, tr.time k ≤ t := fun k hk => hle k (by omega)
  have hq := hle q hqj
  have hyq := hrun.antitone hq hy
  refine ⟨(fun D => ∃ s CV, AC.ResultAt tr.projAC y q s D CV ∨
    AC.OptimisticLockAt tr.projAC y q s D CV), ?_,
    fun D ⟨s, CV, hD⟩ => hcandidates q hiq hqj D s CV hD, hframes q hiq hqj⟩
  have hst := selected_ac_state_at hrun ht hpre hy
  have hst' := selected_ac_state_at hrun ht hpost hy
  by_cases hcall : ∃ ell, tr.projAC.CallAt y q ell
  · obtain ⟨ell, hc⟩ := hcall
    have hc' : (tr.projAC.upTo t).CallAt y q ell :=
      (Trace.upTo_callAt _).mpr ⟨hq, hc⟩
    have hw := Compose.call_writes (hac.upTo ht) hy hc'
    rw [← (tr.projAC.upTo t).state_succ_of_call hc',
      Trace.upTo_state tr.projAC y hpre, Trace.upTo_state tr.projAC y hpost,
      hst, hst', S.frame y q ell hyq (hq.trans htb) (Compose.projAC_callAt.mp hc)] at hw
    refine hw.mono ?_
    rintro D ⟨s, CV, hD | hD⟩
    · exact ⟨s, CV, Or.inl ((AC.upTo_resultAt hrun.time_mono).mp hD).2⟩
    · exact ⟨s, CV, Or.inr ((AC.upTo_optimisticLockAt hrun.time_mono).mp hD).2⟩
  · apply Compose.Writes.of_eq
    rw [← hst, ← hst', tr.projAC.state_succ_of_not (fun ell hc => hcall ⟨ell, hc⟩)]

/-- Guarded writes and retained shared-store frames preserve an earlier effective record.
Only candidate and floor compatibility are required; no read or record conclusion is supplied. -/
theorem selected_effective_record_of_interval_at
    (G : HeldStoreGeometry horizon tr H) (hU : Coherent (tr.HonestBlocksAt H))
    {y : Fin sp.n} {i j : Nat} {t : Time}
    (ht : 0 ≤ t) (htb : t ≤ horizon) (hle : ∀ q < j, tr.time q ≤ t)
    (hy : y ∈ H t) (hij : i ≤ j)
    {O : AC.Blk sp.n (List (FG.Att sp.n))}
    (hint : Obligations.Growing.EffectiveRecordIntervalAt tr H y i j O)
    (hO : Anc (tr.HonestBlocksAt H) O ((AC.lookup (Node.frame (tr.state y i))
      (tr.state y i).ac.latestConfirmed).getD (tr.state y i).fg.F)) :
    Anc (tr.HonestBlocksAt H) O ((AC.lookup (Node.frame (tr.state y j))
      (tr.state y j).ac.latestConfirmed).getD (tr.state y j).fg.F) :=
  Obligations.Growing.effective_record_of_interval_atWith G hU ht htb hle hy hij hint hO

end Consensus.Goldilocks.Generic

end

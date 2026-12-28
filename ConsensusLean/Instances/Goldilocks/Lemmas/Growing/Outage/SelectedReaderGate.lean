module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedReader
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Gate
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.OutageGateSlot
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Engine.ArmingSteps
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.SelectedReadTiming
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Outage.GateSlot

public section

namespace Consensus.Goldilocks.Compose.Growing
open AC (ACParams Payload)

variable {sp : ACParams}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {horizon : Time}
  {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  (D : OutageLockPremisesWith law labels horizon tr H proposer dg ini)

include D

/-- A validator awake over a catch-up window before an honest time is joined then. -/
private theorem ready_joined {y : Fin sp.n} {t c : Time}
    (hy : y ∈ H t) (ht : 0 ≤ t) (hc : 8 * sp.Δ ≤ c + 1)
    (hw : ∀ u, max 0 (t - c - 1) ≤ u → u ≤ t → tr.awake y u) :
    tr.awake y t ∧ tr.JoinedAt y t := by
  refine Compose.ready_implies_joined_of_cuts D.hrun.time_mono
    (fun k hk hkt => D.hrun.sleep_of_restart y k (D.hrun.antitone hkt hy) hk) ?_ ht hc hw
  intro u hu hut hpub hawake
  obtain ⟨j, hg⟩ := D.hrun.tick_of_awake y u (D.hrun.antitone hut hy) hu hpub hawake
  obtain ⟨k, -, ℓ, hc, -, hk⟩ := Generic.selected_tick_ac_call D.calendar hg
  exact ⟨k, ⟨_, projAC_callAt.mp hc⟩, hk⟩

/-- The restored gate before a strict read, using the selected event calendar. -/
theorem outage_reader_gate_at_with {b c t : Time} (hc : Regimes.catchUp sp ≤ c)
    (hrec : D.b₁ + 9 * sp.Δ ≤ t) {y : Fin sp.n} {j : Nat}
    (hR : Consensus.Goldilocks.Generic.ReadyReadPoint tr H b c y j t)
    (hstrict : t < tr.time j) : Nonempty (OutageReaderGate tr H D.b₁ y j t) := by
  have hΔ := sp.toParams.hΔ
  have ht0 : 0 ≤ t := hR.1.2.2.1
  have hy : y ∈ H t := hR.1.1
  have hcu : Regimes.catchUp sp = 12 * sp.Δ - 1 := rfl
  rw [hcu] at hc
  have hb₁ : 0 ≤ D.b₁ := by linarith [D.hj₀.1, D.hb₀, ts_natCast_nonneg (sp := sp) D.j₀]
  obtain ⟨s, hrestored, hgate, hnext⟩ := ProtocolBlocks.outage_latest_gate sp hb₁ hrec
  obtain ⟨hslu, hle⟩ := ProtocolBlocks.outage_gate_restarts sp hgate hnext
  set u := sp.ts s + 6 * sp.Δ
  have hu0 : 0 ≤ u := by linarith [ts_natCast_nonneg (sp := sp) s]
  obtain ⟨hyuw, hJu⟩ := ready_joined D (D.hrun.antitone hgate hy) hu0
    (show 8 * sp.Δ ≤ 8 * sp.Δ - 1 + 1 by linarith) fun v h₁ h₂ =>
      hR.2 v ((max_le_max le_rfl (by linarith)).trans h₁) (h₂.trans hgate)
  obtain ⟨c₁, ℓ, hupd⟩ :=
    update_of_awake_joined_with D.hrun D.calendar D.acRun (D.hrun.antitone hgate hy) hyuw hJu
  have hcj : c₁ < j := lt_of_not_ge fun h => by
    linarith [D.hrun.time_mono h, show tr.time c₁ = u from hupd.2.2.1]
  obtain ⟨-, hJt⟩ := ready_joined D hy ht0 (by linarith) hR.2
  have hrestarts : ∀ k, tr.projAC.RestartAt y k → tr.time k ≤ t → tr.time k ≤ sp.ts s :=
    fun k hk hkt => ((Compose.projAC_joinedAt_iff D.hrun.time_nonneg y u).mp hJu k hk
      (((Compose.projAC_joinedAt_iff D.hrun.time_nonneg y t).mp hJt k hk hkt).trans
        hle)).trans_eq hslu
  exact ⟨⟨s, hrestored, hgate, hnext, c₁, ℓ, hupd, hcj, hrestarts, ⟨hR.1.2.1, hstrict⟩,
    Obligations.latestView_label_of_gate sp (tr.state y j).ac (Node.frame (tr.state y j))
      hgate hnext⟩⟩

end Consensus.Goldilocks.Compose.Growing

end

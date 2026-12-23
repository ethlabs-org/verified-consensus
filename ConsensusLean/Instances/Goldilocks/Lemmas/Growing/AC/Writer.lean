module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Relay
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.DeclaredVoteTransfer
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Writer
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Opponents
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Restarts
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Emission
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Pool
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Trivial

public section

/-! # Writer-pool transport between separately honest nodes -/

namespace Consensus.Goldilocks.AC.Growing

variable {FGP : Type} {sp : ACParams}
  {tr : GTrace sp FGP} {H : Time → Set (Fin sp.n)}
  {U : Set (Blk sp.n FGP)} {proposer : Nat → Fin sp.n}
  {ini : Fin sp.n → ACState sp.n}

theorem writer_pool (hrun : ACRun proposer tr H U ini) {X : Fin sp.n} {i₀ s : Nat}
    (hX : X ∈ H (tr.time i₀)) {ℓX : ACLabel (goldilocksAC sp FGP)}
    (hupd : UpdateAt tr X i₀ s ℓX) {y : Fin sp.n} {i : Nat}
    (hy : y ∈ H (tr.time i)) {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP}
    (hc : CastAt tr y i ℓ e) (hs : e.msg.slot = s + 1)
    (hsync : SyncACAt (goldilocksAC sp FGP) H U (sp.ts s) (tr.time i) tr)
    {k : Nat} (hk : k ≤ i) :
    ∀ v ∈ (tr.state y (k + 1)).pool s, v ∈ (tr.state X i₀).pool s ∨
      v.val ∈ equivocators {w | w ∈ (tr.state X i₀).pool s} := by
  have hr := hrun.localRun
  have hm := hr.time_mono
  have hry := hrun.upTo (hr.time_nonneg i)
  have hrX := hrun.upTo (hr.time_nonneg i₀)
  have hc' := upTo_castAt.mpr ⟨le_rfl, hc⟩
  have hup' := (upTo_updateAt hm).mpr ⟨le_rfl, hupd⟩
  have hΔ := sp.toParams.hΔ
  obtain ⟨_, hys, hyj, _⟩ := castAt_spec hry.localRun hy hc'
  have hsi : sp.slot (tr.time i) = s + 1 := hys.symm.trans hs
  have hrsX : ∀ j ≤ i₀, tr.RestartAt X j → tr.time j ≤ sp.ts s := fun j hj hjr =>
    Compose.update_restarts hrX.localRun hX hup' j hj
      ((ACTrace.upTo_restartAt (A := goldilocksAC sp FGP)).mpr ⟨hm hj, hjr⟩)
  intro v hv
  rw [← Trace.upTo_state tr y (d := tr.time i) fun j hj => hm ((Nat.le_of_lt_succ hj).trans hk)]
    at hv
  have hvs := state_pool_slot sp hry.localRun hrun.vstart hy (k + 1) s v hv
  obtain ⟨j, -, hsend, -, hsl⟩ :=
    pool_origin_sent hry.localRun hrun.vstart hy (k + 1) v (hvs ▸ hv)
  obtain ⟨hjt, hsend⟩ := (ACTrace.upTo_sendOrAdmit hm).mp hsend
  have hsk : sp.ts s ≤ tr.time j :=
    (ts_le_iff_le_slot sp (hr.time_nonneg j) s).mpr (by rw [← hvs]; exact_mod_cast hsl)
  have hti : tr.time i ≤ sp.ts s + 5 * sp.Δ := by
    have h : tr.time i ≤ sp.ts (sp.slot (tr.time i)) + sp.Δ :=
      vote_time_le hry.localRun hy ⟨ℓ, hc'⟩
    rw [hsi, ts_succ] at h
    linarith
  have h := sync_forward hr hsync (hr.antitone hjt hy) hsend hsk hjt hX hupd.1
    (fun j' hj' hrj' => (hrsX j' hj' hrj').trans hsk) (by rw [hupd.2.2.1]; linarith)
    (hvs ▸ slot_window_of_forward (hr.time_nonneg j) hsk hjt hti)
  rwa [hvs] at h

theorem writer_merged (hrun : ACRun proposer tr H U ini) {X : Fin sp.n} {i₀ s : Nat}
    (hX : X ∈ H (tr.time i₀)) {ℓX : ACLabel (goldilocksAC sp FGP)}
    (hupd : UpdateAt tr X i₀ s ℓX) {y : Fin sp.n} {i : Nat}
    (hy : y ∈ H (tr.time i)) {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP}
    (hc : CastAt tr y i ℓ e) (hs : e.msg.slot = s + 1)
    (hsync : SyncACAt (goldilocksAC sp FGP) H U (sp.ts s) (tr.time i) tr) :
    ∀ v ∈ (mergedVoteView sp e.readPoint ℓ.frame (s + 1)).votes, v.slot = s →
      v ∈ (tr.state X i₀).pool s ∨ v.val ∈ equivocators {w | w ∈ (tr.state X i₀).pool s} := by
  have hr := hrun.localRun
  have hm := hr.time_mono
  have hry := hrun.upTo (hr.time_nonneg i)
  have hc' := upTo_castAt.mpr ⟨le_rfl, hc⟩
  intro v hv hvs
  apply merged_declared_at_writer _ hvs hv
  intro w hw
  have hp := (readPoint_pool hry.localRun hy hc' hw).1
  rw [Trace.upTo_state tr y fun j hj => hm (Nat.le_of_lt_succ hj)] at hp
  exact writer_pool hrun hX hupd hy hc hs hsync le_rfl w hp

end Consensus.Goldilocks.AC.Growing

end

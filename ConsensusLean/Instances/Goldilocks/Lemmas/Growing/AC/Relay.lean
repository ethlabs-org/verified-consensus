module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Deadline
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Votes relayed while their writer is honest

The release carries its own honesty witness. A subsequent compromise does not cancel service.
-/

namespace Consensus.Goldilocks.AC.Growing

variable {FGP : Type} {sp : ACParams}
  {tr : GTrace sp FGP} {H : Time → Set (Fin sp.n)}
  {U : Set (Blk sp.n FGP)} {proposer : Nat → Fin sp.n}

private theorem deadline_eq {y : Fin sp.n} {c : Nat} {τ : Time}
    (h : ∀ k ≤ c, tr.RestartAt y k → tr.time k ≤ τ) : tr.deadline y c τ = τ + sp.Δ := by
  unfold ACTrace.deadline
  rcases hw : tr.lastWake y c with _ | w
  · rfl
  · obtain ⟨k, hk, hrk, rfl⟩ := ACTrace.lastWake_eq_coe hw
    simp [Option.elim, max_eq_left (h k hk hrk)]

/-- Forwarding uses the source's honesty at release and the recipient's at its reading cut. -/
theorem sync_window_before_forward
    {ini} (hr : Goldilocks.Growing.ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    {a b : Time} (hsvc : ServiceWindowBefore H U a b tr)
    {y X : Fin sp.n} {k : Nat} {v : Vote sp.n} (hy : y ∈ H (tr.time k))
    (hsend : tr.SendOrAdmit y k v) (ha : a ≤ tr.time k) (hb : tr.time k + sp.Δ ≤ b)
    {i : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)} (hX : X ∈ H (tr.time i))
    (hc : tr.CallAt X i ℓ)
    (hrs : ∀ k' ≤ i, tr.RestartAt X k' → tr.time k' ≤ tr.time k)
    (hdl : tr.time k + sp.Δ ≤ tr.time i)
    (hslot : ∀ t, tr.time k ≤ t → t < tr.time k + sp.Δ →
      (sp.slot t : Int) - 1 ≤ v.slot ∧ v.slot ≤ sp.slot t) :
    v ∈ (tr.state X i).pool v.slot ∨
      v.val ∈ equivocators {w | w ∈ (tr.state X i).pool v.slot} := by
  have hm := hr.time_mono
  have hd : tr.deadline X i (tr.time k) = tr.time k + sp.Δ := deadline_eq hrs
  have hp := hsvc.message y k v hy hsend ha X i ℓ hX hc
    (by rw [hd]; exact hb) (by rw [hd]; exact hdl)
  have hp' := (upTo_messageServedBefore hm (d := tr.time i) le_rfl).mpr hp
  have hs : (tr.upTo (tr.time i)).state X i = tr.state X i :=
    Trace.upTo_state tr X fun _ hk => hm hk.le
  have h := held_of_deadline_service (hr.upTo (hr.time_nonneg i)) hX
    (fun j hj hjr => hrs j hj ((ACTrace.upTo_restartAt
      (A := goldilocksAC sp FGP)).mp hjr).2) hdl hslot hp'
  simpa only [hs] using h

theorem sync_forward {ini}
    (hr : Goldilocks.Growing.ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    {a b : Time} (hsync : SyncACAt (goldilocksAC sp FGP) H U a b tr)
    {y X : Fin sp.n} {k : Nat} {v : Vote sp.n} (hy : y ∈ H (tr.time k))
    (hsend : tr.SendOrAdmit y k v) (ha : a ≤ tr.time k) (hb : tr.time k ≤ b)
    {i : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)} (hX : X ∈ H (tr.time i))
    (hc : tr.CallAt X i ℓ)
    (hrs : ∀ k' ≤ i, tr.RestartAt X k' → tr.time k' ≤ tr.time k)
    (hdl : tr.time k + sp.Δ ≤ tr.time i)
    (hslot : ∀ t, tr.time k ≤ t → t < tr.time k + sp.Δ →
      (sp.slot t : Int) - 1 ≤ v.slot ∧ v.slot ≤ sp.slot t) :
    v ∈ (tr.state X i).pool v.slot ∨
      v.val ∈ equivocators {w | w ∈ (tr.state X i).pool v.slot} := by
  have hm := hr.time_mono
  have hd : tr.deadline X i (tr.time k) = tr.time k + sp.Δ := deadline_eq hrs
  have hp : MessageServedBefore tr X i (tr.time k) v :=
    (messageServedBefore_iff _ _ _ _).mpr (Or.inl
      (hsync.1 y k v hy hsend ha hb X i ℓ hX hc (by rw [hd]; exact hdl)))
  have hp' := (upTo_messageServedBefore hm (d := tr.time i) le_rfl).mpr hp
  have hs : (tr.upTo (tr.time i)).state X i = tr.state X i :=
    Trace.upTo_state tr X fun _ hk => hm hk.le
  have h := held_of_deadline_service (hr.upTo (hr.time_nonneg i)) hX
    (fun j hj hjr => hrs j hj ((ACTrace.upTo_restartAt
      (A := goldilocksAC sp FGP)).mp hjr).2) hdl hslot hp'
  simpa only [hs] using h

end Consensus.Goldilocks.AC.Growing

end

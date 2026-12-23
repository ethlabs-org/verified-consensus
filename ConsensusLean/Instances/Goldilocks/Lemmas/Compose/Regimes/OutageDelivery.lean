module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Regimes.OutageReader
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Trace
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Pool
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Emission
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Timing
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.CarryServed
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.HonestPool

public section

/-! # Goldilocks: the outage vote delivery under receiver service

Under `ReceiverServiceAfter` from `g ≤ t_q + Δ`, at a receiver call from `t_q + 2Δ` with no restart
after `t_q`, an honest slot-`q` vote is pooled, stamped before `t_q + 2Δ`
(`vote_pooled_before_early`, D2).

The argument is that of `ServedUpdate.vote_in_time` (`Growing/Sleepy/Kernel/Batch.lean`) without
head facts. No voter tree, vote domain or vote head is read: the time of the vote comes from
`AC.vote_time_le` in place of `cast_head_fcRoot`. -/

namespace Consensus.Goldilocks.Compose

open AC (ACParams Payload)

variable {FGP : Type} {sp : ACParams} {H : Set (Fin sp.n)}
  {U : Set (AC.Blk sp.n FGP)} {T : AC.GTrace sp FGP} {proposer : Nat → Fin sp.n}

/-- D2 (L1, message half). An honest slot-`q` vote is in the receiver's pool, with a stamp
before `t_q + 2Δ`, at every receiver call from `t_q + 2Δ` with no restart after `t_q`. -/
theorem vote_pooled_before_early {ini} (hrun : AC.ACRun proposer T H U ini)
    {g : Time} {y : Fin sp.n} (hy : y ∈ H) (hS : ReceiverServiceAfter H U g y T)
    {q c : Nat} {ℓ : ACLabel (AC.goldilocksAC sp FGP)} (hc : T.CallAt y c ℓ)
    (hct : sp.ts q + 2 * sp.Δ ≤ T.time c) (hg : g ≤ sp.ts q + sp.Δ)
    (hres : ∀ k ≤ c, T.RestartAt y k → T.time k ≤ sp.ts q)
    {x : Fin sp.n} (hx : x ∈ H) {j : Nat} {e : AC.Em sp FGP} (hv : AC.VoteAt T x j e)
    (hes : e.msg.slot = q) :
    e.msg ∈ (T.state y c).pool q ∧
      (T.state y c).voteStamp e.msg < AC.ETime.of (sp.ts q + 2 * sp.Δ) := by
  have hr := hrun.localRun
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  have hts : sp.ts (q + 1 : Nat) = sp.ts q + 4 * sp.Δ := by
    simp only [ACParams.ts]; push_cast; ring
  obtain ⟨hxv, hxs⟩ := AC.vote_signer_slot hr hx hv
  have htj : T.time j ≤ sp.ts q + sp.Δ := by
    have h := AC.vote_time_le hr hx hv
    rwa [← hxs, hes] at h
  have hsj : sp.ts q ≤ T.time j :=
    (AC.ts_le_iff_le_slot sp (hr.time_nonneg j) q).2 (by omega)
  have hdl : ∀ k ≤ c, T.deadline y k (max (T.time j) g) ≤ sp.ts q + 2 * sp.Δ := fun k hk => by
    have h := ac_deadline_le_of_restarts (fun k' hk' => hres k' (hk'.trans hk)) (max (T.time j) g)
    have := max_le (max_le htj hg) (le_add_of_nonneg_right hΔ.le)
    change T.deadline y k _ ≤ _ + sp.Δ at h
    linarith only [h, this]
  obtain ⟨ℓv, hcv, hev⟩ := id hv
  -- the vote is processed by the receiver before `t_q + 2Δ` (fresh processing only)
  obtain ⟨k', hk'c, hjk', hp, hk'dl⟩ := hS.message x hx j e.msg ⟨ℓv, hcv, Or.inl ⟨e, hev, rfl⟩⟩
    c ℓ hc ((hdl c le_rfl).trans hct)
  have hk'lt : T.time k' < sp.ts q + 2 * sp.Δ := hk'dl.trans_le (hdl k' hk'c)
  have hk'c' : k' < c := lt_of_le_of_ne hk'c (by rintro rfl; exact hk'lt.not_ge hct)
  have hsk' : sp.slot (T.time k') = q :=
    AC.slot_of_mem sp q (hsj.trans hjk') (by rw [hts]; linarith only [hk'lt, hΔ])
  have hpk' : e.msg ∈ (T.state y (k' + 1)).pool e.msg.slot := by
    refine (AC.held_of_processAt hr hy hp (by rw [hes, hsk']; omega)
      (by rw [hes, hsk'])).resolve_right ?_
    rw [hxv]
    exact AC.honest_pool_not_equivocator hr hrun.vstart hrun.honest hy _ _ hx
  obtain ⟨ℓ', hc', -⟩ := id hp
  have hnr := no_restart_after hr hy ⟨ℓ', hc'⟩ (hsj.trans hjk') hres
  have h := AC.heldBefore_mono hr hy (Nat.succ_le_of_lt hk'c')
    (fun r h₁ h₂ => hnr r h₁ (h₂.trans (Nat.lt_succ_self c)))
    (heldBefore_of_pool hr hrun.vstart hy hpk' hk'lt)
  exact ⟨hes ▸ h.1, h.2⟩

end Consensus.Goldilocks.Compose

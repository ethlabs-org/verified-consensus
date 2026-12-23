module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ResetFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Setting
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.OperationalReports
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.Floor
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.RootBound
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.OriginLabel
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.SameSlot
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.OperationalReports
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Unanimous pools at honest reading cuts -/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {g ΔF a b : Time}
variable {hold : Time}

/-- After a unanimous slot, the pool of every later honest call by the horizon holds, for each
member of the slot committee honest at the call, its vote for `P`, resolved by `t_u + 2Δ`, and no
other vote of it. The senders are honest at their votes. -/
theorem unanimous_pool_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {u : Nat} {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hun : ∀ y j e, y ∈ H (tr.time j) → AC.VoteAt tr.projAC y j e → tr.time j ≤ b →
      e.msg.slot = u → e.msg.head = P.root)
    (hgu : AC.gbar g + 4 * sp.Δ ≤ sp.ts u)
    (hR : drainTime sp a ≤ sp.ts (u + 1 : Nat))
    {y : Fin sp.n} {j : Nat} {ell : ACLabel (goldilocksNode sp)}
    (hy : y ∈ H (tr.time j)) (hcall : tr.projAC.CallAt y j ell)
    (ht : sp.ts u + 2 * sp.Δ ≤ tr.time j) (hjb : tr.time j ≤ b)
    (hPt : P ∈ ell.frame.tree) :
    ∀ x, x ∈ H (tr.time j) → x ∈ (Generic.dictOfTime sp cm).committee u →
      ∃ v ∈ (tr.projAC.state y j).pool u, v.val = x ∧ v.head = P.root ∧
      AC.resolutionTime (tr.projAC.state y j) ell.frame v < AC.ETime.of (sp.ts u + 2 * sp.Δ) ∧
      ∀ v' ∈ (tr.projAC.state y j).pool u, v'.val = x → v' = v := by
  have hm := hp.run.time_mono
  have hud : sp.ts u + sp.Δ ≤ tr.time j := by linarith [sp.toParams.hΔ]
  have hstate : (tr.projAC.upTo (tr.time j)).state y j = tr.projAC.state y j :=
    Trace.upTo_state _ _ (fun _ hk => hm hk.le)
  have hrestart : ∀ k ≤ j, ACTrace.RestartAt (tr.projAC.upTo (tr.time j)) y k →
      (tr.projAC.upTo (tr.time j)).time k < sp.ts u := fun k hkj hk =>
    (restart_before_unanimous_slot_at hp hR (hp.run.antitone (hm hkj) hy)
      (Compose.projAC_restartAt.mp (ACTrace.upTo_restartAt.mp hk).2)
      ((hm hkj).trans hjb)).trans_lt ((AC.ts_lt_iff sp).2 (by omega))
  have hpool := AC.unanimous_pool_before
    (healthy_base_of_reset_catch_before_at hp (hp.run.time_nonneg j) hjb) hy
    ((Trace.upTo_callAt _).mpr ⟨le_rfl, hcall⟩) hgu ht le_rfl
    (fun k hkj t _ => Compose.ac_deadline_le_of_restarts
      (fun r hr hrs => (hrestart r (hr.trans hkj) hrs).le) t)
    hrestart hPt (by
      intro x hx hxK
      obtain ⟨q, e, hv, hs, hq⟩ := honest_votes_in_slot_at hp hgu hR (hud.trans hjb) x
        (hp.run.antitone hud hx) hxK
      exact ⟨q, e, AC.upTo_voteAt.mpr ⟨hq.trans hud, hv⟩, hs,
        hun x q e (hp.run.antitone (hq.trans hud) hx) hv (by linarith) hs⟩)
  simpa only [hstate] using hpool

end Consensus.Goldilocks.Healing.Growing

end

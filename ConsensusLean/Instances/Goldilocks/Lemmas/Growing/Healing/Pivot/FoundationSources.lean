module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.PrefixBase
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Restart
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.HalfCommittee
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Compare
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.ResultAnc
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Kernel.Participants
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.ServicePrefix
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ProposalService
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.HealingCut

public section

/-! # Result support counted at the result writer's observation -/

namespace Consensus.Goldilocks.Healing.Growing.ProposalImpl

open AC (ACParams Payload Vote)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {g ΔF a b : Time}
variable {hold : Time}

/-- A bounded result has a supporter still honest when the result is read. -/
theorem result_supporter_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {x : Fin sp.n} {r s : Nat}
    (hx : x ∈ H (tr.time r))
    {B C : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)}
    (hres : AC.ResultAt tr.projAC x r s C CV) (hBC : Anc (tr.HonestBlocksAt H) B C)
    (hrb : tr.time r ≤ b) (hts : cutZ sp.toParams g ≤ sp.ts s) :
    ∃ z ∈ H (tr.time r), ∃ q < r, ∃ e, AC.VoteAt tr.projAC z q e ∧ e.msg ∈ CV ∧
      e.msg.slot = s ∧ AC.VoteExtends (tr.HonestBlocksAt H) e.msg B := by
  have ht0 := hp.run.time_nonneg r
  have hm := hp.run.time_mono
  have hΔ := sp.toParams.hΔ
  have hac := Compose.Growing.goldilocks_ac_projection_from hp.run hp.noColl
  have hr := hac.upTo ht0
  have hst := Trace.upTo_state tr.projAC x (d := tr.time r) (i := r) fun _ hk => hm hk.le
  have hgs := ProtocolBlocks.gbar_le_of_cutZ_le sp hts
  obtain ⟨ell, hu, -⟩ := id hres
  have ht : tr.time r = sp.ts s + 6 * sp.Δ := hu.2.2.1
  -- the honest slot-`s` voters are in the pool, at least half of the committee size
  let W := AC.voters {v | v ∈ (tr.projAC.state x r).pool s}
  have hvoters : {z | z ∈ H (tr.time r) ∧ ∃ q e, z ∈ H (tr.time q) ∧ AC.VoteAt tr.projAC z q e ∧
      e.msg.slot = s} ⊆ W ∩ H (tr.time r) := by
    rintro z ⟨hz, q, e, hzq, hv, hes⟩
    have hq : tr.time q ≤ sp.ts s + sp.Δ :=
      hes ▸ (Compose.Growing.cast_time_at hp.run hp.noColl hzq hv.choose_spec).2
    have hp' := Compose.Growing.SleepyKernel.participant_of_vote hr.localRun
      ((hp.sync.ac_service_at hp.run (AC.le_gbar g)).retain hac.localRun) hgs hx
      ((AC.upTo_updateAt hm).mpr ⟨le_rfl, hu⟩) hrb hz
      (AC.upTo_voteAt.mpr ⟨show tr.time q ≤ tr.time r by linarith, hv⟩) hes hq
    rw [hst] at hp'
    exact ⟨hp', hz⟩
  have hhalf := (hp.half_committee_at hts (t := tr.time r) (by linarith) hrb).trans
    (Nat.mul_le_mul_left 2 (Set.ncard_le_ncard hvoters))
  have hfaulty : ((H (tr.time r))ᶜ ∩ W).ncard ≤
      ((Generic.dictOfTime sp cm).committee s ∩ (H (tr.time r))ᶜ).ncard := by
    refine Set.ncard_le_ncard ?_
    rintro _ ⟨hz, v, hv, rfl⟩
    exact ⟨hp.committeeFacts.hP.1 _ x hx r (fun _ hk => hm hk.le) s v hv, hz⟩
  have hcs := hp.committee_cs2_at hgs (by linarith) ht0 hrb
  have hsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard W (H (tr.time r)) (Set.toFinite _)
  rw [Set.sdiff_eq_compl_inter] at hsplit
  obtain ⟨z, hz, q, hqr, e, hv, hev, hes, hVB⟩ :=
    AC.result_honest_supporter_of_participants sp hr hx
      ((AC.upTo_resultAt hm).mpr ⟨le_rfl, hres⟩) hBC (by
        rw [hst]
        change 2 * ((H (tr.time r))ᶜ ∩ W).ncard ≤ W.ncard
        omega)
  exact ⟨z, hz, q, hqr, e, (AC.upTo_voteAt.mp hv).2, hev, hes, hVB⟩

end Consensus.Goldilocks.Healing.Growing.ProposalImpl

end

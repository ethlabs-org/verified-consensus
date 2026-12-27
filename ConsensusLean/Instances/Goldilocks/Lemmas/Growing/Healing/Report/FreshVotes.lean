module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FreshVotesAnchor
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FreshVotesPath
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.HonestProposal
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count

public section

/-! # Warm vote unanimity over the primed frame window -/

namespace Consensus.Goldilocks.Healing.Growing.Shadow

open AC (ACParams Payload gbar)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}

/-- The actual warm proposal walk determines every honest cast's head in a primed window. -/
theorem honest_vote_heads_eq_at
    {g b : Time} {s₀ u M : Nat} {isTop : Prop}
    {J P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr H (sp.ts s₀) (sp.ts u + sp.Δ) M isTop J)
    {K : AC.CommitteeDict sp.n}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr
      (AC.committeeStart sp.genesisRoot K))
    (hnc : Compose.NoCollRun dg tr) (hsvc : ACResetService tr H g)
    (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    (hf : CertsAgree tr H b)
    (hcatch : CatchRun tr H g (2 * sp.Δ)) (hnr : NoRestartAfter tr H (gbar g))
    (hm : gbar g + 4 * sp.Δ ≤ sp.ts s₀)
    (hslow : gbar g ≤ sp.ts ((s₀ : Int) - sp.k)) (hwarm : s₀ + sp.k ≤ u)
    (hmb : sp.ts u + sp.Δ ≤ b)
    {z : Fin sp.n} (hz : z ∈ H (sp.ts u + sp.Δ)) (hdes : z = proposer u)
    {kP : Nat} (hP : tr.ProposesAt z kP P) (hPs : P.slot = u)
    (hK : CommitteeHalfUpTo tr H K g b) :
    ∀ y i e, y ∈ H (tr.time i) → AC.VoteAt tr.projAC y i e → e.msg.slot = u →
      e.msg.head = P.root := by
  have hk := sp.two_le_k
  have hu : 0 < u := by omega
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hu)
  have hsp : s₀ ≤ s + 1 := by omega
  have hms : gbar g + 2 * sp.Δ ≤ sp.ts s := by
    have ht : sp.ts s₀ ≤ sp.ts s := (AC.ts_le_iff sp).2 (by omega)
    linarith [sp.toParams.hΔ]
  subst hdes
  obtain ⟨-, ip, ellp, d, pay, hcp, hcall, hpay, hip, hparent, -, -, hpayload, -⟩ :=
    honestProposalRun_of_proposesAt_at hrun hnc hz rfl hP hPs
  suffices hall : ∀ i y e, y ∈ H (tr.time i) → AC.VoteAt tr.projAC y i e →
      e.msg.slot = s + 1 → e.msg.head = P.root by
    exact fun y i e hy hv hs => hall i y e hy hv hs
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro y e hy hv hes
    obtain ⟨ell, hc, he⟩ := hv
    have hcast : AC.CastAt tr.projAC y i ell e := ⟨hc, he⟩
    have hhigh := (Compose.Growing.cast_time_at hrun hnc hy hcast).2
    rw [hes] at hhigh
    obtain ⟨hvP, hPv⟩ := KernelProof.proposal_viable_at_cast_primed_at' hframe hrun hnc hsvc hf hnr
      (by linarith [sp.toParams.hΔ]) hsp (by omega) hmb hz rfl hP hPs hy hcast hes
    have haP := vote_anchor_below_of_earlier_heads_at hframe hrun hnc hsvc hawake hf hcatch
      hnr hm hslow hsp (by omega) hmb hz rfl hP hPs hy hcast hes hwarm
      (fun x j ev hji hx hv hs => ih j hji x ev hx hv hs) hK
    apply vote_head_eq_of_start_prefix_at hframe hrun hnc hsvc hf hcatch hnr hms hsp
      hz rfl hP hPs hcp hcall hip hpay hpayload hparent hy hcast hes hhigh
      (hhigh.trans hmb) hPv haP
    exact fun haS => proposal_start_prefix_at hframe hrun hnc hsvc hawake hf hcatch hnr
      hm hslow (by omega) hwarm hmb hz rfl hcp hcall hip hpay hparent hy hcast hes hPv hvP haS
      hK

end Consensus.Goldilocks.Healing.Growing.Shadow

end

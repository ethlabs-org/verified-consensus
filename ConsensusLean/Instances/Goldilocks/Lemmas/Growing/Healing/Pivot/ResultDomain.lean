module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Pivot.VoterReceipt
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Pivot.FoundationSources
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Pivot.OldSources
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.TargetCompare
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ResetFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.OriginLabel
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ProposalService
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.WriterCompatible
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Family
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Restart
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.VoteDomain
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Arith

public section

/-! # Result-prefix domains below the clean vote induction

The only additional supplier is the frozen held-target vote domain
(`KernelProof.held_target_vote_domain_before_of_quarantine_at`). In particular this leaf
does not import clean source votes or protected-source compatibility.
-/

namespace Consensus.Goldilocks.Healing.Growing.ProposalImpl

open AC (ACParams Payload)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {g ΔF a b : Time}
variable {hold : Time}

/-- A result prefix has the frozen vote domain, with the finite domain supplier proved inside the
deep quarantine (`hpre`). -/
theorem result_prefix_vote_domain_before_of_quarantine_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {x y : Fin sp.n} {r s i : Nat} (hx : x ∈ H (tr.time r)) (hy : y ∈ H (tr.time i))
    {B C : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (AC.Vote sp.n)}
    (hres : AC.ResultAt tr.projAC x r s C CV) (hBC : Anc (tr.HonestBlocksAt H) B C)
    (hs : cleanLabel sp a + sp.k + 2 ≤ s) (hrb : tr.time r ≤ b)
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hcast : AC.CastAt tr.projAC y i ell e) (hsi : s < e.msg.slot) (hib : tr.time i ≤ b)
    (hprior : ∀ z q, z ∈ H (tr.time q) → q < i → ∀ e', AC.VoteAt tr.projAC z q e' →
      s < e'.msg.slot → AC.VoteExtends (tr.HonestBlocksAt H) e'.msg B)
    (hpre : ResetPremisesUpTo.InQuarantine sp g b) :
    Anc (tr.HonestBlocksAt H) B ell.frame.F ∨
      B ∈ ell.frame.viableTree (AC.voterBlockTree sp e.readPoint ell.frame e.msg.slot) := by
  have hm := hp.run.time_mono
  have hac := Compose.Growing.goldilocks_ac_projection_from hp.run hp.noColl
  obtain ⟨v, d, m, S, hseed, hda, hdm⟩ := hp.reset_seed_at
  have hdb := hda.trans hp.reset_le
  have hms : m < s := by rw [Healing.cleanLabel_eq] at hs; omega
  have hts : cutZ sp.toParams g ≤ sp.ts s :=
    (hp.cutZ_le_ts_of_highOrigin_at hseed).trans ((AC.ts_le_iff sp).mpr (by omega))
  have htiming : AC.gbar g + 4 * sp.Δ ≤ sp.ts s := by
    linarith [ProtocolBlocks.lt_cutZ sp g, sp.toParams.hΔ]
  -- an honest vote at the result's label extends the target
  obtain ⟨z, hz, q, hqr, ev, hv, _, hvs, hVB⟩ := result_supporter_at hp hx hres hBC hrb hts
  have hzq := hp.run.antitone (hm hqr.le) hz
  have hqb := (hm hqr.le).trans hrb
  have hBx : B ∈ (tr.state x r).fg.tree := by
    obtain ⟨ellX, hupd, hconf, _⟩ := hres
    exact mem_of_honest_anc_at hp.run hp.noColl (hp.run.time_nonneg r) (fun _ hq => hm hq.le) hx
      hBC ((frame_tree_subset_at hp.run hp.noColl hx hupd.1).2 (AC.deepest_mem hconf).1.1)
  apply KernelProof.held_target_vote_domain_before_of_quarantine_at hp hx hy hBx hrb hcast hib
    (raw_writer_voterBlockTree_before_at hp hx hy (Or.inl hres) hBC htiming hcast hsi)
    hseed hdb (by omega)
    (hp.target_compatible_older_origin_at hseed hdb hzq hv hqb hvs hms hVB)
    (hpre := hpre)
  · intro w c n O hci ho
    have hcb := (hm hci.le).trans hib
    rcases lt_trichotomy n s with hn | rfl | hn
    · exact hp.target_compatible_older_origin_at ho hcb hzq hv hqb hvs hn hVB
    · have hw := hp.run.antitone (le_max_right _ _) ho.1
      obtain ⟨_, D, _, _, hfl, hOD⟩ := highOrigin_raw_head_at hp.run hp.noColl ho
      obtain ⟨R, RV, hR, hDR⟩ :=
        Compose.Growing.lock_below_origin_at hp.run hp.noColl hw (Or.inl ⟨_, hfl⟩)
      have hsvc := hp.sync.ac_service_at hp.run (lo := g) (hi := b) le_rfl
      have hgs : g ≤ sp.ts n := by linarith [AC.le_gbar g, sp.toParams.hΔ]
      have hreset : ∀ {w c}, w ∈ H (tr.time c) → tr.time c ≤ b → ∀ k ≤ c,
          tr.projAC.RestartAt w k → tr.time k ≤ sp.ts n := by
        intro w c hw hcb k hk hrest
        apply (hp.restart_le_before_at (hp.run.antitone (hm hk) hw)
          (Compose.projAC_restartAt.mp hrest) ((hm hk).trans hcb)).trans
        have hh := (AC.ts_le_iff sp).mp ((ProtocolBlocks.cutZ_eq sp g) ▸ hts)
        exact (AC.ts_le_iff sp).mpr (by omega)
      refine Compose.Growing.compatible_of_anc_both hac.localRun.coherent hBC (hOD.trans hDR) ?_
      rcases hR with hR | hR
      · exact AC.Growing.result_result_compatible_window_before_at hac hsvc hgs hx hw hres hR
          hrb hcb (hreset hx hrb) (hreset hw hcb)
      · exact AC.Growing.result_optimistic_compatible_window_before_at hac hsvc hgs hx hw hres hR
          hrb hcb (hreset hx hrb)
          (fun v hv => hp.committeeFacts.hP.1 _ x hx r (fun _ hk => hm hk.le) _ v hv)
          (hp.committeeFacts.hsize _)
    · exact KernelProof.target_compatible_later_origin_before_at hp ho hci hcb hn
        fun z q e' hqi hv hslot =>
          let ⟨hz, hv⟩ := Compose.Growing.hVoteAt_iff.mp hv
          hprior z q hz hqi e' hv hslot
  · intro w c n O hci ho
    exact hp.origins_compatible_at hseed hdb ho ((hm hci.le).trans hib)
  · intro w c n O hci ho w' c' n' O' hci' ho'
    exact hp.origins_compatible_at ho ((hm hci.le).trans hib) ho' ((hm hci'.le).trans hib)

end Consensus.Goldilocks.Healing.Growing.ProposalImpl

end

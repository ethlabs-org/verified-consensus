module
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Batch
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.SelectedReadCommittee
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.LockVeto
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HeldStoreGeometry
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.OutageArmingSteps
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Local
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.UpdateSlot
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Transfer
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.SlowStoredLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.CountedVoter
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.OldPass
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Trivial
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Outage arming under growing faults: Lemma P at an update

`update_result_extends_origin_with` (**Lemma P**): an update of slot `s` by a node honest at its
cut `c`, whose slot's votes are delivered by `t_s + 2Δ ≤ b`, has a result extending an origin
within `b` of an earlier label, held in its frame when `Σ.F ⪯ C`, and an honest vote of slot `s`
extends the result. The count is charged at the update's cut, inside the slot-`s` committee `K`
(`hKB`): its members still honest at `t_c`, awake and joined at `t_s + Δ`, outnumber its members
compromised by `t_c` (`hBK`), and each of them is delivered to the update (the static
delivery, lifted to the prefix through `t_c`). -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Payload Vote)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}
  {law : OnBlockLaw sp.toParams (Payload sp.n)} {labels : RunTrace.EventLabels (goldilocksNode sp)}

/-- **Lemma P at an update cut**, on any execution law with a tick calendar: an update of slot
`s > σ` by a node honest at its cut `c`, whose slot's votes are delivered by `t_s + 2Δ ≤ b` (the
update itself may be after `b`), with the
slot count charged at `t_c`, has a result `D` extending an origin `C` within `b` of label `σ`,
held in its frame when `Σ.F ⪯ C`, and an honest vote of slot `s` extending `D`. -/
private theorem update_result_extends_origin_with {ini}
    (run : Consensus.Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (calendar : TickCalendar labels)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (hU : Coherent (tr.HonestBlocksAt H)) {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    {ΔF b b' : Time} (hinv : SleepyInvariantUpTo tr H b) (hsync : SleepyServiceBefore tr H ΔF b)
    (hBK : CommitteeBoundsFrom tr H K 0 b')
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {σ : Nat} (hC : OriginWithin tr H C σ b)
    {y : Fin sp.n} {c s : Nat} (hy : y ∈ H (tr.time c)) (hcb : tr.time c ≤ b')
    {ℓ : ACLabel (goldilocksNode sp)} (hσs : σ < s) (hu : AC.UpdateAt tr.projAC y c s ℓ)
    (hsb : sp.ts s + 2 * sp.Δ ≤ b)
    (hFC : Anc (tr.HonestBlocksAt H) (tr.state y c).fg.F C) :
    C ∈ ℓ.frame.tree ∧ ∃ D, AC.getConfirmation sp (tr.state y c).ac ℓ.frame s = some D ∧
      ℓ.frame.Anc C D ∧ ∃ x j e, HVoteAt tr H x j e ∧ e.msg.slot = s ∧
        AC.VoteExtends (tr.HonestBlocksAt H) e.msg D := by
  have hΔ := sp.toParams.hΔ
  have ht : tr.time c = sp.ts s + 6 * sp.Δ := hu.2.2.1
  have hcount := SleepyKernel.faults_lt_voters run calendar acRun hKB hBK (Nat.zero_le s)
    (show sp.ts s + sp.Δ ≤ tr.time c by linarith) hcb ht.le
  have hK : ∀ v ∈ (tr.projAC.state y c).pool s, v.val ∈ K.committee s :=
    hKB.hP.1 _ y hy c (fun k hk => run.time_mono hk.le) s
  obtain ⟨hΦ, hHB⟩ := SleepyKernel.frameIn_at run acRun hy hu.1
  have hFC' : Anc (tr.HonestBlocksAt H) ℓ.frame.F C := by
    rw [SleepyKernel.frame_of_projAC_at run hy hu.1]
    exact hFC
  -- every slot-`s` vote of a node honest at `t_c` is held and resolved at the update, above `C`
  have hbatch : ∀ x ∈ VotersAt tr H s (tr.time c), ∃ v ∈ (tr.projAC.state y c).pool s,
      v.val = x ∧ v.slot = s ∧ AC.resolutionTime (tr.projAC.state y c) ℓ.frame v <
        AC.ETime.of (sp.ts s + 2 * sp.Δ) ∧
      ∃ Hd ∈ ℓ.frame.tree, Hd.root = v.head ∧ Anc (tr.HonestBlocksAt H) C Hd := by
    intro x hx
    obtain ⟨hxd, j, e, hv, hes⟩ := votersAt_iff.1 hx
    obtain ⟨hxj, ℓx, hc⟩ := hVoteAt_iff.1 hv
    have hj := (SleepyKernel.cast_head_fcRoot_at run acRun hxj hc).2
    rw [hes] at hj
    obtain ⟨Hd, hHdU, hHdr, hCHd⟩ := hinv.vote_extends C σ hC x j e hv (by linarith) (by omega)
    obtain ⟨hHd, hp, hr⟩ := SleepyKernel.honest_vote_at_update_by run acRun
      (hsync.toFrom_with run) hy hu hsb (ts_natCast_nonneg s)
      (by linarith [ts_natCast_nonneg (sp := sp) s]) hHdU (hFC'.trans hCHd) hv hxd hes hHdr.symm
    exact ⟨e.msg, hp, (SleepyKernel.castAt_spec_at run acRun hxj hc).1, hes, hr,
      Hd, hHd, hHdr, hCHd⟩
  have hCt : C ∈ ℓ.frame.tree := by
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (Nat.zero_lt_of_lt hcount).ne'
    obtain ⟨v, -, -, -, -, Hd, hHd, -, hCHd⟩ := hbatch x hx
    exact AC.frame_mem_of_between sp hU hΦ hHB hHd hCHd hFC'
  have hsupp : VotersAt tr H s (tr.time c) ⊆ AC.supporters ℓ.frame
      ⟨{v | v ∈ (tr.projAC.state y c).pool s}, {v | v ∈ (tr.projAC.state y c).pool s ∧
        AC.resolutionTime (tr.projAC.state y c) ℓ.frame v <
          AC.ETime.of (sp.ts s + 2 * sp.Δ)}⟩ s C := by
    intro x hx
    obtain ⟨v, hv, hvx, hvs, hr, Hd, hHd, hHdr, hCHd⟩ := hbatch x hx
    exact ⟨honest_pool_not_equivocator_of_acRun acRun (run.time_nonneg c) hy
      (fun _ hk => run.time_mono hk.le) s (votersAt_iff.1 hx).1, v, ⟨hv, hr⟩, hvx,
      by exact_mod_cast hvs, Hd, hHd, hHdr,
      ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hHB hCt hCHd hHd⟩
  have hvot : AC.voters {v | v ∈ (tr.projAC.state y c).pool s} ⊆
      VotersAt tr H s (tr.time c) ∪ (K.committee s ∩ (H (tr.time c))ᶜ) := by
    rintro w ⟨v, hv, rfl⟩
    by_cases hw : v.val ∈ H (tr.time c)
    · obtain ⟨j, -, e, he, rfl⟩ := SleepyKernel.pool_vote_at run acRun hy hv hw
      exact Or.inl (votersAt_iff.2 ⟨hw, j, e, he,
        SleepyKernel.state_pool_slot_at run acRun hy s _ hv⟩)
    · exact Or.inr ⟨hK v hv, hw⟩
  obtain ⟨D, hD, hCD, -⟩ := getConfirmation_extends_of_majority hΦ hCt (hΦ.rooted.2 C hCt)
    (majority_of_voter_cover hvot hsupp hcount)
  -- a counted voter of `D` is honest at `t_c`
  obtain ⟨v, ⟨hvp, -, -, R, hR, hRr, hDR⟩, hvT⟩ := exists_counted_of_participants
    ⟨ℓ, hu, hD, rfl⟩ (fun x hx => (hbatch x hx).imp fun _ h => ⟨h.1, h.2.1⟩) hcount
  obtain ⟨j, -, e, he, rfl⟩ := SleepyKernel.pool_vote_at run acRun hy hvp
    (hvT.elim (fun h => (votersAt_iff.1 h).1) fun h => by_contra fun hn => h ⟨hK v hvp, hn⟩)
  rw [SleepyKernel.projAC_state_at run hy] at hD
  exact ⟨hCt, D, hD, hCD, _, j, e, he, SleepyKernel.state_pool_slot_at run acRun hy s _ hvp,
    R, hHB hR, hRr, hDR.mono hHB⟩

/-- **The veto analysis at the cover gate**, on any execution law, at the first update of slot `s`
by a node honest at its cut `c`, with a result `D ⪰ C` that an honest vote of slot `s` extends:
every live block that vetoes `D` extends `C` (it is that of a stored lock of slot `s + 1`).
The opponents `Opp` contain the validators compromised by `t_c`; the optimistic voters of a
slot-`(s + 1)` selection are classified at `t_c` (a voter honest then has a genuine vote). -/
private theorem cover_gate_veto_above_with {ini}
    (run : Consensus.Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (hU : Coherent (tr.HonestBlocksAt H)) {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    {b : Time} (hinv : SleepyInvariantUpTo tr H b)
    {C D : AC.Blk sp.n (List (FG.Att sp.n))} {y : Fin sp.n} {c s : Nat} (hy : y ∈ H (tr.time c))
    {ℓ : ACLabel (goldilocksNode sp)} (hu : AC.UpdateAt tr.projAC y c s ℓ)
    (hfirst : ∀ k < c, ∀ ℓ', ¬ AC.UpdateAt tr.projAC y k s ℓ')
    (hD : AC.getConfirmation sp (tr.state y c).ac ℓ.frame s = some D) (hCD : ℓ.frame.Anc C D)
    (hsupp : ∃ x j e, HVoteAt tr H x j e ∧ e.msg.slot = s ∧
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg D)
    (hsb : sp.ts s + 2 * sp.Δ ≤ b)
    (hnr : ∀ r ≤ c, tr.RestartAt y r → tr.time r < sp.ts s)
    (Hold Opp : Set (Fin sp.n)) (hF : (H (tr.time c))ᶜ ⊆ Opp)
    (hopp : 2 * (K.committee (s + 1) ∩ Opp).ncard < sp.committeeSize)
    (hcast : ∀ x j e, HVoteAt tr H x j e → x ∈ H (tr.time c) → e.msg.slot = s + 1 → j < c →
      x ∈ Hold ∨ x ∈ Opp)
    (hN : ∀ x ∈ Hold, ∀ j e, HVoteAt tr H x j e → e.msg.slot = s + 1 → j < c →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg C) :
    ∀ V ∈ AC.liveLockBlocks sp (tr.state y c).ac.locks ℓ.frame (tr.time c),
      ¬ Compatible ℓ.frame.tree D V → ℓ.frame.Anc C V := by
  have hΔ := sp.toParams.hΔ
  have hm := run.time_mono
  have hacr := acRun.upTo (run.time_nonneg c)
  have hPc := AC.CommitteePAt.upTo hm run.antitone hKB.hP (tr.time c)
  obtain ⟨hΦ, hHB⟩ := SleepyKernel.frameIn_at run acRun hy hu.1
  have down := @ProtocolBlocks.Frame.anc_tree_of_anc_U _ _ _ _ hU _ hΦ hHB
  have hDt : D ∈ ℓ.frame.tree := (AC.deepest_mem hD).1.1
  have htc : tr.time c = sp.ts s + 6 * sp.Δ := hu.2.2.1
  intro V hV hconf
  obtain ⟨l, hl, B₀, hB₀, hB₀r, -, rfl⟩ := AC.mem_liveLockBlocks hΦ hV
  obtain ⟨hVt, hVB⟩ := AC.viableAncestor_anc hΦ hB₀
  have hnoV : ¬ Compatible (tr.HonestBlocksAt H) (ℓ.frame.viableAncestor B₀) D := fun h =>
    hconf (h.symm.imp (down hDt · hVt) (down hVt · hDt))
  rw [← SleepyKernel.projAC_state_at run hy] at hl hD
  obtain ⟨L, hL, hLr, O, hLO, k', hk', CV, hyk', hO⟩ :=
    AC.Growing.stored_lock_below_origin_at acRun hy hl
  obtain rfl : B₀ = L := (hU.1 hL (hHB hB₀) (hLr.trans hB₀r.symm)).symm
  have hVO := (hVB.mono hHB).trans hLO
  have hno : ¬ Compatible (tr.HonestBlocksAt H) O D := fun h =>
    hnoV (compatible_of_anc_left hU hVO h)
  -- an origin of an earlier label is within `b`, so compatible with `D` by its supporter
  have hls : s ≤ l.slot := le_of_not_gt fun hls => by
    have ht : tr.time k' ≤ sp.ts l.slot + 6 * sp.Δ := by
      rcases hO with ⟨_, hu', _⟩ | ⟨_, _, _, hso, hsel, _⟩
      · exact hu'.2.2.1.le
      · have h : tr.time k' < sp.ts (sp.slot (tr.time k')) + 2 * sp.Δ :=
          AC.optimisticSelect_time_lt hsel
        rw [show sp.slot (tr.time k') = l.slot from hso] at h
        linarith
    have hts := ts_le_ts (sp := sp) (show l.slot + 1 ≤ s from hls)
    rw [AC.ts_succ] at hts
    obtain ⟨x, j, e, hv, hes, hext⟩ := hsupp
    obtain ⟨hxj, ℓx, hc⟩ := hVoteAt_iff.1 hv
    have hvt := (SleepyKernel.cast_head_fcRoot_at run acRun hxj hc).2
    rw [hes] at hvt
    obtain ⟨Hd, hHd, hHdr, hOHd⟩ := hinv.vote_extends O l.slot
      (originWithin_iff.2 ⟨y, k', CV, hyk', by linarith, hO⟩) x j e hv (by linarith) (by omega)
    exact hno (compatible_of_voteCompat hU hHd hHdr hOHd hext.voteCompat)
  rcases hO with ⟨ℓ', hu', -⟩ | hopt
  · have ht : tr.time k' = sp.ts l.slot + 6 * sp.Δ := hu'.2.2.1
    have := (AC.ts_le_iff sp).1 (show sp.ts l.slot ≤ sp.ts s by linarith [hm hk'.le])
    exact absurd ((show l.slot = s by omega) ▸ hu') (hfirst k' hk' ℓ')
  have hso : sp.slot (tr.time k') = l.slot := by
    obtain ⟨_, _, _, h, _⟩ := hopt
    exact h
  have hopt' := (AC.upTo_optimisticLockAt hm).mpr ⟨hm hk'.le, hopt⟩
  rcases hls.eq_or_lt with hls | hls
  · -- the own optimistic selection of label `s`, compatible with the result
    rw [← hls] at hopt' hso
    refine (hno (own_optimistic_compatible_result_of_acRun hacr hPc hKB.hsize hy hopt'
      ((AC.upTo_resultAt hm).mpr ⟨le_rfl, ℓ, hu, hD, rfl⟩) hk' fun r h₁ h₂ hrr => ?_)).elim
    obtain ⟨ℓr, hcr, hrr⟩ := (ACTrace.upTo_restartAt.mp hrr).2
    linarith [hnr r h₂ ⟨ℓr, projAC_callAt.1 hcr, hrr⟩, hm h₁.le,
      (AC.ts_le_iff_le_slot sp (run.time_nonneg k') s).2 (by rw [hso])]
  -- an own optimistic selection of slot `s + 1`: one of its voters is in `Hold`
  have hls' : l.slot = s + 1 := by
    have h := AC.slot_mono sp (run.time_nonneg k') (hm hk'.le)
    rw [hso, htc, AC.update_slot] at h
    omega
  obtain ⟨-, hcnt, ell, A, hp, -, hCV, hCVv, hCVK⟩ :=
    AC.optimisticLockAt_spec hacr hy hopt' K (hPc.1 y hy (k' + 1))
  have cast : ∀ v ∈ CV, v.val ∈ H (tr.time c) → ∃ a < c, ∃ e, HVoteAt tr H v.val a e ∧
      e.msg = v := by
    intro v hv hvH
    obtain ⟨a, ha, e, he, hev⟩ := hCVv v hv hvH
    obtain ⟨had, he⟩ := AC.upTo_voteAt.mp he
    exact ⟨a, by omega, e, hVoteAt_iff.2 ⟨run.antitone had hvH, he⟩, hev⟩
  obtain ⟨v, hvCV, hvH, hvHold⟩ : ∃ v ∈ CV, v.val ∈ H (tr.time c) ∧ v.val ∈ Hold := by
    by_contra! hnone
    have := Set.ncard_le_ncard (show AC.voters CV ⊆ K.committee (s + 1) ∩ Opp by
      rintro i ⟨v, hv, rfl⟩
      refine ⟨hls' ▸ hCVK ⟨v, hv, rfl⟩, by_contra fun hn => ?_⟩
      have hvH : v.val ∈ H (tr.time c) := by_contra fun h => hn (hF h)
      obtain ⟨a, ha, e, he, rfl⟩ := cast v hv hvH
      exact (hcast _ a e he hvH ((hCV _ hv).2.1.trans hls') ha).elim (hnone _ hv hvH) hn)
    omega
  obtain ⟨a, ha, e, he, rfl⟩ := cast v hvCV hvH
  obtain ⟨-, hvs, R, hR, hRr, hOR⟩ := hCV _ hvCV
  obtain ⟨Hd, hHd, hHdr, hCHd⟩ := hN _ hvHold a e he (hvs.trans hls') ha
  have hRU := (SleepyKernel.frameIn_at run acRun hyk' ((Trace.upTo_callAt _).1 hp.1).2).2
  obtain rfl : R = Hd := hU.1 (hRU hR) hHd (hRr.trans hHdr.symm)
  have hCO := (Anc.total hU (hOR.mono hRU) hCHd).resolve_left fun h =>
    hno (Or.inl (h.trans (hCD.mono hHB)))
  exact down (AC.mem_of_anc hCD hDt) ((Anc.total hU hCO hVO).resolve_right fun h =>
    hnoV (Or.inl (h.trans (hCD.mono hHB)))) hVt

/-- Slot starts are public. -/
private theorem isPublic_ts (s : Nat) : sp.toParams.IsPublic (sp.ts s) :=
  Dvd.intro (4 * (s : Int)) (by simp only [ACParams.ts]; ring)

/-- (R1) Awake on `[a, z]` and honest at `z`: every restart up to `z` is at or before every
public `τ ∈ [a, z]`. -/
theorem restart_le_of_awakeOn_with {ini}
    (run : Consensus.Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    {y : Fin sp.n}
    {a z τ : Time} (hy : y ∈ H z) (haw : ∀ u, a ≤ u → u ≤ z → tr.awake y u)
    (haτ : a ≤ τ) (hτz : τ ≤ z) (hτ0 : 0 ≤ τ) (hpub : sp.toParams.IsPublic τ)
    {k : Nat} (hk : tr.RestartAt y k) (hkz : tr.time k ≤ z) : tr.time k ≤ τ := by
  by_contra hgt
  push Not at hgt
  obtain ⟨u, -, huk, hs, hb⟩ := run.sleep_of_restart y k (run.antitone hkz hy) hk
  have hua : u < a := by
    by_contra hle
    exact hs (haw u (not_lt.1 hle) (by linarith))
  obtain ⟨j, x, fgDue, hj⟩ :=
    run.tick_of_awake y τ (run.antitone hτz hy) hτ0 hpub (haw τ haτ hτz)
  obtain ⟨hn, hjt, -, -, hl⟩ := hj.2.1 0 (List.length_pos_iff.2 hj.1)
  simp only [Nat.add_zero] at hn hjt hl
  have hjc : tr.IsCall y j := ⟨_, hn, hl⟩
  have hjk : j < k := by
    by_contra hkj
    have := run.time_mono (not_lt.1 hkj)
    linarith
  have := hb j hjk hjc
  linarith

/-- (R1) Awake on `[a, z]` and honest at `z`: every restart up to `z` is at or before every
public `τ ∈ [a, z]`. -/
theorem restart_le_of_awakeOn_at
    {ini} (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini) {y : Fin sp.n}
    {a z τ : Time} (hy : y ∈ H z) (haw : ∀ u, a ≤ u → u ≤ z → tr.awake y u)
    (haτ : a ≤ τ) (hτz : τ ≤ z) (hτ0 : 0 ≤ τ) (hpub : sp.toParams.IsPublic τ)
    {k : Nat} (hk : tr.RestartAt y k) (hkz : tr.time k ≤ z) : tr.time k ≤ τ :=
  restart_le_of_awakeOn_with hrun hy haw haτ hτz hτ0 hpub hk hkz

/-- **A validator honest, awake and joined at `t_s + 6Δ` runs the update of slot `s` there**, on
any execution law with a tick calendar: its tick at that public time has an AC tick call, joined. -/
theorem update_of_awake_joined_with {ini}
    (run : Consensus.Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (calendar : TickCalendar labels)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {x : Fin sp.n} {s : Nat} (hx : x ∈ H (sp.ts s + 6 * sp.Δ))
    (hw : tr.awake x (sp.ts s + 6 * sp.Δ)) (hj : tr.JoinedAt x (sp.ts s + 6 * sp.Δ)) :
    ∃ k ℓ, AC.UpdateAt tr.projAC x k s ℓ := by
  have hΔ := sp.toParams.hΔ
  have hd : (0 : Time) ≤ sp.ts s + 6 * sp.Δ := by
    have : (0 : Time) ≤ sp.ts s := by simp only [ACParams.ts]; positivity
    linarith
  obtain ⟨j, hg⟩ := run.tick_of_awake x _ hx hd
    (show sp.toParams.IsPublic _ from Dvd.intro (4 * (s : Int) + 6)
      (by simp only [ACParams.ts]; ring)) hw
  obtain ⟨k, -, ell, hc, he, ht⟩ := Generic.selected_tick_ac_call calendar hg
  have hjp : AC.JoinedAt (tr.projAC.upTo (sp.ts s + 6 * sp.Δ)) x (sp.ts s + 6 * sp.Δ) :=
    fun r hr hrt => (projAC_joinedAt_iff run.time_nonneg x _).mp hj r
      (ACTrace.upTo_restartAt.mp hr).2 hrt
  have hjo := Generic.selected_joined_prestate (acRun.upTo hd) hx hjp k ht.le
  rw [Trace.upTo_state tr.projAC x (fun q hq => (run.time_mono hq.le).trans ht.le)] at hjo
  exact ⟨k, ell, hc, he, ht, by change AC.joined sp _ (tr.time k); rw [ht]; exact hjo⟩

/-- A node awake on `[a, z]` and honest at `z`, with `a ≤ t_r`, runs the update of every slot
`q ≥ r` whose update is by `z`. -/
private theorem update_of_awakeOn_with {ini}
    (run : Consensus.Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (calendar : TickCalendar labels)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {w : Fin sp.n}
    {a z : Time} (hw : w ∈ H z) (haw : ∀ u, a ≤ u → u ≤ z → tr.awake w u) {r q : Nat}
    (ha : a ≤ sp.ts r) (hrq : r ≤ q) (hqz : sp.ts q + 6 * sp.Δ ≤ z) :
    ∃ k ℓ, AC.UpdateAt tr.projAC w k q ℓ := by
  have hΔ := sp.toParams.hΔ
  have hrq' := ts_le_ts (sp := sp) hrq
  refine update_of_awake_joined_with run calendar acRun (run.antitone hqz hw)
    (haw _ (by linarith) hqz) fun k hk hkt => ?_
  have hkr := restart_le_of_awakeOn_with run hw haw ha (by linarith) (ts_natCast_nonneg r)
    (isPublic_ts r) hk (hkt.trans hqz)
  change 0 < sp.slot _ ∧ _ ≤ sp.toParams.slotTime (sp.slot _ - 1)
  rw [AC.update_slot, Nat.add_sub_cancel, sp.slotTime_eq]
  exact ⟨Nat.succ_pos q, hkr.trans hrq'⟩

/-- **The first armed update** of slot `s` of a holder `w` (honest at `z`, awake on
`[a, z]`): it exists, its restarts are at or before `t_{s−k+1}`, and when `Σ.F ⪯ C` the origin
`C` (of a label `σ ≤ s − k`) is in its frame below its result, which an honest vote of slot `s`
extends, and every saved attestation of the slow test names a
block of the frame above `C`. The slot counts are charged at the update times (`hBK` through
`b' ≥ z`), on any execution law with a tick calendar and store geometry through the update. -/
private theorem armed_first_update_with {ini}
    (run : Consensus.Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (calendar : TickCalendar labels)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (hU : Coherent (tr.HonestBlocksAt H)) {hor : Time} (store : Generic.HeldStoreGeometry hor tr H)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    {ΔF b b' : Time} (hinv : SleepyInvariantUpTo tr H b) (hsync : SleepyServiceBefore tr H ΔF b)
    (hBK : CommitteeBoundsFrom tr H K 0 b')
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {σ : Nat} (hC : OriginWithin tr H C σ b)
    {w : Fin sp.n} {a z : Time} (hw : w ∈ H z) (hzb : z ≤ b')
    (haw : ∀ u, a ≤ u → u ≤ z → tr.awake w u)
    {s : Nat} (hks : sp.k ≤ s) (hσs : σ + sp.k ≤ s)
    (ha : a ≤ sp.ts ((s : Int) - sp.k + 1)) (hsz : sp.ts s + 6 * sp.Δ ≤ z)
    (hsb : sp.ts s + 2 * sp.Δ ≤ b) (hsh : sp.ts s + 6 * sp.Δ ≤ hor) :
    ∃ c ℓ, AC.UpdateAt tr.projAC w c s ℓ ∧ (∀ k < c, ∀ ℓ', ¬ AC.UpdateAt tr.projAC w k s ℓ') ∧
      (∀ r ≤ c, tr.RestartAt w r → tr.time r ≤ sp.ts ((s : Int) - sp.k + 1)) ∧
      (Anc (tr.HonestBlocksAt H) (tr.state w c).fg.F C →
        C ∈ ℓ.frame.tree ∧ ∃ D, AC.getConfirmation sp (tr.state w c).ac ℓ.frame s = some D ∧
          ℓ.frame.Anc C D ∧
          (∃ x j e, HVoteAt tr H x j e ∧ e.msg.slot = s ∧
            AC.VoteExtends (tr.HonestBlocksAt H) e.msg D) ∧
          ∀ j : Int, (s : Int) - sp.k < j → j < s → ∃ S ∈ ℓ.frame.tree,
            (tr.state w c).ac.saved j = some S.root ∧ ℓ.frame.Anc C S) := by
  classical
  have hΔ := sp.toParams.hΔ
  have hk2 := sp.two_le_k
  have hm := run.time_mono
  have hrI : (s : Int) - sp.k + 1 = ((s - sp.k + 1 : Nat) : Int) := by omega
  rw [hrI] at ha ⊢
  have hex := fun q => update_of_awakeOn_with run calendar acRun hw haw (q := q) ha
  obtain ⟨c, ⟨ℓ, hu⟩, hfirst⟩ : ∃ c, (∃ ℓ, AC.UpdateAt tr.projAC w c s ℓ) ∧
      ∀ k < c, ∀ ℓ', ¬ AC.UpdateAt tr.projAC w k s ℓ' :=
    ⟨_, Nat.find_spec (hex s (by omega) hsz), fun k hk ℓ' h => Nat.find_min _ hk ⟨ℓ', h⟩⟩
  have htc : tr.time c = sp.ts s + 6 * sp.Δ := hu.2.2.1
  have hwc : w ∈ H (tr.time c) := run.antitone (htc ▸ hsz) hw
  have hch : tr.time c ≤ hor := htc ▸ hsh
  have hd := run.time_nonneg c
  have hi : ∀ k < c, tr.time k ≤ tr.time c := fun _ hk => hm hk.le
  have hτs := ts_le_ts (sp := sp) (show s - sp.k + 1 ≤ s by omega)
  have hnr : ∀ r ≤ c, tr.RestartAt w r → tr.time r ≤ sp.ts (s - sp.k + 1 : Nat) :=
    fun r hr hrr => restart_le_of_awakeOn_with run hw haw ha (by linarith) (ts_natCast_nonneg _)
      (isPublic_ts _) hrr ((hm hr).trans (htc ▸ hsz))
  refine ⟨c, ℓ, hu, hfirst, hnr, fun hFC => ?_⟩
  obtain ⟨hCt, D, hD, hCD, hsupp⟩ := update_result_extends_origin_with run calendar acRun hU hKB
    hinv hsync hBK hC hwc (htc ▸ hsz.trans hzb) (by omega) hu hsb hFC
  refine ⟨hCt, D, hD, hCD, hsupp, ?_⟩
  rw [SleepyKernel.frame_of_projAC_at run hwc hu.1] at hCt
  refine saved_rows_above_of_acRun (tr := tr) (acRun.upTo hd) hwc (fun i hic => ?_)
    (fun k hk q ℓ' hu' => ?_) (store.tree_mono w c _ hd hch hi hwc)
    (fun _ h => ⟨w, c, tr.time c, hd, hi, hwc, h⟩) (store.frameOK w c _ hd hch hi hwc)
    (store.lift_anc w c _ hd hch hi hwc) ((AC.upTo_updateAt hm).mpr ⟨le_rfl, hu⟩) hks hFC hCt.1
    (fun k hk hrk => hrI ▸ hnr k hk ((ACTrace.upTo_restartAt.mp hrk).2.elim fun ℓr ⟨hcr, hrr⟩ =>
      ⟨ℓr, projAC_callAt.1 hcr, hrr⟩)) (fun q hq₁ hq₂ => ?_) (fun q hq₁ hq₂ k hk ℓ' hu' => ?_)
  · rw [Trace.upTo_state tr.projAC w (fun k hk => hm (by omega))]
    exact SleepyKernel.projAC_state_at run (run.antitone (hm hic) hwc)
  · obtain ⟨hkd, hu'⟩ := (AC.upTo_updateAt hm).mp hu'
    exact SleepyKernel.frame_of_projAC_at run (run.antitone hkd hwc) hu'.1
  · have hqs := (AC.ts_lt_iff sp).2 (show (q : Int) < s by exact_mod_cast hq₂)
    obtain ⟨k, ℓ', hu'⟩ := hex q (by omega) (by linarith)
    have hkc : tr.time k < tr.time c := by
      linarith [show tr.time k = sp.ts q + 6 * sp.Δ from hu'.2.2.1]
    exact ⟨k, lt_of_not_ge fun h => (hm h).not_gt hkc, ℓ',
      (AC.upTo_updateAt hm).mpr ⟨hkc.le, hu'⟩⟩
  · obtain ⟨hkd, hu'⟩ := (AC.upTo_updateAt hm).mp hu'
    have hqs := (AC.ts_lt_iff sp).2 (show (q : Int) < s by exact_mod_cast hq₂)
    have hwk : w ∈ H (tr.time k) := run.antitone hkd hwc
    obtain ⟨-, R, hR, hCR, -⟩ := update_result_extends_origin_with run calendar acRun hU hKB hinv
      hsync hBK hC hwk ((htc ▸ hkd).trans (hsz.trans hzb)) (by omega) hu' (by linarith)
      ((store.F_mono w c _ hd hch hi hwc k hk.le).trans hFC)
    exact ⟨R, hR, hCR.mono (SleepyKernel.frameIn_at run acRun hwk hu'.1).2⟩

/-- The post-state locks of an update by a node honest at it are those of
`update_confirmation`, on any execution law. -/
private theorem locks_after_update_with {ini}
    (run : Consensus.Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {w : Fin sp.n} {c s : Nat} (hw : w ∈ H (tr.time c)) {ℓ : ACLabel (goldilocksNode sp)}
    (hu : AC.UpdateAt tr.projAC w c s ℓ) :
    (tr.state w (c + 1)).ac.locks =
      (AC.updateConfirmation sp (tr.state w c).ac ℓ.frame (tr.time c) s).locks := by
  have hd := run.time_nonneg c
  have hm := run.time_mono
  have hr := run.upTo hd
  have hst1 : (tr.upTo (tr.time c)).state w (c + 1) = tr.state w (c + 1) :=
    Trace.upTo_state tr w fun _ hk' => hm (Nat.lt_succ_iff.1 hk')
  have h := AC.state_after_update (acRun.upTo hd).localRun hw
    ((AC.upTo_updateAt hm).mpr ⟨le_rfl, hu⟩)
  rw [← RunTrace.upTo_projAC, projAC_stateWith hr.toLocalRun hw (c + 1),
    projAC_stateWith hr.toLocalRun hw c, hst1, RunTrace.upTo_state_of_le hm le_rfl] at h
  rw [h]
  rfl

/-- **O1 at an update within `b`**: the first update of slot `s` of a holder, at a time
`≤ b`, has root cover, or stores a lock of slot `s` on a block of its frame above `C`. -/
theorem armed_lock_formed_with {ini}
    (run : Consensus.Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (calendar : TickCalendar labels)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (hU : Coherent (tr.HonestBlocksAt H)) {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    {ΔF b b' : Time} (store : Generic.HeldStoreGeometry b tr H) (hinv : SleepyInvariantUpTo tr H b)
    (hsync : SleepyServiceBefore tr H ΔF b)
    (hBK : CommitteeBoundsFrom tr H K 0 b')
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {σ : Nat} (hC : OriginWithin tr H C σ b)
    (hCU : C ∈ tr.HonestBlocksAt H) (hCg : C.root ≠ sp.genesisRoot)
    {w : Fin sp.n} {a z : Time} (hw : w ∈ H z) (hzb : z ≤ b')
    (haw : ∀ u, a ≤ u → u ≤ z → tr.awake w u)
    {s : Nat} (hks : sp.k ≤ s) (hσs : σ + sp.k ≤ s)
    (ha : a ≤ sp.ts ((s : Int) - sp.k + 1)) (hsz : sp.ts s + 6 * sp.Δ ≤ z)
    (hsb : sp.ts s + 6 * sp.Δ ≤ b) :
    ∃ c ℓ, AC.UpdateAt tr.projAC w c s ℓ ∧
      (Anc (tr.HonestBlocksAt H) C (tr.state w c).fg.F ∨
        ∃ L f, L ∈ ℓ.frame.tree ∧ ℓ.frame.Anc C L ∧
          (⟨L.root, s, f, s + sp.k⟩ : AC.Lock) ∈ (tr.state w (c + 1)).ac.locks) := by
  have hΔ := sp.toParams.hΔ
  have hk2 := sp.two_le_k
  obtain ⟨c, ℓ, hu, -, -, hP⟩ := armed_first_update_with run calendar acRun hU store hKB hinv hsync
    hBK hC hw hzb haw hks hσs ha hsz (by linarith) hsb
  have htc : tr.time c = sp.ts s + 6 * sp.Δ := hu.2.2.1
  have hwc : w ∈ H (tr.time c) := run.antitone (htc ▸ hsz) hw
  have hd := run.time_nonneg c
  have hi : ∀ k < c, tr.time k ≤ tr.time c := fun k hk => run.time_mono hk.le
  have hcb : tr.time c ≤ b := htc ▸ hsb
  refine ⟨c, ℓ, hu, ?_⟩
  have hFt := (store.cache w c _ hd hcb hi hwc).1
  have hgF := SleepyKernel.genesis_anc_at store hd hcb hi hwc hFt
  rcases SleepyKernel.chain_compatible hU hinv.origins_compatible hCU
      (SleepyKernel.mem_honestBlocksAt run hwc hFt) hgF.1
      (SleepyKernel.genesis_anc_of_originWithin run store hC) hgF.2 (Or.inr ⟨C, σ, hC, .refl⟩)
      (onOriginChainWithin_iff.1 (hinv.caches w c _ hd hi hcb hwc).1) with hCF | hFC
  · exact Or.inl hCF
  obtain ⟨hCt, D, hD, hCD, -, hrows⟩ := hP hFC
  obtain ⟨hΦ, -⟩ := SleepyKernel.frameIn_at run acRun hwc hu.1
  have hcand : ℓ.frame.AncestorCandidate C := by
    rw [SleepyKernel.frame_of_projAC_at run hwc hu.1] at hCt ⊢
    exact hinv.viable w c _ hd hi hcb hwc C σ hC hCt
  obtain ⟨L, f, hL, hCL, hl⟩ := AC.updateConfirmation_slow_lock_effective hΦ hD
    (SleepyKernel.result_not_vetoed_at run hU store hinv hwc hu hcb hD) hCt hCg hCD hrows
    (by rw [htc, AC.update_slot]; omega) hcand
  exact Or.inr ⟨L, f, hL, hCL, (locks_after_update_with run acRun hwc hu).symm ▸ hl⟩

/-- **O1 at the cover gate**: the first update of slot `s` of a holder, whose slot's
votes are delivered by `t_s + 2Δ ≤ b` but which may itself be after `b`. Given (F), (VA) when
`Σ.F ⪯ C`, and (N) for the `Hold` votes of slot `s + 1` before it, it has root cover or stores a
lock of slot `s` and expiry `s + k` above `C`. The opponents `Opp` hold the validators
compromised by the update's time `t_s + 6Δ`; a slot-`(s + 1)` caster honest then is in `Hold` or
`Opp`. On any execution law with a tick calendar and store geometry through the update. -/
theorem armed_lock_cover_with {ini}
    (run : Consensus.Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (calendar : TickCalendar labels)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (hU : Coherent (tr.HonestBlocksAt H)) {hor : Time} (store : Generic.HeldStoreGeometry hor tr H)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    {ΔF b b' : Time} (hinv : SleepyInvariantUpTo tr H b) (hsync : SleepyServiceBefore tr H ΔF b)
    (hBK : CommitteeBoundsFrom tr H K 0 b')
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {σ : Nat} (hC : OriginWithin tr H C σ b)
    (hCg : C.root ≠ sp.genesisRoot)
    {w : Fin sp.n} {a z : Time} (hw : w ∈ H z) (hzb : z ≤ b')
    (haw : ∀ u, a ≤ u → u ≤ z → tr.awake w u)
    {s : Nat} (hks : sp.k ≤ s) (hσs : σ + sp.k ≤ s)
    (ha : a ≤ sp.ts ((s : Int) - sp.k + 1)) (hsz : sp.ts s + 6 * sp.Δ ≤ z)
    (hsb : sp.ts s + 2 * sp.Δ ≤ b) (hsh : sp.ts s + 6 * sp.Δ ≤ hor)
    (Hold Opp : Set (Fin sp.n)) (hF : (H (sp.ts s + 6 * sp.Δ))ᶜ ⊆ Opp)
    (hopp : 2 * (K.committee (s + 1) ∩ Opp).ncard < sp.committeeSize)
    (hcast : ∀ x j e, HVoteAt tr H x j e → x ∈ H (sp.ts s + 6 * sp.Δ) → e.msg.slot = s + 1 →
      tr.time j ≤ sp.ts s + 6 * sp.Δ → x ∈ Hold ∨ x ∈ Opp) :
    ∃ c ℓ, AC.UpdateAt tr.projAC w c s ℓ ∧ (∀ k < c, ∀ ℓ', ¬ AC.UpdateAt tr.projAC w k s ℓ') ∧
      (Compatible (tr.HonestBlocksAt H) (tr.state w c).fg.F C →
        (Anc (tr.HonestBlocksAt H) (tr.state w c).fg.F C → ℓ.frame.AncestorCandidate C) →
        (∀ x ∈ Hold, ∀ j e, HVoteAt tr H x j e → e.msg.slot = s + 1 → j < c →
          AC.VoteExtends (tr.HonestBlocksAt H) e.msg C) →
        Anc (tr.HonestBlocksAt H) C (tr.state w c).fg.F ∨
        ∃ L f, ℓ.frame.Anc C L ∧
          (⟨L.root, s, f, s + sp.k⟩ : AC.Lock) ∈ (tr.state w (c + 1)).ac.locks) := by
  have hk2 := sp.two_le_k
  obtain ⟨c, ℓ, hu, hfirst, hnr, hP⟩ := armed_first_update_with run calendar acRun hU store hKB hinv
    hsync hBK hC hw hzb haw hks hσs ha hsz hsb hsh
  have htc : tr.time c = sp.ts s + 6 * sp.Δ := hu.2.2.1
  have hwc : w ∈ H (tr.time c) := run.antitone (htc ▸ hsz) hw
  refine ⟨c, ℓ, hu, hfirst, fun hFcomp hVA hN => ?_⟩
  rcases hFcomp with hFC | hCF
  swap
  · exact Or.inl hCF
  obtain ⟨hCt, D, hD, hCD, hsupp, hrows⟩ := hP hFC
  obtain ⟨hΦ, -⟩ := SleepyKernel.frameIn_at run acRun hwc hu.1
  have hτs := (AC.ts_lt_iff sp).2 (show (s : Int) - sp.k + 1 < s by omega)
  have hveto := cover_gate_veto_above_with run acRun hU hKB hinv hwc hu hfirst hD hCD hsupp hsb
    (fun r hr hrr => (hnr r hr hrr).trans_lt hτs) Hold Opp (htc ▸ hF) hopp
    (fun x j e hv hx hs hj => hcast x j e hv (htc ▸ hx) hs (htc ▸ run.time_mono hj.le)) hN
  have hnvC := AC.not_conflictsWithLock_of_forall fun W hW =>
    (Classical.em (Compatible ℓ.frame.tree D W)).elim (compatible_of_anc_left hΦ.coherent hCD)
      fun h => Or.inl (hveto W hW h)
  obtain ⟨L, -, hCL, hl⟩ := AC.updateConfirmation_slow_lock_effective_of hΦ hD hnvC hCt hCg
    hCD hrows (by rw [htc, AC.update_slot]; omega) (hVA hFC)
  exact Or.inr ⟨L, false, hCL, (locks_after_update_with run acRun hwc hu).symm ▸ hl⟩

end Consensus.Goldilocks.Compose.Growing

end

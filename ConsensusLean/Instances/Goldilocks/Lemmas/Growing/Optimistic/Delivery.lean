module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.CompatibleSides
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Optimistic.Locks
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Relay
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.LocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.ServedSteps
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Timing
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Pool
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Engine.ArmingSteps
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.StockGeometry

public section

/-! # Optimistic inclusion: the votes reach the optimistic check before `t_p + 2Δ`

A node `y` honest at `t_p + 2Δ` and awake on `[t_p, t_p + 2Δ]` holds, before `t_p + 2Δ`, every
slot-`p` vote of a validator honest at `t_p + 2Δ` (`vote_point_at`): the message service at
`y`'s tick at `t_p + 2Δ` puts the vote in `y`'s pool there; the cut at which `y` first admitted it
(a receipt or `y`'s own emission) is an optimistic check point whose state holds it, at a time
in `[t_p, t_p + 2Δ)` (no non-restart call precedes the tick at its time), and `y`'s pool keeps it
until `t_p + 2Δ` (no restart while `y` is awake).

Likewise for the proposal `P` (`proposal_point_at`): every call of `y` through `t_p + 2Δ` has
`Σ.F ⪯ P` (S1 and the slot bound), so the acceptance relay brings `P`, accepted by its proposer at
`t_p`, to `y` by `t_p + Δ`; that `on_block` call is an optimistic check point holding `P` in its
frame, and so does every later call of `y` before `t_p + 2Δ`.

Every step is proved. -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Vote Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ΔF : Time} {proposer : Nat → Fin sp.n}

/-- A node honest at `z = t_s + 2Δ` and awake on `[t_s, z]` has an AC call at `z`, and its deadline
at a cut by `z` for a message sent at `τ ≥ t_s` is at most `τ + Δ` (its restarts by then are at or
before `t_s`). -/
private theorem call_and_deadline {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    {s : Nat} {y : Fin sp.n} (hy : y ∈ H (sp.ts s + 2 * sp.Δ))
    (haw : ∀ u, sp.ts s ≤ u → u ≤ sp.ts s + 2 * sp.Δ → tr.awake y u) :
    (∃ c ℓ, tr.projAC.CallAt y c ℓ ∧ tr.time c = sp.ts s + 2 * sp.Δ) ∧
      ∀ c τ, tr.time c ≤ sp.ts s + 2 * sp.Δ → sp.ts s ≤ τ →
        tr.projAC.deadline y c τ ≤ τ + sp.Δ := by
  have hΔ := sp.toParams.hΔ
  have h0 := ts_natCast_nonneg (sp := sp) s
  constructor
  · obtain ⟨c, hT⟩ := hrun.tick_of_awake y _ hy (by linarith)
      ⟨4 * (s : Int) + 2, by simp only [ACParams.ts]; ring⟩ (haw _ (by linarith) le_rfl)
    obtain ⟨ℓ, hc, -, ht⟩ := tickAt_acCall hT
    exact ⟨c, ℓ, hc, ht⟩
  · intro c τ hc hτ
    have h := Compose.ac_deadline_le_of_restarts (T := tr.projAC) (c := c) (a := sp.ts s)
      (fun r hr hrr => restart_le_of_awakeOn_at hrun hy haw le_rfl (by linarith) h0
        ⟨4 * (s : Int), by simp only [ACParams.ts]; ring⟩ (projAC_restartAt.1 hrr)
        ((hrun.time_mono hr).trans hc)) τ
    rwa [max_eq_left hτ] at h

/-- **B2v: a vote reaches the optimistic check before `t_p + 2Δ`.** For `y` honest at
`t_p + 2Δ ≤ b` and awake on `[t_p, t_p + 2Δ]`, a slot-`p` vote of a validator honest at
`t_p + 2Δ` is in the slot-`p` pool of an optimistic check point of `y` at a time in
`[t_p, t_p + 2Δ)`, and in `y`'s slot-`p` pool at every later cut before `t_p + 2Δ`. -/
theorem vote_point_at {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {b : Time} (hsync : SleepyServiceBefore tr H ΔF b) {p : Nat}
    (hpb : sp.ts p + 2 * sp.Δ ≤ b) {y : Fin sp.n} (hy : y ∈ H (sp.ts p + 2 * sp.Δ))
    (hw : ∀ d, sp.ts p ≤ d → d ≤ sp.ts p + 2 * sp.Δ → tr.awake y d ∧ tr.JoinedAt y d)
    {x : Fin sp.n} (hx : x ∈ H (sp.ts p + 2 * sp.Δ)) {j : Nat}
    {e : AC.Em sp (List (FG.Att sp.n))} (he : HVoteAt tr H x j e) (hes : e.msg.slot = p) :
    ∃ k ℓ A, AC.OptimisticPoint tr.projAC y k ℓ A ∧ sp.ts p ≤ tr.time k ∧
      tr.time k < sp.ts p + 2 * sp.Δ ∧ e.msg ∈ A.pool p ∧
      ∀ m, k < m → tr.time m < sp.ts p + 2 * sp.Δ → e.msg ∈ (tr.state y m).ac.pool p := by
  have hΔ := sp.toParams.hΔ
  set d := sp.ts p + 2 * sp.Δ with hd
  have hp0 : (0 : Time) ≤ sp.ts p := ts_natCast_nonneg p
  have hd0 : 0 ≤ d := by linarith
  have hm := hrun.time_mono
  have hac := acRun_upTo hrun hnc hd0
  have hr := hac.localRun
  have haw : ∀ u, sp.ts p ≤ u → u ≤ d → tr.awake y u := fun u h1 h2 => (hw u h1 h2).1
  -- the vote's cast
  obtain ⟨hxj, ℓx, hcx⟩ := hVoteAt_iff.1 he
  obtain ⟨htj0, htj1⟩ := cast_time_at hrun hnc hxj hcx
  rw [hes] at htj0 htj1
  -- `y`'s call at `d`
  obtain ⟨⟨jc, ℓc, hcc, hjc⟩, hdl'⟩ := call_and_deadline hrun hy haw
  have hdl : ∀ k ≤ jc, tr.projAC.deadline y k (tr.time j) ≤ d := fun k hk =>
    (hdl' k _ ((hm hk).trans hjc.le) htj0).trans (by linarith)
  have hserv := hsync.message x j e.msg (hrun.antitone (by linarith) hx)
    ⟨ℓx, hcx.1, Or.inl ⟨e, hcx.2, rfl⟩⟩ (hrun.time_nonneg j) y jc ℓc (hjc ▸ hy) hcc
    ((hdl jc le_rfl).trans hpb) (hjc ▸ hdl jc le_rfl)
  -- the uniqueness of the validator's slot-`p` pool vote
  obtain rfl : e.msg.val = x := (castAt_spec_at hrun hnc hxj hcx).1
  have huniq : ∀ c, ∀ w ∈ ((tr.projAC.upTo d).state y c).pool p, w.val = e.msg.val → w = e.msg := by
    intro c w hw hwx
    obtain ⟨j', -, e', hv', rfl⟩ := hac.honest.pool_vote y hy c p w hw (hwx ▸ hx)
    have hs := AC.state_pool_slot sp hr hrun.vstart hy c p _ hw
    obtain ⟨hjd, hv'⟩ := AC.upTo_voteAt.mp hv'
    rw [hwx] at hv'
    rw [(one_vote_per_slot_at hrun hnc (hVoteAt_iff.2 ⟨hrun.antitone hjd hx, hv'⟩) he
      (hs.trans hes.symm)).2]
  -- a processing of the vote by `y` in `[t_p, d)`
  obtain ⟨k, hkp, hk0, hk1⟩ : ∃ k, ACTrace.ProcessAt (tr.projAC.upTo d) y k e.msg ∧
      sp.ts p ≤ tr.time k ∧ tr.time k < d := by
    rcases (AC.messageServedBefore_iff _ _ _ _).1 hserv with ⟨k, hkj, hτk, ⟨ℓ, hc, hl⟩, hkd⟩ | hret
    · have hkd' := lt_of_lt_of_le hkd (hdl k hkj)
      exact ⟨k, ⟨ℓ, (Trace.upTo_callAt _).2 ⟨hkd'.le, hc⟩, hl⟩, htj0.trans hτk, hkd'⟩
    obtain ⟨q, hq, hev, -⟩ := (AC.retainedBefore_iff _ _ _ _).1 hret
    have hst := Trace.upTo_state tr.projAC y (d := d)
      fun k hk => (hm (Nat.le_of_lt (hk.trans_le hq))).trans hjc.le
    rcases (AC.poolEvidenceBefore_iff _ _ _).1 hev with ⟨hv, hstamp⟩ |
        ⟨a, c, hac', hav, hcv, has, hcs, ⟨ha, -⟩, ⟨hc, -⟩⟩
    · rw [← hst] at hv hstamp
      obtain ⟨k, hkq, hsa, hks, hsl⟩ := AC.pool_origin_sent hr hrun.vstart hy q e.msg hv
      rw [hks] at hstamp
      have hkd : tr.time k < d :=
        lt_of_lt_of_le (WithTop.coe_lt_coe.1 (WithBot.coe_lt_coe.1 hstamp)) (hdl jc le_rfl)
      rw [← RunTrace.upTo_projAC] at hsa
      have hsrc := Compose.sendOrAdmit_forward_source (hrun.upTo hd0) hy hsa
      refine ⟨k, ?_, ?_, hkd⟩
      · rw [← RunTrace.upTo_projAC]
        rcases hsrc with ⟨ℓ, hc, e', he', hm'⟩ | ⟨⟨ℓ, hc, hl⟩, -⟩
        · exact ⟨ℓ, projAC_callAt.2 hc, Or.inr ⟨e', he', hm'⟩⟩
        · exact ⟨ℓ, projAC_callAt.2 hc, Or.inl hl⟩
      · rw [hes] at hsl
        exact (AC.ts_le_iff_le_slot sp (hrun.time_nonneg k) p).2 (by exact_mod_cast hsl)
    · rw [← hst] at ha hc
      rw [has, hes] at ha; rw [hcs, hes] at hc
      exact absurd ((huniq q a ha hav).trans (huniq q c hc hcv).symm) hac'
  -- its optimistic check point holds the vote
  have hks : sp.slot ((tr.projAC.upTo d).time k) = e.msg.slot :=
    (AC.CompatibleSides.slot_of_lt (t := tr.time k) hk0 (by linarith)).trans hes.symm
  have h1 : ((sp.slot ((tr.projAC.upTo d).time k) : Nat) : Int) - 1 ≤ e.msg.slot := by omega
  obtain ⟨ℓ, hcT, hl⟩ := hkp
  obtain ⟨A, hpt, hA⟩ : ∃ A, AC.OptimisticPoint (tr.projAC.upTo d) y k ℓ A ∧
      (e.msg ∈ A.pool e.msg.slot ∨
        e.msg.val ∈ AC.equivocators {w | w ∈ A.pool e.msg.slot}) := by
    rcases hl with hm' | ⟨e', he', hem⟩
    · exact ⟨_, ⟨hcT, Or.inl ⟨e.msg, hm', rfl⟩⟩, AC.admitVote_held _ _ _ h1 hks.ge⟩
    · rw [← hem] at h1 hks ⊢
      exact ⟨_, ⟨hcT, Or.inr (Or.inr ⟨e', he', rfl⟩)⟩, AC.admitVote_held _ _ _ h1 hks.ge⟩
  have hpost := AC.optimisticPoint_pool_post hr hy hpt p
  have hvA : e.msg ∈ A.pool p := by
    rw [hes] at hA
    rcases hA with h | ⟨a, ha, c, hc, hac', hav, hcv⟩
    · exact h
    · exact absurd ((huniq _ a (hpost ha) hav).trans (huniq _ c (hpost hc) hcv).symm) hac'
  obtain ⟨-, hpt'⟩ := (AC.upTo_optimisticPoint (tr := tr.projAC) (d := d) hm).1 hpt
  refine ⟨k, ℓ, A, hpt', hk0, hk1, hvA, fun m hkm hmd => ?_⟩
  -- no restart of `y` before `d`, so its pool keeps the vote
  have hnr : ∀ r, k + 1 ≤ r → r < m → ¬ ACTrace.RestartAt (tr.projAC.upTo d) y r := by
    intro r hr1 _ hrr
    obtain ⟨hrd, hrr⟩ := (ACTrace.upTo_restartAt (tr := tr.projAC)).1 hrr
    obtain ⟨u, -, hur, hnaw, hcalls⟩ :=
      hrun.sleep_of_restart y r (hrun.antitone hrd hy) (projAC_restartAt.1 hrr)
    have hku := hcalls k hr1 ⟨_, projAC_callAt.1 hpt'.1⟩
    exact hnaw (haw u (hk0.trans hku.le) (hur.le.trans hrd))
  have hv := AC.pool_mono hr hy (Nat.succ_le_of_lt hkm) hnr p (hpost hvA)
  rwa [Trace.upTo_state tr.projAC y fun _ hk' => (hm hk'.le).trans hmd.le,
    projAC_state_at hrun (hrun.antitone hmd.le hy)] at hv

/-- **B2P: the proposal reaches the optimistic check before `t_s + 2Δ`.** For the proposal `P` of
slot `s` by a proposer honest at `t_s + Δ` and `y` honest at `t_s + 2Δ`
and awake on `[t_s, t_s + 2Δ]`: `y` receives `P` (an `on_block` optimistic check point) at a time
in `[t_s, t_s + 2Δ)`, and `P` is in the frame of every later call of `y` before `t_s + 2Δ`. -/
theorem proposal_point_at {ini}
    (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {b : Time} (hb0 : 0 ≤ b) (hsync : SleepyServiceBefore tr H ΔF b)
    (hF : FaultyFail tr H b) (hinv : SleepyInvariantUpTo tr H b) {p : Fin sp.n} {k : Nat}
    {P : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat} (hp : p ∈ H (sp.ts s + sp.Δ))
    (hP : tr.ProposesAt p k P) (hPs : P.slot = s) (hsb : sp.ts s + 2 * sp.Δ ≤ b)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hBK : CommitteeBoundsFrom tr H K 0 b) {y : Fin sp.n} (hy : y ∈ H (sp.ts s + 2 * sp.Δ))
    (hw : ∀ d, sp.ts s ≤ d → d ≤ sp.ts s + 2 * sp.Δ → tr.awake y d ∧ tr.JoinedAt y d) :
    ∃ k ℓ A, AC.OptimisticPoint tr.projAC y k ℓ A ∧ sp.ts s ≤ tr.time k ∧
      tr.time k < sp.ts s + 2 * sp.Δ ∧ P ∈ ℓ.frame.tree ∧
      ∀ m ℓ', k < m → tr.time m < sp.ts s + 2 * sp.Δ → tr.projAC.CallAt y m ℓ' →
        P ∈ ℓ'.frame.tree := by
  have hΔ := sp.toParams.hΔ
  set d := sp.ts s + 2 * sp.Δ with hd
  have hp0 : (0 : Time) ≤ sp.ts s := ts_natCast_nonneg s
  have hd0 : 0 ≤ d := by linarith
  have hm := hrun.time_mono
  have haw : ∀ u, sp.ts s ≤ u → u ≤ d → tr.awake y u := fun u h1 h2 => (hw u h1 h2).1
  have htk : tr.time k = sp.ts s := by rw [hP.2.2, sp.slotTime_eq, hPs]; rfl
  have hpk : p ∈ H (tr.time k) := hrun.antitone (by rw [htk]; linarith) hp
  have hPU := proposal_honest_at hrun hnc hpk hP
  -- every call of `y` through `d` has `Σ.F ⪯ P`
  have hF : ∀ i ℓ, tr.time i ≤ d → tr.projAC.CallAt y i ℓ →
      Anc (tr.HonestBlocksAt H) ℓ.frame.F P := by
    intro i ℓ hi hc
    have hsl : sp.slot (tr.time i) ≤ s := (AC.slot_mono sp (hrun.time_nonneg i) hi).trans_eq
      (AC.CompatibleSides.slot_of_lt (by linarith) (by linarith))
    have hyi := hrun.antitone hi hy
    have hFU : (tr.state y i).fg.F ∈ tr.HonestBlocksAt H :=
      mem_honestBlocksAt hrun hyi ((SleepyKernel.stock_geometry hrun hnc b).cache y i _
        (hrun.time_nonneg i) (hi.trans hsb) (fun q hq => hm hq.le) hyi).1
    rw [frame_of_projAC_at hrun hyi hc]
    exact frame_F_anc_of_compatible hrun hnc hPU hPs hyi hc (by omega)
      ((hinv.caches_at_cut hrun hb0 hyi fun q hq => (hm hq.le).trans (hi.trans hsb)
        ).1.compatible_of_origins hrun hnc hPU (proposal_compatible_origins_at hrun hnc hsync hF
          hinv hp hP hPs (by linarith) hKB hBK) hFU).symm
  obtain ⟨⟨jc, ℓc, hcc, hjc⟩, hdl'⟩ := call_and_deadline hrun hy haw
  -- `P` is accepted by its proposer at `t_s`, at the AC cut after the block
  obtain ⟨ℓ', hc', hcall', ht'⟩ := Growing.LocalRun.accept_next hrun.toLocalRun hpk
    (Growing.LocalRun.accept_of_proposesAt hrun.toLocalRun hnc hrun.genesis_root_ok
      (fun y => requirements_from sp (hrun.vstart y)) hpk hP).1
  have hk1 : tr.time (k + 1) = sp.ts s := ht'.trans htk
  have hdl : ∀ c ≤ jc, tr.projAC.deadline y c (tr.time (k + 1)) ≤ sp.ts s + sp.Δ := fun c hc =>
    hk1 ▸ hdl' c _ ((hm hc).trans hjc.le) hk1.ge
  have hdjc := hdl jc le_rfl
  obtain ⟨k', hk', hAz, hlt⟩ := hsync.acRelay p (k + 1) P (ht'.symm ▸ hpk)
    ⟨ℓ', projAC_callAt.2 hc', hcall'⟩ (hrun.time_nonneg _) y jc ℓc (hjc ▸ hy) hcc
    (by linarith) (by linarith) (hF jc ℓc hjc.le hcc)
  have hk'd : tr.time k' < d := by have := hdl k' hk'; linarith
  obtain ⟨ℓk, hck, hcallk⟩ := id hAz
  have hPk : P ∈ ℓk.frame.tree := mem_tree_of_acceptAt_at hrun hnc (hrun.antitone hk'd.le hy)
    hAz le_rfl hck (hF k' ℓk hk'd.le hck)
  have hk0 : sp.ts s ≤ tr.time k' := by
    have h := frame_slot_le_at hrun hnc (hrun.antitone hk'd.le hy) hck P hPk
    rw [hPs] at h
    exact (AC.ts_le_iff_le_slot sp (hrun.time_nonneg k') s).2 (by exact_mod_cast h)
  exact ⟨k', ℓk, _, ⟨hck, Or.inr (Or.inl ⟨P, hcallk, rfl⟩)⟩, hk0, hk'd, hPk,
    fun m ℓm hkm hmd hcm => mem_tree_of_acceptAt_at hrun hnc (hrun.antitone hmd.le hy) hAz hkm.le
      hcm (hF m ℓm hmd.le hcm)⟩

end Consensus.Goldilocks.Compose.Growing

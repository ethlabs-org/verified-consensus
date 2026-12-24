module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Chain
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Provenance
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Compare
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transfer
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.PivotBase
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.FrameFrozen
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.ProposalCall
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Transfer
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Relay
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Kernel.SuffixRelay
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.ProposalCore
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Opponents
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Core.Counting

public section

/-! # The relay of honest heads to an honest proposer, over selected execution

The selected-execution kernels of `Growing/Sleepy/Service/PivotOld`: a message or block of a node
honest then reaches the proposer of slot `s` under the service from `a`, and the children towards
a supported held block win the proposal walk. The run is any selected `GoldilocksRunWith` with an
AC projection run; the stock versions are instances. -/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams Vote Payload)

variable {sp : ACParams}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ini : Fin sp.n → (goldilocksNode sp).State} {ΔF : Time}

/-- The proposer's restarts up to its proposal are at or before `t_{s−1}`. -/
theorem proposal_call_restarts_with
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {p : Fin sp.n} {i : Nat} (hp : p ∈ H (tr.time i))
    {ℓp : ACLabel (goldilocksNode sp)} {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    {pay : Payload sp.n} (hc : tr.projAC.CallAt p i ℓp) (hcall : ℓp.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay)) :
    ∀ c ≤ i, tr.projAC.RestartAt p c →
      tr.projAC.time c ≤ sp.ts ((sp.slot (tr.time i) : Int) - 1) := by
  have hm := run.time_mono
  intro c hci hrc
  exact ServiceKernel.proposal_call_restarts (acRun.upTo (run.time_nonneg i)).localRun hp
    ((Trace.upTo_callAt_of_le _ le_rfl).mpr hc) hcall
    (by rw [Trace.upTo_state tr.projAC p fun _ hk => hm hk.le]; exact hd) c hci
    ((ACTrace.upTo_restartAt (tr := _)).mpr ⟨hm hci, hrc⟩)

/-- **A block accepted by `t_{s−1} + 2Δ` by a node honest then reaches the proposer** of slot
`s`, under the service from `a` with its catch-up before `a + κ ≤ max (t_{s−1} + 3Δ) 0`
(`SleepyServiceFrom`; at `a + κ ≤ 0` no acceptance is before `a`; the proposer awake since its
last restart at or before `t_{s−1}`): when the proposer's `Σ.F` is below it, it is in the
proposal's frame, accepted before `t_{s−1} + 3Δ`. An
acceptance from `a` on is relayed; an older one is caught up before `a + κ`. -/
private theorem proposer_relay_from_with
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini) {a κ b : Time}
    (hsync : SleepyServiceFrom tr H ΔF a κ b)
    (store : Generic.HeldStoreGeometry b tr H)
    {p : Fin sp.n} {s i : Nat} (hp : p ∈ H (tr.time i))
    {ℓp : ACLabel (goldilocksNode sp)} {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    {pay : Payload sp.n} (hc : tr.projAC.CallAt p i ℓp) (hcall : ℓp.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts s) (hb : tr.time i ≤ b)
    (hκ : a + κ ≤ max (sp.ts ((s : Int) - 1) + 3 * sp.Δ) 0)
    {x : Fin sp.n} {B : AC.Blk sp.n (List (FG.Att sp.n))} (hB : B ∈ tr.HonestBlocksAt H)
    (hacc : B.root = sp.genesisRoot ∨ ∃ kx, x ∈ H (tr.time kx) ∧ tr.projAC.AcceptAt x kx B ∧
      tr.projAC.time kx ≤ sp.ts ((s : Int) - 1) + 2 * sp.Δ)
    (hFB : Anc (tr.HonestBlocksAt H) ℓp.frame.F B) :
    B ∈ ℓp.frame.tree ∧ AC.AcceptedBefore tr.projAC p B (sp.ts ((s : Int) - 1) + 3 * sp.Δ) := by
  have hU := acRun.localRun.coherent
  have hΔ := sp.toParams.hΔ
  rcases hacc with hg | ⟨kx, hx, hacc, hkxt⟩
  · have hF := (frameIn_at run acRun hp hc).1.rooted.1
    have hFt := hF
    rw [frame_of_projAC_at run hp hc] at hFt
    obtain ⟨hGU, hGF⟩ := genesis_anc_at store (run.time_nonneg i) hb
      (fun _ hk => run.time_mono hk.le) hp hFt.1
    obtain rfl := hU.1 hB hGU hg
    rw [← frame_of_projAC_at run hp hc] at hGF
    exact ⟨Anc.antisymm hU hFB hGF ▸ hF, Or.inl hg⟩
  have hts : sp.ts (s : Int) = sp.ts ((s : Int) - 1) + 4 * sp.Δ := by
    simp only [ACParams.ts]; ring
  by_cases hka : a ≤ tr.time kx
  · obtain ⟨hdl, hdi⟩ := proposal_relay_deadline (T := tr.projAC) hti
      (proposal_call_restarts_with run acRun hp hc hcall hd) hkxt
    obtain ⟨k', hk'i, hAp, hk't⟩ := hsync.acRelay x kx B hx hacc hka
      p i ℓp hp hc (hdi.trans hb) hdi hFB
    exact ⟨mem_tree_of_acceptAt_at run acRun hp hAp hk'i hc hFB,
      Or.inr ⟨k', hAp, hk't.trans_le (hdl k' hk'i)⟩⟩
  · have hκ' : a + κ ≤ sp.ts ((s : Int) - 1) + 3 * sp.Δ := (le_max_iff.1 hκ).resolve_right
      (by linarith only [hsync.kappa, run.time_nonneg kx, lt_of_not_ge hka])
    obtain ⟨k', hk'i, hAp, hk't⟩ := hsync.acOld x kx B hx hacc (lt_of_not_ge hka)
      p i ℓp hp hc (by linarith only [hκ', hti, hts, hΔ]) hFB
    exact ⟨mem_tree_of_acceptAt_at run acRun hp hAp hk'i.le hc hFB,
      Or.inr ⟨k', hAp, hk't.trans_le hκ'⟩⟩

/-- **The head of a vote of a slot before `s`, cast by a node honest then, reaches the proposer**
of slot `s`: its voter accepted it (or it is genesis) by `t_{s−1} + Δ`, and
`proposer_relay_from_with`, under the service from `a` with its catch-up before
`a + κ ≤ max (t_{s−1} + 3Δ) 0`. -/
theorem proposer_accepts_head_from_with
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini) {a κ b : Time}
    (hsync : SleepyServiceFrom tr H ΔF a κ b)
    (store : Generic.HeldStoreGeometry b tr H)
    {p : Fin sp.n} {s i : Nat} (hp : p ∈ H (tr.time i))
    {ℓp : ACLabel (goldilocksNode sp)} {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    {pay : Payload sp.n} (hc : tr.projAC.CallAt p i ℓp) (hcall : ℓp.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts s) (hb : tr.time i ≤ b)
    (hκ : a + κ ≤ max (sp.ts ((s : Int) - 1) + 3 * sp.Δ) 0)
    {x : Fin sp.n} {j : Nat} {e : AC.Em sp (List (FG.Att sp.n))}
    (hv : HVoteAt tr H x j e) (hes : e.msg.slot + 1 ≤ s)
    {Hd : AC.Blk sp.n (List (FG.Att sp.n))} (hHd : Hd ∈ tr.HonestBlocksAt H)
    (hHdr : Hd.root = e.msg.head) (hFHd : Anc (tr.HonestBlocksAt H) ℓp.frame.F Hd) :
    Hd ∈ ℓp.frame.tree ∧ AC.AcceptedBefore tr.projAC p Hd (sp.ts ((s : Int) - 1) + 3 * sp.Δ) ∧
      Hd.slot ≤ e.msg.slot := by
  have hΔ := sp.toParams.hΔ
  obtain ⟨hx, ℓx, hcx, hex⟩ := hVoteAt_iff.1 hv
  obtain ⟨⟨Hd', hHd't, hHd'r, -⟩, hjt⟩ := cast_head_fcRoot_at run acRun hx ⟨hcx, hex⟩
  obtain rfl : Hd' = Hd := acRun.localRun.coherent.1
    ((frameIn_at run acRun hx hcx).2 hHd't) hHd (hHd'r.trans hHdr.symm)
  have hts : sp.ts (e.msg.slot : Int) ≤ sp.ts ((s : Int) - 1) := (AC.ts_le_iff sp).2 (by omega)
  obtain ⟨h1, h2⟩ := proposer_relay_from_with run acRun hsync store hp hc hcall hd hti hb hκ hHd
    ((frame_anc_accepted_at run acRun hx hcx hHd't .refl).imp_right fun ⟨kx, hkx, hacc⟩ =>
      ⟨kx, run.antitone (run.time_mono hkx) hx, hacc,
        (run.time_mono hkx).trans (by linarith only [hjt, hts, hΔ])⟩) hFHd
  exact ⟨h1, h2, (castAt_spec_at run acRun hx ⟨hcx, hex⟩).2.1 ▸
    frame_slot_le_at run acRun hx hcx _ hHd't⟩

/-- **The children towards a supported held block win the proposal walk**, under the service
from `a ≤ t_{s−1}` with its catch-up before `a + κ ≤ max (t_{s−1} + 3Δ) 0` and the counts from
`σ₀ ≤ s − 1`: at every block `X` (of the full viable tree, with the proposal's slot-`(s−1)` pool
view `pay`), a viable child `Cx` of `X` below a block `O` held by the proposer is the best eligible
child, when every slot-`(s−1)` vote by a node honest at it extends `O`, or `O` is an optimistic
origin of label `s − 1`. Counted at the proposer's cut, `d = t_s`, inside the slot-`(s−1)`
committee `K (s − 1)`: a validator honest at `d` has one vote in the pool
(`AC.honest_not_equivocator_proposal`), the others are members of `K (s − 1)` in `(H d)ᶜ` (P). In
the first case every such vote is relayed to the proposer (`AC.Growing.sync_window_before_forward`)
and resolved there (`proposer_accepts_head_from_with`), so the slot-`(s−1)` voters still honest at
`d` support `O` and outnumber `K (s − 1) ∩ (H d)ᶜ` (`faults_lt_voters`). For an optimistic origin
of label `s − 1`, its at least `3/4 · committeeSize` counted votes, all by members of `K (s − 1)`,
are relayed likewise, so each of its seats supports it or equivocates, against
`2 |K (s − 1) ∩ (H d)ᶜ| < committeeSize` (the slot count of `hBK`, `AC.isBest_of_cover`). -/
theorem proposal_best_toward_from_with
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini) {a κ b : Time}
    (hsync : SleepyServiceFrom tr H ΔF a κ b)
    (store : Generic.HeldStoreGeometry b tr H) (calendar : TickCalendar labels) {σ₀ : Nat}
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hBK : CommitteeBoundsFrom tr H K σ₀ b) {p : Fin sp.n} {s i : Nat} (hp : p ∈ H (tr.time i))
    {ℓp : ACLabel (goldilocksNode sp)} {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    {pay : Payload sp.n} (hc : tr.projAC.CallAt p i ℓp) (hcall : ℓp.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts s) (hb : tr.time i ≤ b) (hs0 : 0 < s) (hσ₀ : σ₀ + 1 ≤ s)
    (ha : a ≤ sp.ts ((s : Int) - 1)) (hκ : a + κ ≤ max (sp.ts ((s : Int) - 1) + 3 * sp.Δ) 0)
    {O : AC.Blk sp.n (List (FG.Att sp.n))} (hOt : O ∈ ℓp.frame.tree)
    (hO : (∀ x j e, HVoteAt tr H x j e → e.msg.slot + 1 = s → tr.time j ≤ b →
        AC.VoteExtends (tr.HonestBlocksAt H) e.msg O) ∨
      ∃ x k CV, x ∈ H (tr.time k) ∧ AC.OptimisticLockAt tr.projAC x k (s - 1) O CV) :
    ∀ X Cx : AC.Blk sp.n (List (FG.Att sp.n)),
      Cx ∈ ℓp.frame.viableTree ℓp.frame.tree → Cx.parent = some X.root → ℓp.frame.Anc Cx O →
      AC.IsBest sp (AC.headScore sp ℓp.frame (AC.View.ofLists pay) ((s : Int) - 1))
        {B | B ∈ ℓp.frame.viableTree ℓp.frame.tree ∧ B.parent = some X.root ∧
          AC.headEligible sp ℓp.frame (tr.time i) (AC.View.ofLists pay) ((s : Int) - 1) B}
        Cx := by
  intro X Cx hCx hpar hCxO
  have hU := acRun.localRun.coherent
  have hΔ := sp.toParams.hΔ
  obtain ⟨hΦ, hΦU⟩ := frameIn_at run acRun hp hc
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have hσ : (((s' + 1 : Nat) : Int) - 1) = (s' : Int) := by push_cast; ring
  have hκ' := hκ
  rw [hσ] at ha hκ' ⊢
  have hsi : sp.slot (tr.time i) = s' + 1 := AC.proposal_slot (tr := tr.projAC) hti
  have hts : sp.ts ((s' + 1 : Nat) : Int) = sp.ts (s' : Int) + 4 * sp.Δ := by
    simp only [ACParams.ts]; push_cast; ring
  have hrs := proposal_call_restarts_with run acRun hp hc hcall hd
  rw [hsi, hσ] at hrs
  -- the prefix through the proposal, where the payload is the proposer's slot-`(s−1)` view
  have hle : ∀ k < i, tr.time k ≤ tr.time i := fun _ hk => run.time_mono hk.le
  have hr := acRun.upTo (run.time_nonneg i)
  have hst : (tr.projAC.upTo (tr.time i)).state p i = tr.projAC.state p i :=
    Trace.upTo_state tr.projAC p hle
  have hc' := (Trace.upTo_callAt_of_le tr.projAC (d := tr.time i) le_rfl).mpr hc
  obtain ⟨-, hpay, -⟩ := AC.proposal_payload hd
  rw [hsi, hσ, ← hst] at hpay
  subst hpay
  have hsub := AC.ofLists_support_subset ((tr.projAC.upTo (tr.time i)).state p i) ℓp.frame s' ⊤
  have hvotes := AC.mem_proposalView_votes hr.localRun hr.vstart hp i s' ℓp.frame
  have hnoeq := fun w => AC.honest_not_equivocator_proposal hr hp i s' ℓp.frame (w := w)
  generalize hV : AC.View.ofLists (AC.voteViewList ((tr.projAC.upTo (tr.time i)).state p i)
    ℓp.frame s' ⊤) = V at hsub hvotes hnoeq ⊢
  have hVK : AC.voters V.votes ⊆ K.committee s' := by
    rintro w ⟨v, hv, rfl⟩
    exact hKB.hP.1 (tr.time i) p hp i hle s' v (hst ▸ (hvotes v).1 hv)
  -- a vote sent or admitted in `[t_{s−1}, t_{s−1} + 2Δ)` by a node honest then, with a head above
  -- `O` that the proposer accepted, supports `O` unless its validator equivocates
  have hheld : ∀ x kx v Hv, x ∈ H (tr.time kx) → tr.projAC.SendOrAdmit x kx v → v.slot = s' →
      sp.ts (s' : Int) ≤ tr.time kx → tr.time kx < sp.ts (s' : Int) + 2 * sp.Δ →
      Hv.root = v.head → Hv.slot ≤ s' → Anc (tr.HonestBlocksAt H) O Hv → Hv ∈ ℓp.frame.tree →
      AC.AcceptedBefore tr.projAC p Hv (sp.ts (((s' + 1 : Nat) : Int) - 1) + 3 * sp.Δ) →
      v.val ∈ AC.supporters ℓp.frame V s' O ∪ AC.equivocators V.votes := by
    intro x kx v Hv hx hsend hvs hk1 hk2 hHvr hHvs hOHv hHvt hacc
    by_cases heq : v.val ∈ AC.equivocators V.votes
    · exact Or.inr heq
    have hpool := AC.Growing.sync_window_before_forward acRun.localRun
      ⟨hsync.message, hsync.acRelay⟩ hx hsend (ha.trans hk1)
      (show tr.time kx + sp.Δ ≤ b by rw [hti, hts] at hb; linarith only [hk2, hb, hΔ]) hp hc
      (fun k' hk' hrk' => (hrs k' hk' hrk').trans hk1)
      (show tr.time kx + sp.Δ ≤ tr.time i by rw [hti, hts]; linarith only [hk2, hΔ])
      (fun t (ht1 : tr.time kx ≤ t) (ht2 : t < tr.time kx + sp.Δ) => by
        have := AC.slot_of_mem sp s' (hk1.trans ht1) (by rw [hts]; linarith only [ht2, hk2, hΔ])
        omega)
    rw [hvs, ← hst] at hpool
    rw [hσ] at hacc
    have hbs := blockStamp_lt_of_acceptedBefore_at run acRun hp hc hHvt hacc
      (fun k hk hrk => (hrs k hk hrk).trans_lt (by linarith only [hΔ]))
      (by rw [hti, hts]; linarith only [hΔ])
    subst hV
    exact Or.inl (AC.proposal_supporter hr.localRun hr.vstart hp hc' hvs
      (hpool.resolve_right fun h => heq (AC.equivocators_mono (fun u hu => (hvotes u).2 hu) h))
      hHvt hHvr hHvs (ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hΦU hOt hOHv hHvt)
      (by rw [hst]; exact hbs.trans (AC.etime_of_lt_top _)) heq)
  have hFO : Anc (tr.HonestBlocksAt H) ℓp.frame.F O := Anc.mono hΦU (hΦ.rooted.2 O hOt)
  rcases hO with hO | ⟨x, k, CV, hx, hOp⟩
  · -- an origin of label below `s − 1`: every honest slot-`(s−1)` vote extends it
    refine AC.isBest_of_majority hΦ hsub (fun B hB => hB.1)
      (SX := VotersAt tr H s' (tr.time i))
      (VX := VotersAt tr H s' (tr.time i) ∪ (K.committee s' ∩ (H (tr.time i))ᶜ))
      ?_ ?_ ?_ hCx hpar hCxO
    · rintro w hwS
      obtain ⟨hw, j, e, hv, hes⟩ := votersAt_iff.1 hwS
      obtain ⟨hwj, ℓw, hcw, hew⟩ := hVoteAt_iff.1 hv
      have hjt := (cast_head_fcRoot_at run acRun hwj ⟨hcw, hew⟩).2
      obtain ⟨hvw, hsj, -⟩ := castAt_spec_at run acRun hwj ⟨hcw, hew⟩
      rw [hes] at hjt hsj
      obtain ⟨Hd, hHd, hHdr, hOHd⟩ := hO w j e hv (by omega)
        (by rw [hti, hts] at hb; linarith only [hjt, hb, hΔ])
      obtain ⟨hHdt, hacc, hHds⟩ := proposer_accepts_head_from_with run acRun hsync store hp hc
        hcall hd hti hb hκ hv (by omega) hHd hHdr (hFO.trans hOHd)
      exact hvw ▸ (hheld w j e.msg Hd hwj ⟨ℓw, hcw, Or.inl ⟨e, hew, rfl⟩⟩ hes
        ((AC.ts_le_iff_le_slot sp (run.time_nonneg j) _).2 (by rw [← hsj]))
        (by linarith only [hjt, hΔ]) hHdr (hes ▸ hHds) hOHd hHdt hacc).resolve_right
          (hnoeq _ (hvw.symm ▸ hw))
    · rintro w ⟨v, hv, rfl⟩
      by_cases hw : v.val ∈ H (tr.time i)
      · have hvp := hst ▸ (hvotes v).1 hv
        obtain ⟨j, -, e, hve, rfl⟩ := pool_vote_at run acRun hp hvp hw
        exact Or.inl (votersAt_iff.2 ⟨hw, j, e, hve, state_pool_slot_at run acRun hp s' _ hvp⟩)
      · exact Or.inr ⟨hVK ⟨v, hv, rfl⟩, hw⟩
    · have := faults_lt_voters run calendar acRun hKB hBK (s := s') (d := tr.time i) (by omega)
        (by rw [hti, hts]; linarith only [hΔ]) hb (by rw [hti, hts]; linarith only [hΔ])
      have := Set.ncard_union_le (VotersAt tr H s' (tr.time i))
        (K.committee s' ∩ (H (tr.time i))ᶜ)
      omega
  · -- an optimistic origin of label `s − 1`: its counted votes
    rw [Nat.add_sub_cancel] at hOp
    have hW := writer_votes_at run acRun hx (Or.inr hOp)
    obtain ⟨ℓx, Ax, hpt, hslx, hsel, rfl⟩ := hOp
    have h34 := AC.optimisticSelect_pass hsel
    rw [hslx] at h34
    have hΦxU := (frameIn_at run acRun hx hpt.1).2
    refine AC.isBest_of_cover hΦ hsub (fun B hB => hB.1) (SX := AC.optimisticVoters sp Ax ℓx.frame
      s' O) ?_ (AC.cover_sdiff_lt
        (ProtocolBlocks.AC.cover_count (K.committee s') (hKB.hsize s') ?_ hVK
        (F := (H (tr.time i))ᶜ) ?_ h34 (hBK.two_of_slotK (by omega)
          (by rw [hti, hts]; linarith only [hΔ]) hb (by rw [hti, hts]; linarith only [hΔ]))))
      hCx hpar hCxO
    · rintro u ⟨v, hvA, rfl, R, hR, hRr, hOR⟩
      obtain ⟨hvs, ⟨kx, hxkx, hsend, hk1, hk2⟩, Hv, hHv, hHvr, hOHv, hacc⟩ :=
        hW v ⟨hvA, R, hR, hRr, hOR⟩
      obtain rfl : R = Hv := hU.1 (hΦxU hR) hHv (hRr.trans hHvr.symm)
      obtain ⟨hRt, hacc'⟩ := proposer_relay_from_with run acRun hsync store hp hc hcall hd hti hb
        hκ hHv (by rw [hσ]; exact hacc.imp_right fun ⟨kx, hx, h, hk⟩ => ⟨kx, hx, h, hk.le⟩)
        (hFO.trans hOHv)
      exact hheld x kx v R hxkx hsend hvs hk1 hk2 hRr
        (hslx ▸ frame_slot_le_at run acRun hx hpt.1 R hR) hOHv hRt hacc'
    · rintro w ⟨v, hv, rfl, _⟩
      exact hKB.hP.2 x k ℓx Ax hx hpt s' v hv
    · rintro w hw
      refine ⟨hVK ?_, fun hwH => hnoeq w hwH hw⟩
      obtain ⟨v, hv, -, -, -, hvw, -⟩ := hw
      exact ⟨v, hv, hvw⟩

end Consensus.Goldilocks.Compose.Growing.SleepyKernel

end

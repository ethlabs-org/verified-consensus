module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.RecordLocks
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.HistoricalFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.OldOrigin
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.PivotBase
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.HistoricalProvenance
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.OriginSupport
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ReadPoint
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Locks

public section

/-! # Old-origin anchors over selected execution

Held locks and caches of a selected honest reader sit below actual origins written
before the reading cut. -/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams Payload)

variable {sp : ACParams}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ini : Fin sp.n → (goldilocksNode sp).State} {b : Time}

/-- An origin written before a cut by `t_s + Δ` of slot at most `s` is old for `s`, unless
it is an optimistic write of slot `s`: a regular origin of label `m` is written at
`t_m + 6Δ`, an optimistic one has the slot of its time. -/
theorem origin_before_cases
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    {s i : Nat} (hti : tr.time i ≤ sp.ts s + sp.Δ) (hsi : sp.slot (tr.time i) ≤ s)
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {m : Nat} (hC : Growing.OriginBefore tr H C m i) :
    OldOrigin tr H s C ∨ m = s ∧ ∃ x k CV, k < i ∧ x ∈ H (tr.time k) ∧
      AC.OptimisticLockAt tr.projAC x k s C CV := by
  obtain ⟨x, k, CV, hki, hx, hR | hOp⟩ := Growing.originBefore_iff.1 hC
  · obtain ⟨-, ⟨-, -, htk, -⟩, -⟩ := id hR
    exact Or.inl (oldOrigin_iff.2 ⟨x, k, m, CV, hx, Or.inl ⟨hR, ts_add_two_le (sp := sp)
      (htk.symm.trans_le ((run.time_mono hki.le).trans hti))⟩⟩)
  · obtain ⟨-, -, -, hsc, -⟩ := id hOp
    have hle : m ≤ s := hsc.symm.trans_le
      ((AC.slot_mono sp (run.time_nonneg k) (run.time_mono hki.le)).trans hsi)
    rcases hle.lt_or_eq with h | rfl
    · exact Or.inl (oldOrigin_iff.2 ⟨x, k, m, CV, hx, Or.inr ⟨hOp, by omega⟩⟩)
    · exact Or.inr ⟨rfl, x, k, CV, hki, hx, hOp⟩

/-- An origin written before an honest slot-`s` proposal at `t_s` is old for `s`, when no
historically honest optimistic write of slot `s` precedes the proposal. -/
theorem oldOrigin_of_before
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    {s i : Nat} (hti : tr.time i = sp.ts s)
    (hno : ∀ x k, x ∈ H (tr.time k) → k < i → ∀ C CV,
      ¬ AC.OptimisticLockAt tr.projAC x k s C CV)
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {m : Nat} (hC : Growing.OriginBefore tr H C m i) :
    OldOrigin tr H s C := by
  have hsi : sp.slot (tr.time i) = s := by
    rw [hti]
    simpa using (AC.slot_arithmetic sp s).1 0 (by omega)
  exact (origin_before_cases run (by rw [hti]; linarith [sp.toParams.hΔ]) hsi.le hC).resolve_right
    fun ⟨_, x, k, CV, hki, hx, hOp⟩ => hno x k hx hki C CV hOp

/-- **The anchor of an honest proposal is genesis or below an old origin**, over selected
execution: a live lock block of the walk sits below the proposer's stored lock, below an origin
written before the proposal (`Historical.lock_origin_before_at`); the finalized block is genesis
or below such an origin (`Historical.provenance_at`); both are old (`oldOrigin_of_before`). -/
private theorem proposal_anchor_old_with
    (facts : HistoricalFacts law labels b proposer dg H tr ini)
    {p : Fin sp.n} {s i : Nat} (hp : p ∈ H (tr.time i))
    {ℓp : ACLabel (goldilocksNode sp)} {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    {pay : Payload sp.n} (hc : tr.projAC.CallAt p i ℓp)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts s) (hib : tr.time i ≤ b)
    (hno : ∀ x k, x ∈ H (tr.time k) → k < i → ∀ C CV,
      ¬ AC.OptimisticLockAt tr.projAC x k s C CV) :
    d.start.root = sp.genesisRoot ∨
      ∃ O, OldOrigin tr H s O ∧ Anc (tr.HonestBlocksAt H) d.start O := by
  have run := facts.run
  obtain ⟨hΦ, hΦU⟩ := frameIn_at run facts.acRun hp hc
  obtain ⟨A₁, hA₁, hst, -⟩ := acProposal_walk hd
  rw [hst]
  rcases AC.getAnchor_mem_union (Φ := ℓp.frame) A₁ (tr.time i) with
    ⟨hL, l', ⟨l, hl, B, hB, hBr, -, rfl⟩, hlL⟩ | hf
  · right
    rw [← hΦ.coherent.1 (AC.viableAncestor_anc hΦ hB).1 hL hlL]
    rw [hA₁] at hl
    obtain ⟨l₁, hl₁, -, -, -, B₁, hB₁, hB₁r, B', hB', hB'r, hB'B₁⟩ :=
      ((AC.locks_move_back sp) _ ℓp.frame _ (tr.time i) hΦ).2.2 _ _ l hl
    obtain rfl : B' = B := hΦ.coherent.1 hB' hB (hB'r.trans hBr.symm)
    rw [projAC_state_at run hp] at hl₁
    obtain ⟨C, hC, hL₁C⟩ := Historical.lock_origin_before_at facts (run.time_nonneg i) hib
      (fun _ hk => run.time_mono hk.le) hp hl₁ (hΦU hB₁) hB₁r
    exact ⟨C, oldOrigin_of_before run hti hno hC,
      (Anc.mono hΦU ((AC.anc_viableAncestor ℓp.frame _).trans hB'B₁)).trans hL₁C⟩
  · rw [Set.mem_singleton_iff.1 hf, frame_of_projAC_at run hp hc]
    exact (Historical.before_iff.1 ((Historical.provenance_at facts i).1 (tr.time i)
      (run.time_nonneg i) hib (fun _ hk => run.time_mono hk.le) p hp).1).imp_right
        fun ⟨C, m, hC, hFC⟩ => ⟨C, oldOrigin_of_before run hti hno hC, hFC⟩

/-- **Every honest slot-`s` vote up to `b` extends the start of the slot-`s` proposal**, over
selected execution: the start is genesis, below every held block, or below an old origin, which
every such vote extends (S2). -/
theorem proposal_start_extended_with
    (facts : HistoricalFacts law labels b proposer dg H tr ini)
    (hinv : SleepyInvariantUpTo tr H b)
    {p : Fin sp.n} {s i : Nat} (hp : p ∈ H (tr.time i))
    {ℓp : ACLabel (goldilocksNode sp)} {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    {pay : Payload sp.n} (hc : tr.projAC.CallAt p i ℓp)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts s) (hib : tr.time i ≤ b)
    (hno : ∀ x k, x ∈ H (tr.time k) → k < i → ∀ C CV,
      ¬ AC.OptimisticLockAt tr.projAC x k s C CV) :
    ∀ y j e, HVoteAt tr H y j e → tr.time j ≤ b → e.msg.slot = s →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg d.start := by
  intro y j e hv hjb hes
  have run := facts.run
  rcases proposal_anchor_old_with facts hp hc hd hti hib hno with hg | ⟨O, hO, hsO⟩
  · obtain ⟨hy, ℓy, hcy, hey⟩ := hVoteAt_iff.1 hv
    obtain ⟨⟨Hd, hHdt, hHdr, -⟩, -⟩ := cast_head_fcRoot_at run facts.acRun hy ⟨hcy, hey⟩
    refine ⟨Hd, (frameIn_at run facts.acRun hy hcy).2 hHdt, hHdr, ?_⟩
    obtain ⟨hΦp, hΦpU⟩ := frameIn_at run facts.acRun hp hc
    rw [frame_of_projAC_at run hy hcy] at hHdt
    obtain ⟨hGU, hGH⟩ := genesis_anc_at facts.store (run.time_nonneg j) hjb
      (fun _ hk => run.time_mono hk.le) hy hHdt.1
    rwa [facts.coherent.1 (hΦpU (acProposal_start_anc_head hΦp hd).1) hGU hg]
  · obtain ⟨m, hm, hOm⟩ := hO.within_with run (hti ▸ hib)
    obtain ⟨Hd', hHd', hHd'r, hOH⟩ := hinv.vote_extends O m hOm y j e hv hjb (by omega)
    exact ⟨Hd', hHd', hHd'r, hsO.trans hOH⟩

/-- **A voter's anchor is below `D`, or on `P`'s chain above `D`**, over selected execution:
for a block `D` above genesis and every old origin and below `Q = P.parent`, at a slot-`s` vote
of a node honest at it up to `b` whose earlier slot-`s` votes by nodes honest at them name `P`.
A lock or finalized block of another slot or an older write is below an old origin; one of
slot `s` is supported by an honest earlier vote, so below `P`. -/
theorem vote_anchor_cases_with
    (facts : HistoricalFacts law labels b proposer dg H tr ini)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hBK : CommitteeBoundsFrom tr H K 0 b)
    {P Q D : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat} (hs0 : 0 < s)
    (hPU : P ∈ tr.HonestBlocksAt H) (hPQ : P.parent = some Q.root)
    (hQU : Q ∈ tr.HonestBlocksAt H) (hDQ : Anc (tr.HonestBlocksAt H) D Q)
    (hgD : sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload ∈ tr.HonestBlocksAt H ∧
      Anc (tr.HonestBlocksAt H) (sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload) D)
    (hDold : ∀ O, OldOrigin tr H s O → Anc (tr.HonestBlocksAt H) O D)
    {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j)) (hjb : tr.time j ≤ b)
    {ℓy : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hcy : AC.CastAt tr.projAC y j ℓy e) (hes : e.msg.slot = s)
    (hE : ∀ x j' e', j' < j → HVoteAt tr H x j' e' → e'.msg.slot = s → e'.msg.head = P.root) :
    Anc (tr.HonestBlocksAt H) (AC.getAnchor sp e.readPoint ℓy.frame (tr.time j)) D ∨
      (Anc (tr.HonestBlocksAt H) D (AC.getAnchor sp e.readPoint ℓy.frame (tr.time j)) ∧
        Anc (tr.HonestBlocksAt H) (AC.getAnchor sp e.readPoint ℓy.frame (tr.time j)) P ∧
        P ∈ tr.HonestBlocksAt H) := by
  have run := facts.run
  have hU := facts.coherent
  have hm := run.time_mono
  have h0 := run.time_nonneg j
  have hr := facts.acRun.upTo h0
  have hc' : AC.CastAt (tr.projAC.upTo (tr.time j)) y j ℓy e := AC.upTo_castAt.mpr ⟨le_rfl, hcy⟩
  obtain ⟨hΦ, hΦU⟩ := frameIn_at run facts.acRun hy hcy.1
  have htj : tr.time j ≤ sp.ts s + sp.Δ := hes ▸ (cast_head_fcRoot_at run facts.acRun hy hcy).2
  have hsj : sp.slot (tr.time j) = s :=
    (castAt_spec_at run facts.acRun hy hcy).2.1.symm.trans hes
  have hDP : Anc (tr.HonestBlocksAt H) D P := hDQ.tail ⟨hQU, hPU, hPQ⟩
  have finish : ∀ a, Anc (tr.HonestBlocksAt H) a P →
      Anc (tr.HonestBlocksAt H) a D ∨ (Anc (tr.HonestBlocksAt H) D a ∧
        Anc (tr.HonestBlocksAt H) a P ∧ P ∈ tr.HonestBlocksAt H) := fun a haP =>
    (Anc.total hU haP hDP).imp_right fun h => ⟨h, haP, hPU⟩
  have hfK : ∀ k ≤ j, sp.slot (tr.time k) = s →
      2 * (K.committee s ∩ (H (tr.time k))ᶜ).ncard < sp.committeeSize := fun k hk hs => by
    have h := hBK.twoK s (tr.time k) (Nat.zero_le _)
      ((AC.ts_le_iff_le_slot sp (run.time_nonneg k) _).2 (by rw [hs])) ((hm hk).trans hjb)
      (by linarith [hm hk, sp.toParams.hΔ])
    rwa [hKB.hsize] at h
  rcases AC.getAnchor_mem_union (Φ := ℓy.frame) e.readPoint (tr.time j) with
    ⟨hat, l', ⟨l, hl, B, hB, hBr, -, rfl⟩, hl'r⟩ | haf
  swap
  · -- the finalized block: genesis, or below an origin before the vote
    rw [Set.mem_singleton_iff.1 haf]
    have hFU := hΦU hΦ.rooted.1
    rw [frame_of_projAC_at run hy hcy.1] at hFU ⊢
    rcases Historical.before_iff.1 ((Historical.provenance_at facts j).1 (tr.time j) h0 hjb
      (fun _ hk => hm hk.le) y hy).1 with hg | ⟨C, m, hC, hFC⟩
    · exact Or.inl (hU.1 hFU hgD.1 hg ▸ hgD.2)
    rcases origin_before_cases run htj hsj.le hC with hO | ⟨-, x, k, CV, hkj, hx, hOp⟩
    · exact Or.inl (hFC.trans (hDold C hO))
    · obtain ⟨-, -, -, hslc, -⟩ := id hOp
      have hf := hfK k hkj.le hslc
      obtain ⟨z, q, e', hqk, hz, hv, hes', Hd, hHd, hHdr, hCH⟩ :=
        optimistic_supporter_le_at facts.acRun hKB.hP (by omega) hx hf hOp
      obtain rfl : Hd = P := hU.1 hHd hPU
        (hHdr.trans (hE z q e' (by omega) (hVoteAt_iff.2 ⟨hz, hv⟩) hes'))
      exact finish _ (hFC.trans hCH)
  -- a live lock block: the viable ancestor of the block of a read-point lock
  rw [← hΦ.coherent.1 (AC.viableAncestor_anc hΦ hB).1 hat hl'r]
  have haB : Anc (tr.HonestBlocksAt H) (ℓy.frame.viableAncestor B) B :=
    Anc.mono hΦU (AC.anc_viableAncestor _ B)
  by_cases hls : l.slot = s
  · -- a lock of slot `s`: below an optimistic selection with an honest earlier supporter
    refine finish _ (haB.trans (AC.current_read_lock_below_of_earlier_heads hr hy hc' hl
      (hls.trans hes.symm) K (AC.CommitteePAt.upTo hm run.antitone hKB.hP _)
      (by have := hfK j le_rfl hsj; rw [hes]; omega) hPU ?_ (hΦU hB) hBr))
    intro x hx k hk e' hv hs
    obtain ⟨hkt, hv⟩ := AC.upTo_voteAt.mp hv
    exact hE x k e' hk (hVoteAt_iff.2 ⟨run.antitone hkt hx, hv⟩) (hs.trans hes)
  · -- a lock of another slot: below a stored lock, below an old origin
    left
    obtain ⟨l₁, hl₁, hs₁, B₁, hB₁, hB₁r, B', hB', hB'r, hB'B₁⟩ :=
      AC.readPoint_locks_below_stored hr.localRun hy hc' (hsj.symm ▸ hs0) l hl (hsj.symm ▸ hls)
    obtain rfl : B' = B := hΦ.coherent.1 hB' hB (hB'r.trans hBr.symm)
    rw [Trace.upTo_state tr.projAC y (d := tr.time j) (fun q hq => hm hq.le),
      projAC_state_at run hy] at hl₁
    obtain ⟨C, hC, hL₁C⟩ := Historical.lock_origin_before_at facts h0 hjb
      (fun _ hk => hm hk.le) hy hl₁ (hΦU hB₁) hB₁r
    rcases origin_before_cases run htj hsj.le hC with hO | ⟨hm₁, -⟩
    · exact (haB.trans (Anc.mono hΦU hB'B₁)).trans (hL₁C.trans (hDold C hO))
    · exact absurd (hs₁.trans hm₁) hls

end Consensus.Goldilocks.Compose.Growing.SleepyKernel

end

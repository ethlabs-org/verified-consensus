module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.S5Geometry
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Candidate
import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.TargetProvenance
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Sources
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Locks
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Local
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Frame
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Frame
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.FrameKey
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Client
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Locks
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Core
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Emission
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Honest
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Saved
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ReadPoint
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Chain
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Requirements
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Views
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Basic
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Outage under growing faults: Lo and the supported rows

At a vote of `y` at cut `i`, `y` honest at `t_i`, from `OutageLockInv D i`:

* `J_anc_of_lo_at`: Lo is `Σ.J ⪯ P`, at a cut read at a time at which its node is honest after
  every earlier cut;
* `readPoint_liveLockBlocks_compatible_at`: the read point's live locks are compatible with every
  block below `P`; a stored lock by (L) at `t_i`, an optimistic lock of the cast by the fast-lock
  count at the cast's cut;
* `rows_supported_at` (source support): the attestations of `y`'s tree by validators honest at
  `t_i` are sourced by blocks compatible with `P` and extended by a vote, of a node honest at its
  cast, of a slot at most `q`. Each source is below a fast lock of its signer, counted at the
  lock's writing cut. -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Payload Vote)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}
  {ini : Fin sp.n → (goldilocksNode sp).State}

variable (D : OutageLockPremises tr H proposer dg ini)

/-- **Lo is `Σ.J ⪯ P`**: `Σ.J`, read at a time at which its node is honest after every earlier
cut, is compatible with `P` (OB-F) and not strictly above it. -/
theorem J_anc_of_lo_at {i : Nat} (hinv : OutageLockInv D i) {y : Fin sp.n} {k : Nat}
    {t : Time} (hk : k ≤ i) (ht0 : 0 ≤ t) (ht : ∀ k' < k, tr.time k' ≤ t) (hy : y ∈ H t)
    (hLo : ¬ HiAt tr H D.P y k) :
    Anc (tr.HonestBlocksAt H) (tr.state y k).fg.J D.P := by
  have hU := D.coherent
  rcases (hinv.caches y k t hk ht0 ht hy).2 with h | h
  · exact h
  · by_cases hr : (tr.state y k).fg.J.root = D.P.root
    · have hJt := (Store.cache_invariants _ _ _ _ (reachable_at D.hrun ht0 hy ht)).2.1
      rw [hU.1 (tree_held_at ht0 hy ht hJt) D.hP.1 hr]
      exact .refl
    · exact absurd (hiAt_iff.2 ⟨h, hr⟩) hLo

/-- **The read point's live locks are compatible with every block below `P`**, at a vote of a
node honest at its cut `i`, of a positive slot: a stored lock by (L) at `t_i`, the cast's
optimistic lock by the fast-lock count at `i` (its counted votes of validators honest at `t_i`
were cast at earlier cuts, at which they were honest). -/
theorem readPoint_liveLockBlocks_compatible_at {i : Nat} (hinv : OutageLockInv D i)
    {y : Fin sp.n} (hy : y ∈ H (tr.time i)) {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hc : AC.CastAt tr.projAC y i ℓ e)
    (hpos : 0 < sp.slot (tr.time i)) {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hBP : Anc (tr.HonestBlocksAt H) B D.P) :
    ∀ L ∈ AC.liveLockBlocks sp e.readPoint.locks ℓ.frame (tr.time i),
      Compatible (tr.HonestBlocksAt H) L B := by
  intro L hL
  have hU := D.coherent
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  have hd := D.hrun.time_nonneg i
  have hm := D.hrun.time_mono
  have hcall : tr.IsCall y i := ⟨_, projAC_callAt.1 hc.1⟩
  obtain ⟨hΦ, hΦU⟩ := frameIn_at D.hrun D.hnc hy hc.1
  obtain ⟨l', hl', B₀, hB₀, hB₀r, -, rfl⟩ := AC.mem_liveLockBlocks hΦ hL
  obtain ⟨B', hB', hB'r, h⟩ := AC.readPoint_locks_provenance_strict (acRun_upTo D.hrun D.hnc hd)
    hy (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩) hpos l' hl'
  obtain rfl : B₀ = B' := hΦ.coherent.1 hB₀ hB' (hB₀r.trans hB'r.symm)
  refine compatible_of_anc_right hU hBP
    (compatible_of_anc_left hU ((AC.viableAncestor_anc hΦ hB₀).2.mono hΦU) ?_)
  rcases h with ⟨l, hl, B₁, hB₁, hB₁r, hanc⟩ | ⟨B₁, CV, hfl, hcut, hanc⟩
  · rw [projAC_upTo_state D.hrun le_rfl, projAC_state_at D.hrun hy] at hl
    obtain ⟨L', hL', hL'r, hcomp⟩ := hinv.locks_at_cut le_rfl hy l hl
    obtain rfl : B₁ = L' :=
      hU.1 (hΦU hB₁) (tree_held_at hd hy (fun _ hk => hm hk.le) hL') (hB₁r.trans hL'r.symm)
    exact compatible_of_anc_left hU (hanc.mono hΦU) hcomp
  · obtain ⟨-, hfl⟩ := (AC.upTo_optimisticLockAt hm).mp hfl
    refine compatible_of_anc_left hU (hanc.mono hΦU)
      (fastLock_compatible_at hinv.toOutageVoteInv hy (Or.inr hfl) (fun v hv hvH => ?_)
        fun hsK => D.hzc _ ?_ ⟨y, i, hy, hcall, le_rfl⟩)
    · obtain ⟨j, hj, e', hve, he'⟩ := hcut v hv hvH
      obtain ⟨hjd, hve⟩ := AC.upTo_voteAt.mp hve
      exact ⟨j, hj, e', hVoteAt_iff.2 ⟨D.hrun.antitone hjd hvH, hve⟩, he'⟩
    · -- the cast's slot is at most `j₀ + k`, so `t_i < t_{j₀+k} + 4Δ`
      have h := (AC.ts_le_iff_le_slot sp hd ((sp.slot (tr.time i) + 1 : Nat) : Int))
      have hlt : tr.time i < sp.ts ((sp.slot (tr.time i) + 1 : Nat) : Int) := by
        by_contra hge
        have := h.1 (not_lt.1 hge)
        omega
      have hK := ts_le_ts (sp := sp) (show sp.slot (tr.time i) ≤ D.j₀ + sp.k from hsK)
      have hts : sp.ts ((sp.slot (tr.time i) + 1 : Nat) : Int) =
          sp.ts (sp.slot (tr.time i) : Nat) + 4 * sp.Δ := by
        simp only [ACParams.ts]; push_cast; ring
      linarith only [hlt, hts, hK, hΔ]

include D in
/-- **A fast lock has an extending supporter**, counted at its writing cut `c` in the slot-`s`
committee (`2 f^K_{t_c} < committeeSize`): a counted vote by a validator honest at `t_c`, cast at
a cut at which it was honest, whose head extends the lock block. -/
private theorem fastLock_extending_vote_at {c s : Nat} {y : Fin sp.n} (hy : y ∈ H (tr.time c))
    {B : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)}
    (hfl : AC.FastLockAt tr.projAC y c s B CV) :
    ∃ x j e, HVoteAt tr H x j e ∧ e.msg.slot = s ∧
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg B := by
  obtain ⟨hcount, hCVK, hCV⟩ := fastLock_counted_at D.hrun D.hnc D.facts.hP hy hfl
  have hf := D.two_faults_lt_K (fastLockAt_ts_le D.hrun hfl) (fastLockAt_time_le D.hrun hfl)
    ⟨y, c, hy, fastLockAt_isCall hfl, le_rfl⟩
  obtain ⟨v, hv, hvH⟩ : ∃ v ∈ CV, v.val ∈ H (tr.time c) := by
    by_contra hno
    push Not at hno
    have hsub : {u | ∃ v ∈ CV, v.val = u} ⊆ D.K.committee s ∩ (H (tr.time c))ᶜ := by
      rintro u ⟨v, hv, rfl⟩
      exact ⟨hCVK ⟨v, hv, rfl⟩, hno v hv⟩
    have := Set.ncard_le_ncard hsub
    omega
  obtain ⟨j, -, e, hve, rfl⟩ := fastLock_honest_vote_at D.hrun D.hnc hy hfl hv hvH
  obtain ⟨hvs, R, hR, hRr, -, hBR⟩ := hCV _ hv
  exact ⟨e.msg.val, j, e, hve, hvs, R, hR, hRr, hBR⟩

include D in
/-- **A stored slow lock has an extending supporter**: a slow lock of label `s` that a node honest
at cut `i` stores names a block `L` held while honest, written by an update at a cut `c < i`
(at `t_s + 6Δ`), and an honest vote of a slot `≤ s`, cast while honest, extends `L`. The slow
test puts `L` below the results of the window `s − k + 1, …, s`; the labels in `(j₀, r)` number
at most `k − 1`, so `s` or `j₀` is an unpolluted label of the window, whose result has an
honest extending supporter (`result_extending_vote_at`). -/
private theorem slowLock_extending_vote_at {x : Fin sp.n} {i : Nat} (hx : x ∈ H (tr.time i))
    {l : AC.Lock} (hl : l ∈ (tr.state x i).ac.locks) (hlf : l.fast = false) :
    ∃ L ∈ tr.HonestBlocksAt H, L.root = l.block ∧
      ∃ c < i, tr.time c = sp.ts l.slot + 6 * sp.Δ ∧
        ∃ w jw ew, HVoteAt tr H w jw ew ∧ ew.msg.slot ≤ l.slot ∧
          AC.VoteExtends (tr.HonestBlocksAt H) ew.msg L := by
  have hrun := D.hrun
  have ht0 := hrun.time_nonneg i
  have ht : ∀ k < i, tr.time k ≤ tr.time i := fun _ hk => hrun.time_mono hk.le
  have hsub := upTo_subset hrun ht0
  have hr := (acRun_upTo hrun D.hnc ht0).localRun
  have hl' : l ∈ ((tr.projAC.upTo (tr.time i)).state x i).locks := by
    have h := projAC_state (hrun.upTo ht0).toLocalRun hx i
    rw [RunTrace.upTo_projAC, Trace.upTo_state tr x ht] at h
    rw [h]; exact hl
  obtain ⟨c, hci, ℓ, C, CV, huU, hCU, Lb, hLb, hLbC, ⟨L, hL, hLr, hLLb⟩, hsave⟩ :=
    AC.slow_lock_saved hr hrun.vstart hx i l hl' hlf
  obtain ⟨-, hΦU⟩ := AC.frameIn_of_callAt hr hx huU.1
  obtain ⟨-, hu⟩ := (AC.upTo_updateAt hrun.time_mono).mp huU
  obtain ⟨-, hC⟩ := (AC.upTo_resultAt hrun.time_mono).mp hCU
  have htc : tr.time c = sp.ts l.slot + 6 * sp.Δ := hu.2.2.1
  have hxc : x ∈ H (tr.time c) := hrun.antitone (hrun.time_mono hci.le) hx
  have hLLb' : Anc (tr.HonestBlocksAt H) L Lb := hLLb.mono hsub
  -- a vote extending a result above `Lb` extends `L`
  have extend : ∀ (S : AC.Blk sp.n (List (FG.Att sp.n))), Anc (tr.HonestBlocksAt H) Lb S →
      ∀ (ew : AC.Em sp (List (FG.Att sp.n))),
        AC.VoteExtends (tr.HonestBlocksAt H) ew.msg S →
        AC.VoteExtends (tr.HonestBlocksAt H) ew.msg L := by
    rintro S hLbS ew ⟨Hd, hHd, hHdr, hSHd⟩
    exact ⟨Hd, hHd, hHdr, hLLb'.trans (hLbS.trans hSHd)⟩
  refine ⟨L, hsub hL, hLr, c, hci, htc, ?_⟩
  by_cases hun : l.slot ≤ D.j₀ ∨ D.r ≤ l.slot
  · obtain ⟨w, jw, ew, -, hvw, hws, hext⟩ := result_extending_vote_at D hxc hC hun
    exact ⟨w, jw, ew, hvw, hws.le, extend C ((Anc.mono hΦU hLbC).mono hsub) ew hext⟩
  · -- `j₀` is in the window `(s − k, s)`, as `s < r ≤ j₀ + k`
    push Not at hun
    have hrk := D.hrk
    obtain ⟨S, hS, hsaved, hLbS⟩ := hsave (D.j₀ : Int) (by omega) (by omega)
    obtain ⟨k', hk'c, C', CV', hC', hroot⟩ := AC.saved_resultU hr.toU hrun.vstart hx c D.j₀ hsaved
    obtain ⟨ℓ', hu', hconf, -⟩ := id hC'
    have hC'mem := (AC.frameIn_of_callAt hr hx hu'.1).2 (AC.deepest_mem hconf).1.1
    obtain rfl : C' = S := hr.coherent.1 hC'mem (hΦU hS) hroot
    obtain ⟨-, hC''⟩ := (AC.upTo_resultAt hrun.time_mono).mp hC'
    have hxk : x ∈ H (tr.time k') := hrun.antitone (hrun.time_mono (hk'c.trans hci).le) hx
    obtain ⟨w, jw, ew, -, hvw, hws, hext⟩ := result_extending_vote_at D hxk hC'' (Or.inl le_rfl)
    exact ⟨w, jw, ew, hvw, by omega, extend C' ((Anc.mono hΦU hLbS).mono hsub) ew hext⟩

/-- **The attestations at a restored vote are supported, with their signing records** (source
support): at a slot-`(q+1)` vote of `y` honest at its cut `i`, every attestation of `y`'s tree by
a validator honest at `t_i` has a source compatible with `P` ((SRC) before `i`), held by its signer
at a cut `≤ i` whose state there has the attestation's height and entry (`witnessedCreateAtt_some`, the
entry's height read through `entry_state_of_source`), and extended by a vote, of a node honest at
its cast, of a slot `≤ q`. A live fast or slow lock supplies an extending supporter at its write;
a finalized fallback follows an honest target vote for `Σ.F` (the cached finalization's target
quorum, `cache_target_quorum`, not its progress rows) to a strictly earlier report cut, keeping its
original payload and signing. The induction keeps honesty at the original reader cut. The
supporting lock's slot is at most `q`: a later update is written after the vote, and an optimistic
lock of slot `q + 1` before the original held attestation is excluded
(`no_optimistic_before_held_row_at`, counted at the lock's cut). -/
theorem rows_supported_signed_at {i : Nat} (hinv : OutageLockInv D i) {y : Fin sp.n}
    (hy : y ∈ H (tr.time i)) {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hc : AC.CastAt tr.projAC y i ℓ e) {q : Nat}
    (hs : e.msg.slot = q + 1) :
    ∀ X ∈ (tr.state y i).fg.tree, ∀ a ∈ X.fgPayload, a.val ∈ H (tr.time i) →
      ∃ src, (Compatible (tr.HonestBlocksAt H) src D.P ∧
        ∃ x k e', HVoteAt tr H x k e' ∧ e'.msg.slot ≤ q ∧
          AC.VoteExtends (tr.HonestBlocksAt H) e'.msg src) ∧
        ∃ k ≤ i, src ∈ (tr.state a.val k).fg.tree ∧
          ((tr.state a.val k).fg.σ src.root).Th = a.T ∧
          ((tr.state a.val k).fg.σ src.root).h = a.h := by
  have hrun := D.hrun
  have hU := D.coherent
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  have hd := hrun.time_nonneg i
  have hm := hrun.time_mono
  have hst : ∀ x k, k ≤ i → (tr.upTo (tr.time i)).state x k = tr.state x k :=
    fun x k hk => RunTrace.upTo_state_of_le hm (hm hk)
  have hr := hrun.upTo hd
  have hti : tr.time i ≤ sp.ts q + 5 * sp.Δ := by
    have h : tr.time i ≤ sp.ts (e.msg.slot : Int) + sp.Δ :=
      (cast_head_fcRoot_at hrun D.hnc hy hc).2
    rw [hs] at h
    simp only [ACParams.ts] at h ⊢
    push_cast at h
    linarith only [h]
  intro X hX a ha hav
  obtain ⟨m, hmi, hmacc, k, hkm, hsg, havk⟩ := honest_row_signed_before_at hrun D.hnc hy hX ha hav
  obtain ⟨src, hcall⟩ := id hsg
  obtain ⟨j, rfl, ℓz, hcj, hcl, -, hC, hfg⟩ := attest_source hr.toLocalRun hav
    ((Trace.upTo_callAt _).mpr ⟨hm (show k ≤ i by omega), hcall⟩)
  have hj1 : j + 1 ≤ i := by omega
  obtain ⟨hjd, hcj⟩ := (Trace.upTo_callAt _).mp hcj
  rw [hst a.val j (by omega)] at hC
  rw [hst a.val (j + 1) hj1, hst a.val j (by omega)] at hfg
  have hav' : a.val ∈ H (tr.time j) := hrun.antitone hjd hav
  have hfr := (hrun.cutLaw a.val j _ hcj hav').1
  have hto : AC.ToFGAt tr.projAC a.val j ℓz src :=
    ⟨projAC_callAt.2 hcj, hcl, by rw [projAC_state_at hrun hav']; exact hC⟩
  have hsrc := AC.toFG_source (frameIn_at hrun D.hnc hav' hto.1).1 hC
  have hst' : src ∈ (tr.state a.val (j + 1)).fg.tree := by
    have h' := hsrc.1.1
    rw [hfr] at h'
    rw [hfg]
    exact h'.1
  have hR := fg_reachable hr.toLocalRun hav (j + 1)
  rw [hst a.val (j + 1) hj1] at hR
  obtain ⟨⟨E, -, hEr, -, hEh, hET⟩, -⟩ := Store.entry_state_of_source _ _ _ _ hR _ hst'
  have hatt := (hrun.cutLaw a.val (j + 1) _ hcall havk).1
  have hT := witnessedCreateAtt_T hatt
  have hH := (FG.Record.witnessedCreateAtt_some hatt).2.2.1
  rw [← hEr, hET] at hT
  rw [← hEr, hEh] at hH
  refine ⟨src, ⟨hinv.sources a.val j (by omega) hav' ℓz src hto, ?_⟩, j + 1, hj1,
    hst', hT.symm, hH.symm⟩
  suffices all : ∀ c ≤ j, ∀ z ellz S, z ∈ H (tr.time i) →
      AC.ToFGAt tr.projAC z c ellz S →
      ∃ x k e', HVoteAt tr H x k e' ∧ e'.msg.slot ≤ q ∧
        AC.VoteExtends (tr.HonestBlocksAt H) e'.msg S by
    exact all j le_rfl a.val ℓz src hav hto
  intro c
  induction c using Nat.strong_induction_on
  rename_i c ih
  intro hcjBound z ellz S hz hrep
  have hci : c < i := by omega
  have hzc := hrun.antitone (hm hci.le) hz
  obtain ⟨hΦ, hΦU⟩ := frameIn_at hrun D.hnc hzc hrep.1
  obtain ⟨_, hlock | ⟨_, dep, _, hdeep⟩⟩ := AC.toFG_source_below_lock_or_finalized hΦ hrep.2.2
  swap
  · have hSF : Anc (tr.HonestBlocksAt H) S ellz.frame.F := hdeep.2.1.mono hΦU
    have hFe : ellz.frame.F = (tr.state z c).fg.F := by
      rw [(hrun.cutLaw z c _ (projAC_callAt.mp hrep.1) hzc).1]; rfl
    rw [hFe] at hSF
    have hrc := Healing.Growing.fg_reachable_at (i := c) hrun hd
      (fun p hp => hm (show p ≤ i by omega)) hz
    rcases Store.TargetProvenance.cache_target_quorum hrc (tr.state z c).fg.F (Or.inr rfl) with
      hg | ⟨Q, hQ, hQv⟩
    · have hng := hdeep.2.2.1
      have hΦF := hΦ.rooted.2 S hdeep.1.1
      have he := Anc.antisymm hΦ.coherent hdeep.2.1 hΦF
      exact (hng (congrArg (·.root) he |>.trans (congrArg (·.root) hFe) |>.trans hg)).elim
    have hw : ∃ w ∈ Q, w ∈ H (tr.time i) := by
      by_contra hn
      simp only [not_exists, not_and] at hn
      have hcard : Q.card ≤ (H (tr.time i))ᶜ.ncard := by
        simpa only [Set.ncard_coe_finset] using
          (Set.ncard_le_ncard (show (↑Q : Set (Fin sp.n)) ⊆ (H (tr.time i))ᶜ from
            fun w hw => hn w hw) (Set.toFinite _))
      have hf := D.two_faults_lt_at hy ⟨_, projAC_callAt.mp hc.1⟩
      change (2 * sp.n + 2) / 3 ≤ Q.card at hQ
      omega
    obtain ⟨w, hwQ, hwH⟩ := hw
    obtain ⟨Z, hZ, row, hrow, rfl, hrowF, -⟩ := hQv w hwQ
    obtain ⟨m', hm'c, _, k', hk'm', hsign, _⟩ :=
      honest_row_signed_before_at hrun D.hnc hzc hZ hrow (hrun.antitone (hm hci.le) hwH)
    obtain ⟨src', hcall'⟩ := hsign
    obtain ⟨c', rfl, ell', hcallc', hcl', _, hsrc', hfg'⟩ := attest_source hr.toLocalRun hwH
      ((Trace.upTo_callAt _).mpr ⟨hm (show k' ≤ i by omega), hcall'⟩)
    obtain ⟨_, hcallc'⟩ := (Trace.upTo_callAt _).mp hcallc'
    rw [hst row.val c' (by omega)] at hsrc'
    rw [hst row.val (c' + 1) (by omega), hst row.val c' (by omega)] at hfg'
    have hwc' := hrun.antitone (hm (show c' ≤ i by omega)) hwH
    have hrep' : AC.ToFGAt tr.projAC row.val c' ell' src' :=
      ⟨projAC_callAt.2 hcallc', hcl', by rw [projAC_state_at hrun hwc']; exact hsrc'⟩
    obtain ⟨x, kx, ex, hvx, hxs, hExt⟩ := ih c' (by omega) (by omega) row.val ell' src' hwH hrep'
    have hsrcT : src' ∈ (tr.state row.val (c' + 1)).fg.tree := by
      have h := (AC.toFG_source (frameIn_at hrun D.hnc hwc' hrep'.1).1 hsrc').1.1
      rw [(hrun.cutLaw row.val c' _ hcallc' hwc').1] at h
      rw [hfg']; exact h.1
    have hr' := Healing.Growing.fg_reachable_at (i := c' + 1) hrun hd
      (fun p hp => hm (show p ≤ i by omega)) hwH
    obtain ⟨⟨E', _, hEr', _, _, hET'⟩, _⟩ := Store.entry_state_of_source _ _ _ _ hr' src' hsrcT
    have hTT := witnessedCreateAtt_T (hrun.cutLaw row.val (c' + 1) _ hcall'
      (hrun.antitone (hm (show c' + 1 ≤ i by omega)) hwH)).1
    rw [← hEr', hET'] at hTT
    have hFs := (Store.cache_invariants _ _ _ _ hrc).1
    have hFsrc := Compose.honest_source_entry hr (D.hnc.upTo _) (D := src')
      (Compose.isHonestSource_iff.2 ⟨row.val, hwH, c' + 1,
        by rw [hst row.val (c' + 1) (by omega)]; exact hsrcT,
        by rw [hst row.val (c' + 1) (by omega)]; exact hTT.symm⟩)
      ⟨z, hz, c, by rw [hst z c hci.le]; exact hFs⟩ hrowF.symm
    obtain ⟨x', hx', q', _, _, hFsrc, _, _⟩ := hFsrc
    have hFsrcU := (hFsrc.mono (Compose.fg_tree_subset_honest hx' q')).mono (upTo_subset hrun hd)
    obtain ⟨V, hV, hVr, hSV⟩ := hExt
    exact ⟨x, kx, ex, hvx, hxs, V, hV, hVr, hSF.trans (hFsrcU.trans hSV)⟩
  obtain ⟨a, ⟨haT, l, ⟨l₀, hl₀, B, hB, hBr, -, rfl⟩, hla⟩, hsa⟩ := hlock
  rw [projAC_state_at hrun hzc] at hl₀
  obtain ⟨hVt, hva⟩ := AC.viableAncestor_anc hΦ hB
  obtain rfl : a = ellz.frame.viableAncestor B := hΦ.coherent.1 haT hVt hla.symm
  have hVB := hsa.trans hva
  cases hlf : l₀.fast
  · -- a slow lock: an extending supporter of an unpolluted label of its window
    obtain ⟨L, hLU, hLr, c, hcj', htc, w, jw, ew, hvw, hws, Hd, hHd, hHdr, hLHd⟩ :=
      slowLock_extending_vote_at D hzc hl₀ hlf
    obtain rfl : L = B := hU.1 hLU (hΦU hB) (hLr.trans hBr.symm)
    refine ⟨w, jw, ew, hvw, ?_, Hd, hHd, hHdr, (Anc.mono hΦU hVB).trans hLHd⟩
    -- the update of the lock's label is before the vote: `t_s + 6Δ ≤ t_i ≤ t_q + 5Δ`
    refine hws.trans ?_
    by_contra hlt
    push Not at hlt
    have hci : tr.time c ≤ tr.time i := hm (by omega)
    have := ts_le_ts (sp := sp) hlt.le
    linarith only [htc, this, hci, hti, hΔ]
  obtain ⟨j', hj'j, B', CV, hfl, hyj', L, hLU, hLr, hLB'⟩ :=
    fastLock_provenance_at hrun D.hnc (hrun.time_nonneg c) (fun _ hk => hm hk.le) hzc hl₀ hlf
  obtain rfl : L = B := hU.1 hLU (hΦU hB) (hLr.trans hBr.symm)
  have hfK := D.two_faults_lt_K (fastLockAt_ts_le D.hrun hfl) (fastLockAt_time_le D.hrun hfl)
    ⟨_, j', hyj', fastLockAt_isCall hfl, le_rfl⟩
  obtain ⟨w, jw, ew, hvw, hws, Hd, hHd, hHdr, hB'Hd⟩ := fastLock_extending_vote_at D hyj' hfl
  refine ⟨w, jw, ew, hvw, ?_, Hd, hHd, hHdr, (Anc.mono hΦU hVB).trans (hLB'.trans hB'Hd)⟩
  -- the lock's slot is at most `q`
  rw [hws]
  have hj'i : tr.time j' ≤ tr.time i := hm (by omega)
  by_contra hlt
  push Not at hlt
  rcases hfl with ⟨ℓu, -, hu, -⟩ | hO
  · have ht : tr.time j' = sp.ts l₀.slot + 6 * sp.Δ := hu.2.2.1
    have := ts_le_ts (sp := sp) hlt
    have hts : sp.ts (q + 1 : Nat) = sp.ts q + 4 * sp.Δ := by
      simp only [ACParams.ts]; push_cast; ring
    linarith only [ht, this, hts, hj'i, hti, hΔ]
  · rcases Nat.lt_or_ge l₀.slot (q + 2) with hl2 | hl2
    · obtain hq : l₀.slot = q + 1 := by omega
      rw [hq] at hO hfK
      exact no_optimistic_before_held_row_at hrun D.hnc D.facts hy hc hs hmacc hmi
        (hrun.antitone (hm hmi.le) hav) hkm hsg hyj' (by omega) hO hfK
    · obtain ⟨ℓO, A, -, hslot, -⟩ := id hO
      have h := (AC.ts_le_iff_le_slot sp (hrun.time_nonneg j') (l₀.slot : Int)).2
        (le_of_eq (by rw [show sp.slot (tr.time j') = l₀.slot from hslot]))
      have h' : sp.ts (l₀.slot : Int) ≤ tr.time j' := h
      have := ts_le_ts (sp := sp) hl2
      have hts : sp.ts (q + 2 : Nat) = sp.ts q + 8 * sp.Δ := by
        simp only [ACParams.ts]; push_cast; ring
      change sp.ts (l₀.slot : Nat) ≤ tr.time j' at h'
      linarith only [h', this, hts, hj'i, hti, hΔ]


/-- **Source support** (`rows_supported_signed_at` without the signing record): every attestation
of `y`'s tree by a validator honest at `t_i` has a source compatible with `P`, held while honest,
and extended by a vote of slot `≤ q` of a node honest at its cast. -/
theorem rows_supported_at {i : Nat} (hinv : OutageLockInv D i) {y : Fin sp.n}
    (hy : y ∈ H (tr.time i)) {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hc : AC.CastAt tr.projAC y i ℓ e) {q : Nat}
    (hs : e.msg.slot = q + 1) :
    HonestRowsSourcedAt tr H (fun Ds => Compatible (tr.HonestBlocksAt H) Ds D.P ∧
      ∃ x k e', HVoteAt tr H x k e' ∧ e'.msg.slot ≤ q ∧
        AC.VoteExtends (tr.HonestBlocksAt H) e'.msg Ds) y i := by
  refine honestRowsSourcedAt_iff.2 fun X hX a ha hav => ?_
  obtain ⟨src, hG, k, hk, hst, hT, -⟩ := rows_supported_signed_at D hinv hy hc hs X hX a ha hav
  exact ⟨src, hG, a.val, k, hav, hk, hst, hT⟩

end Consensus.Goldilocks.Compose.Growing

end

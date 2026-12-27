module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.ServiceCarry
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.RegularSupport
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.LockWriter
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Transfer
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Writer
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.EarlyWitness
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.WitnessFamily
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.OptimisticWitness
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.GoldilocksAC
public import ConsensusLean.Instances.Goldilocks.Spec.Run.Goldilocks
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Node.Handlers
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Goldilocks
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Model
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Store.Handlers
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Store.View
public import ConsensusLean.Instances.Goldilocks.Spec.Node.Handlers
public import ConsensusLean.Instances.Goldilocks.Spec.Node.State
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Trees
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Frame
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingEdges
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Geo
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.FrameKey
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.PreAdvance
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Cut.Reset
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.CallLag
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.FrameLag
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AnchorPrefix
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.FreshLock
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Records
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Client
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.ProposalJustifiesSigned
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.PrefixBase
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.WriterCompatible
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.SlowLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.SlowStoredLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Setting
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Trivial
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ProposalService

public section

/-! # Regular lock transfer and later report heads -/

namespace Consensus.Goldilocks.Healing.PU

open AC (ACParams Payload gbar)
open Consensus.Goldilocks.Healing.Growing

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}

/-! ## The next-slot vote after a regular write -/

section Transfer

variable {K : AC.CommitteeDict sp.n} {g b : Time} {s : Nat}
  (hrun : Growing.GoldilocksRun proposer dg H tr (AC.committeeStart sp.genesisRoot K))
  (hnc : Compose.NoCollRun dg tr) (hsvc : Healing.Growing.ACResetService tr H g)
  (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
  (hcatch : Healing.Growing.CatchRun tr H g (2 * sp.Δ))
  (hnr : Healing.Growing.NoRestartAfter tr H (gbar g)) (hK : CommitteeHalfUpTo tr H K g b)
  (hgs : gbar g ≤ sp.ts s) {x y : Fin sp.n} {c i : Nat} (hx : x ∈ H (tr.time c))
  (hy : y ∈ H (tr.time i)) {D : AC.Blk sp.n (List (FG.Att sp.n))}
  {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
  (hc : AC.CastAt tr.projAC y i ell e) (hs : e.msg.slot = s + 1) (hib : tr.time i ≤ b)
  (hFD : Anc (tr.HonestBlocksAt H) ell.frame.F D) (hviab : AC.ViableAtVote ell e (s + 1) D)
  (hearlier : AC.EarlierVotesExtendAt tr.projAC H (tr.HonestBlocksAt H) i (s + 1) D)

include hrun hnc hsvc hawake hcatch hnr hK hgs hx hy hc hs hib hFD hviab hearlier in
/-- A next-slot vote extends a fast lock, with service and committee fault margins. The writer
need not remain honest at the vote. -/
private theorem vote_extends_fast_lock {CV : Set (AC.Vote sp.n)}
    (hfl : AC.FastLockAt tr.projAC x c s D CV) :
    AC.VoteExtends (tr.HonestBlocksAt H) e.msg D := by
  have hΔ := sp.toParams.hΔ
  have hac := Compose.Growing.goldilocks_ac_projection_from hrun hnc
  have hslot : sp.slot (tr.time i) = s + 1 :=
    (Compose.Growing.castAt_spec_at hrun hnc hy hc).2.1.symm.trans hs
  have hti := (Compose.Growing.cast_time_at hrun hnc hy hc).1
  rw [hs, AC.ts_succ] at hti
  refine AC.Growing.first_transfer_stored hac K
    (AC.CommitteePAt.upTo hrun.time_mono hrun.antitone hK.facts.hP)
    (AC.CommitteeTAt.upTo hrun.antitone (hK.facts.committeeTAt hrun hnc)) hK.facts.hsize
    hx hfl .refl hy hc hs (KernelProof.service_syncACAt hrun hsvc ((AC.le_gbar g).trans hgs))
    (KernelProof.carry_of_service_senders_atWith hac
      (KernelProof.service_syncACAt hrun hsvc le_rfl)
      (fun _ _ _ hw ha ht _ _ _ hy hc hi hanc =>
        KernelProof.service_catch_at hrun hcatch hw ha ht hy hc hi hanc) hgs hy hc hs
      fun v hv => ?_)
    (KernelProof.faultBoundK_of_service_at hK hrun hawake hnr hgs (by linarith)
      (hrun.time_nonneg i)
      (by
        change gbar g ≤ sp.ts ((sp.slot (tr.time i) : Int) - 1)
        rwa [hslot, show ((s + 1 : Nat) : Int) - 1 = s by omega]) hib)
    (hK.cs2 (s + 1) (by rw [AC.ts_succ]; linarith) (by rw [AC.ts_succ]; linarith) _
      (hrun.time_nonneg i) hib) hviab hearlier
  obtain ⟨hvs, ⟨k, hk⟩, Hv, -, hroot, hanc, hacc⟩ :=
    Healing.Growing.fastLock_writer_at hac.localRun hac.vstart hx hfl v hv
  exact ⟨hvs, ⟨x, k, hk⟩, Hv, hroot, hFD.trans hanc, hacc.imp_right fun ⟨k, hk⟩ => ⟨x, k, hk⟩⟩

include hrun hnc hsvc hcatch hnr hK hgs hx hy hc hs hib hFD hviab hearlier in
/-- A next-slot vote extends a slow lock: the voter's live locks of labels up to `s` compare with
it, since every result in its window is compatible with the origins of the same label. -/
private theorem vote_extends_slow_lock (hsl : AC.SlowLockAt tr.projAC x c s D)
    (hcb : tr.time c ≤ b) (hm : gbar g ≤ sp.ts ((s : Int) - sp.k + 1)) :
    AC.VoteExtends (tr.HonestBlocksAt H) e.msg D := by
  have hΔ := sp.toParams.hΔ
  have hac := Compose.Growing.goldilocks_ac_projection_from hrun hnc
  have hslot : sp.slot (tr.time i) = s + 1 :=
    (Compose.Growing.castAt_spec_at hrun hnc hy hc).2.1.symm.trans hs
  have hti := (Compose.Growing.cast_time_at hrun hnc hy hc).1
  rw [hs] at hti
  obtain ⟨ellx, C, hu, hconf, hdeep⟩ := id hsl
  have hDC := (AC.deepest_mem hdeep).1.1.2.2.mono
    (Compose.Growing.frameIn_at hrun hnc hx hu.1).2
  have hres : AC.ResultAt tr.projAC x c s C _ := ⟨ellx, hu, hconf, rfl⟩
  refine AC.Growing.result_transfer_anc hac hx hres hDC hy hc hs
    (KernelProof.result_carry_service_at hrun hnc hsvc hcatch hgs hx hy hres hc hs (hFD.trans hDC))
    hviab (AC.live_locks_of_stored_before (hac.upTo (hrun.time_nonneg i)) K
      (AC.CommitteePAt.upTo hrun.time_mono hrun.antitone hK.facts.hP _)
      (hK.cs2 (s + 1) (by rw [AC.ts_succ]; linarith) (hti.trans hib) _ (hrun.time_nonneg i) hib)
      hy (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩) hs ?_ fun z hz k hk ev hv hse => ?_)
    (AC.Growing.writer_merged hac hx hu hy hc hs
      (KernelProof.service_syncACAt hrun hsvc ((AC.le_gbar g).trans hgs)))
  · rw [Compose.Growing.projAC_upTo_state hrun le_rfl]
    refine AC.Growing.slow_stored_locks_of_same_label hac hx hy hsl hcb hib hslot.ge
      fun n hn hns q R RV hxq hqb hR k O CV hyk hkb hO => ?_
    have hgn : gbar g ≤ sp.ts n := hm.trans ((AC.ts_le_iff sp).mpr (by omega))
    have hwin := hsvc.ac_service_at hrun (lo := g) (hi := b) le_rfl
    have hreset {z q} (hz : z ∈ H (tr.time q)) (r) (hr : r ≤ q)
        (hrs : tr.projAC.RestartAt z r) : tr.time r ≤ sp.ts n :=
      (hnr z r (hrun.antitone (hrun.time_mono hr) hz) (Compose.projAC_restartAt.mp hrs)).trans hgn
    rcases hO with hO | hO
    · exact AC.Growing.result_result_compatible_window_before_at hac hwin ((AC.le_gbar g).trans hgn)
        hxq hyk hR hO hqb hkb (hreset hxq) (hreset hyk)
    · exact AC.Growing.result_optimistic_compatible_window_before_at hac hwin
        ((AC.le_gbar g).trans hgn) hxq hyk hR hO hqb hkb (hreset hxq)
        (fun v hv => hK.facts.hP.1 _ x hxq q (fun _ hk => hrun.time_mono hk.le) n v hv)
        (hK.facts.hsize n)
  · obtain ⟨hkt, hv⟩ := AC.upTo_voteAt.mp hv
    exact hearlier z k hk (hrun.antitone hkt hz) ev hv hse

end Transfer

/-- **The heads after a regular write in a frame window**: the honest votes of every slot after a
fast or slow lock of slot `s ≥ s₀` extend its selection, and so do the honest proposals from slot
`s + 2` on. The slow window of the lock may start before the frame window, but not before `ḡ`:
results of one slot are compatible across a change of the maximum height. -/
theorem regular_later_heads_at
    {g b : Time} {s₀ s N M : Nat} {isTop : Prop}
    {J D : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr H (sp.ts s₀) (sp.ts N + sp.Δ) M isTop J)
    {K : AC.CommitteeDict sp.n}
    (hrun : Growing.GoldilocksRun proposer dg H tr (AC.committeeStart sp.genesisRoot K))
    (hnc : Compose.NoCollRun dg tr) (hsvc : Healing.Growing.ACResetService tr H g)
    (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    (hf : CertsAgree tr H b)
    (hcatch : Healing.Growing.CatchRun tr H g (2 * sp.Δ))
    (hnr : Healing.Growing.NoRestartAfter tr H (gbar g))
    (hs₀ : s₀ ≤ s) (hm : gbar g + 4 * sp.Δ ≤ sp.ts s₀)
    (hslow : gbar g ≤ sp.ts ((s₀ : Int) - sp.k)) (hsN : s + 2 ≤ N)
    (hmb : sp.ts N + sp.Δ ≤ b)
    {x : Fin sp.n} {c : Nat} (hx : x ∈ H (tr.time c))
    (horigin : (∃ CV, AC.FastUpdateAt tr.projAC x c s D CV) ∨
      AC.SlowLockAt tr.projAC x c s D) (hK : CommitteeHalfUpTo tr H K g b) :
    ∀ r, s + 1 ≤ r → r ≤ N →
      (∀ y i e, y ∈ H (tr.time i) → AC.VoteAt tr.projAC y i e → e.msg.slot = r →
        AC.VoteExtends (tr.HonestBlocksAt H) e.msg D) ∧
      (s + 2 ≤ r → ∀ y i ell, y ∈ H (tr.time i) → tr.projAC.CallAt y i ell →
        ell.call = .proposal → tr.time i = sp.ts r → ∀ d pay,
        (AC.acProposal sp (tr.projAC.state y i) ell.frame (tr.time i)).2 = some (d, pay) →
          Anc (tr.HonestBlocksAt H) D d.head) := by
  have hΔ := sp.toParams.hΔ
  have hts {a b : Nat} (hab : a ≤ b) : sp.ts a ≤ sp.ts b :=
    (AC.ts_le_iff sp).mpr (by exact_mod_cast hab)
  have hstep (a : Nat) : sp.ts (a + 1 : Nat) = sp.ts a + 4 * sp.Δ := AC.ts_succ a
  have h6 : sp.ts s + 6 * sp.Δ ≤ sp.ts N + sp.Δ := by linarith [hts hsN, hstep s, hstep (s + 1)]
  have hts₀ := hts hs₀
  have hgs : gbar g ≤ sp.ts s := by linarith
  obtain ⟨C, CV, hres, hcs, hDC, htransfer⟩ : ∃ C CV, AC.ResultAt tr.projAC x c s C CV ∧
      tr.time c = sp.ts s + 6 * sp.Δ ∧ Anc (tr.HonestBlocksAt H) D C ∧
      (∀ y i ell e, y ∈ H (tr.time i) → AC.CastAt tr.projAC y i ell e →
        e.msg.slot = s + 1 → tr.time i ≤ sp.ts s + 6 * sp.Δ →
        Anc (tr.HonestBlocksAt H) (Node.frame (tr.state y i)).F D →
        AC.ViableAtVote ell e (s + 1) D →
        (∀ z k ev, k < i → z ∈ H (tr.time k) → AC.VoteAt tr.projAC z k ev →
          ev.msg.slot = s + 1 → AC.VoteExtends (tr.HonestBlocksAt H) ev.msg D) →
        AC.VoteExtends (tr.HonestBlocksAt H) e.msg D) := by
    rcases horigin with ⟨CV, hfu⟩ | hsl
    · obtain ⟨ell, C, hu, hconf, hsel, -⟩ := id hfu
      refine ⟨C, _, ⟨ell, hu, hconf, rfl⟩, hu.2.2.1, (AC.deepest_mem hsel).1.1.2.2.mono
        (Compose.Growing.frameIn_at hrun hnc hx hu.1).2, fun y i ℓ e hy hc hs hib hFD hv ih => ?_⟩
      rw [← Compose.Growing.frame_of_projAC_at hrun hy hc.1] at hFD
      exact vote_extends_fast_lock hrun hnc hsvc hawake hcatch hnr hK hgs hx hy hc hs
        (hib.trans (h6.trans hmb)) hFD hv (fun z k hki hz e he hs => ih z k e hki hz he hs)
        (Or.inl hfu)
    · obtain ⟨ell, C, hu, hconf, hsel⟩ := id hsl
      refine ⟨C, _, ⟨ell, hu, hconf, rfl⟩, hu.2.2.1, (AC.deepest_mem hsel).1.1.2.2.mono
        (Compose.Growing.frameIn_at hrun hnc hx hu.1).2, fun y i ℓ e hy hc hs hib hFD hv ih => ?_⟩
      rw [← Compose.Growing.frame_of_projAC_at hrun hy hc.1] at hFD
      have hts := (AC.ts_le_iff sp).mpr (show (s₀ : Int) - sp.k ≤ (s : Int) - sp.k + 1 by omega)
      exact vote_extends_slow_lock hrun hnc hsvc hcatch hnr hK hgs hx hy hc hs
        (hib.trans (h6.trans hmb)) hFD hv (fun z k hki hz e he hs => ih z k e hki hz he hs) hsl
        (hu.2.2.1.trans_le (h6.trans hmb)) (hslow.trans hts)
  -- an honest supporter of the result, voting in slot `s` on a block `Q` above `D`
  obtain ⟨z, q, hz, -, e, ⟨ell, hc⟩, -, hes, Q, hQU, hQr, hCQ⟩ :=
    Healing.Growing.KernelProof.result_honest_supporter_before_at hrun hnc hsvc hawake hcatch hnr
      (by linarith) hx hres (hcs.trans_le (h6.trans hmb)) hK
  obtain ⟨hqt, htq⟩ := Compose.Growing.cast_time_at hrun hnc hz hc
  rw [hes] at hqt htq
  have hqhi : tr.time q ≤ sp.ts N + sp.Δ := by linarith
  -- a viable head above that vote is a witness of the window
  obtain ⟨W, hW, hvW, hDW⟩ := Healing.Growing.vote_viable_witness_at hrun hnc hf hz
    (hqhi.trans hmb) hc ⟨Q, hQU, hQr, hDC.trans hCQ⟩
  have hwindow := hframe.mono hts₀ le_rfl
  have hQ := hW
  rw [Compose.Growing.frame_of_projAC_at hrun hz hc.1, Node.frame_eq, Store.toFrame_tree] at hQ
  have hwit := Healing.Growing.early_witness_viable hrun hwindow hz hqt hqhi hc.1 hvW
  have hw := Healing.windowWitness_of_frameWindow hrun hnc hwindow hf hmb hz hQ.1 hwit
  have hfin (y : Fin sp.n) (i : Nat) (hy : y ∈ H (tr.time i))
      (hlo : sp.ts s ≤ tr.time i) (hhi : tr.time i ≤ sp.ts N + sp.Δ) :=
    hwindow.finalized_below_descendant_at hrun hnc hy hz hz
      hf (hhi.trans hmb) (hqhi.trans hmb) hlo hhi hQ.1 hwit hQ.1 .refl
  have hbase := Healing.Growing.next_votes_of_windowWitness_at hrun hnc hsvc hawake
    hcatch hgs (by linarith [hstep s]) hz (by linarith) hc.1 hW
    (hw.mono le_rfl h6) (fun y i hy hlo hhi => hfin y i hy hlo (hhi.trans h6)) hDW htransfer
  exact Shadow.PU.Growing.later_heads_of_windowWitness_at hrun hnc hsvc hawake
    hcatch hnr hgs hmb hz (by linarith) hc.1 hW hw hfin hDW hbase hK

end Consensus.Goldilocks.Healing.PU

end

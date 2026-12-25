module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.PreAdvance
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Cut.Reset
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.CallLag
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.FrameLag
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AnchorPrefix
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.FreshLock
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Geo
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Records
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Client
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.ProposalJustifiesSigned
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Transport
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.OptimisticPrefix
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.PrefixBase
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Relay
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo

public section

/-! # Finite healing service carries historical votes

The receiver is read on its own honest prefix. A sender need only be honest
at its send or acceptance, not when the receiver later casts.
-/

namespace Consensus.Goldilocks.Healing.Growing.KernelProof

open AC (ACParams Payload Vote gbar)
open Compose.Growing

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {ini : Fin sp.n → (goldilocksNode sp).State}

/-- The post-GST portion of finite service, projected to AC. -/
theorem service_syncACAt
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    {g lo hi : Time} (hsvc : ACResetService tr H g) (hg : g ≤ lo) :
    SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H) lo hi tr.projAC :=
  hsvc.syncACAt hrun hg

/-- Catch transfers a historically honest acceptance to an independently honest reader. -/
theorem service_catch_at
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    {g : Time} (hcatch : CatchRun tr H g (2 * sp.Δ)) {w : Fin sp.n} {kw : Nat}
    {B : AC.Blk sp.n (List (FG.Att sp.n))} (hw : w ∈ H (tr.time kw))
    (ha : tr.projAC.AcceptAt w kw B) (hkw : tr.time kw < gbar g) {y : Fin sp.n} {i : Nat}
    {ell : ACLabel (goldilocksNode sp)} (hy : y ∈ H (tr.time i))
    (hcy : tr.projAC.CallAt y i ell) (hi : gbar g + 2 * sp.Δ ≤ tr.time i)
    (hanc : Anc (tr.HonestBlocksAt H) ell.frame.F B) :
    ∃ k ≤ i, tr.projAC.AcceptAt y k B ∧ tr.time k < gbar g + 2 * sp.Δ := by
  exact Consensus.Goldilocks.Growing.LocalRun.acCatchAt hrun.toLocalRun
    hcatch hw ha hkw hy hcy hi hanc

/-- Historical sends after `ḡ` and historical accepted heads reach the next-slot cast. -/
theorem carry_of_service_senders_atWith
    {acini : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    {g : Time} {s : Nat}
    (hsync : SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H)
      g (sp.ts s + 2 * sp.Δ) tr.projAC)
    (hcatch : ∀ w kw B, w ∈ H (tr.time kw) → tr.projAC.AcceptAt w kw B →
      tr.time kw < gbar g → ∀ y i ell, y ∈ H (tr.time i) →
      tr.projAC.CallAt y i ell → gbar g + 2 * sp.Δ ≤ tr.time i →
      Anc (tr.HonestBlocksAt H) ell.frame.F B →
      ∃ k ≤ i, tr.projAC.AcceptAt y k B ∧ tr.time k < gbar g + 2 * sp.Δ)
    (hts : gbar g ≤ sp.ts s)
    {y : Fin sp.n} {i : Nat} {ell : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hy : y ∈ H (tr.time i))
    (hcast : AC.CastAt tr.projAC y i ell e) (hs : e.msg.slot = s + 1) {CV : Set (Vote sp.n)}
    (hW : ∀ v ∈ CV, v.slot = s ∧
      (∃ w k, w ∈ H (tr.time k) ∧ tr.projAC.SendOrAdmit w k v ∧ sp.ts s ≤ tr.time k ∧
        tr.time k < sp.ts s + 2 * sp.Δ) ∧
      ∃ Hv : AC.Blk sp.n (List (FG.Att sp.n)), Hv.root = v.head ∧
        Anc (tr.HonestBlocksAt H) ell.frame.F Hv ∧
        (Hv.root = sp.genesisRoot ∨ ∃ w k, w ∈ H (tr.time k) ∧ tr.projAC.AcceptAt w k Hv ∧
          tr.time k < sp.ts s + 2 * sp.Δ)) :
    AC.CarryAt tr.projAC (tr.HonestBlocksAt H) y i e s CV := by
  have hm := hac.localRun.time_mono
  have hΔ := sp.toParams.hΔ
  have hd : 0 ≤ tr.time i := hac.localRun.time_nonneg i
  have hr : ACLocalRun _ (H (tr.time i)) _ (tr.projAC.upTo (tr.time i)) _ := (hac.upTo hd).localRun
  have hc' := AC.upTo_castAt.mpr ⟨le_rfl, hcast⟩
  have hgg := AC.le_gbar g
  have hti : sp.ts s + 4 * sp.Δ ≤ tr.time i := by
    have hsl : e.msg.slot = sp.slot (tr.time i) := (AC.castAt_spec hr hy hc').2.1
    exact AC.ts_succ (sp := sp) s ▸ (AC.ts_le_iff_le_slot sp hd _).2 (by rw [← hsl, hs])
  have hdeadline {k : Nat} (hk : k ≤ i) (τ : Time) :
      ACTrace.deadline (tr.projAC.upTo (tr.time i)) y k τ = tr.projAC.deadline y k τ :=
    ACTrace.upTo_deadline hm (hm hk) τ
  have hcarry := carryAt_of_delivered hr hac.vstart hy hc' hs (CV := CV) fun v hv => by
    obtain ⟨hvs, ⟨w, k, hwk, hsend, hk1, hk2⟩, Hv, hHvr, hFHv, hacc⟩ := hW v hv
    refine ⟨hvs, ⟨tr.time k, hk1, hk2, fun hdl => ?_⟩, Hv, hHvr, ?_⟩
    · rw [hdeadline le_rfl] at hdl
      exact (AC.upTo_messageServedBefore hm le_rfl).2 ((AC.messageServedBefore_iff _ _ _ _).mpr
        (Or.inl (hsync.1 w k v hwk hsend (hgg.trans (hts.trans hk1)) hk2.le y i ell hy hcast.1
          hdl)))
    rcases hacc with hg | ⟨w', kw, hwkw, hkw, hkwt⟩
    · exact Or.inr (Or.inl hg)
    by_cases hgk : g ≤ tr.time kw
    · refine Or.inl ⟨tr.time kw, hkwt, fun hdl => ?_⟩
      rw [hdeadline le_rfl] at hdl
      obtain ⟨ky, hky, hacc, hkyt⟩ := hsync.2 w' kw Hv hwkw hkw hgk hkwt.le y i ell
        hy hcast.1 hdl hFHv
      exact ⟨ky, hky, ACTrace.upTo_acceptAt.mpr ⟨hm hky, hacc⟩, by rwa [hdeadline hky]⟩
    · obtain ⟨ky, hky, hacc, hkyt⟩ := hcatch w' kw Hv hwkw hkw
        (lt_of_lt_of_le (not_le.mp hgk) hgg) y i ell hy hcast.1 (by linarith) hFHv
      exact Or.inr (Or.inr ⟨ky, ACTrace.upTo_acceptAt.mpr ⟨hm hky, hacc⟩,
        show tr.time ky < sp.ts s + 3 * sp.Δ by linarith⟩)
  refine ⟨hcarry.awake.1, hcarry.joined, fun v hv => ?_, hcarry.holds⟩
  obtain ⟨Hv, hHv, hHvr, hacc⟩ := hcarry.heads v hv
  exact ⟨Hv, hHv, hHvr, fun X hX => (hacc X hX).imp_right
    fun ⟨k, hk, hkt⟩ => ⟨k, (ACTrace.upTo_acceptAt.mp hk).2, hkt⟩⟩

/-- Either writer's counted votes reach the next cast after historical release. -/
theorem writer_carry_service_at
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {g : Time} (hsvc : ACResetService tr H g)
    (hcatch : CatchRun tr H g (2 * sp.Δ)) {s : Nat} (hts : gbar g ≤ sp.ts s)
    {x y : Fin sp.n} {c i : Nat} (hx : x ∈ H (tr.time c)) (hy : y ∈ H (tr.time i))
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)}
    (hw : AC.ResultAt tr.projAC x c s C CV ∨ AC.OptimisticLockAt tr.projAC x c s C CV)
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ell e) (hes : e.msg.slot = s + 1)
    (hFC : Anc (tr.HonestBlocksAt H) ell.frame.F C) :
    AC.CarryAt tr.projAC (tr.HonestBlocksAt H) y i e s CV := by
  refine carry_of_service_senders_atWith (goldilocks_ac_projection_from hrun hnc)
    (service_syncACAt hrun hsvc le_rfl)
    (fun _ _ _ hw ha ht _ _ _ hy hc hi hanc =>
      service_catch_at hrun hcatch hw ha ht hy hc hi hanc) hts hy hc hes fun v hv => ?_
  obtain ⟨hvs, ⟨k, hk⟩, Hv, -, hroot, hanc, hacc⟩ := writer_votes_at hrun hnc hx hw v hv
  exact ⟨hvs, ⟨x, k, hk⟩, Hv, hroot, hFC.trans hanc, hacc.imp_right fun ⟨k, hk⟩ => ⟨x, k, hk⟩⟩

/-- A regular result's counted votes reach the next-slot cast even after its writer's compromise. -/
theorem result_carry_service_at
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {g : Time} (hsvc : ACResetService tr H g)
    (hcatch : CatchRun tr H g (2 * sp.Δ)) {s : Nat} (hts : gbar g ≤ sp.ts s)
    {x y : Fin sp.n} {c i : Nat} (hx : x ∈ H (tr.time c)) (hy : y ∈ H (tr.time i))
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)}
    (hres : AC.ResultAt tr.projAC x c s C CV)
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ell e) (hes : e.msg.slot = s + 1)
    (hFC : Anc (tr.HonestBlocksAt H) ell.frame.F C) :
    AC.CarryAt tr.projAC (tr.HonestBlocksAt H) y i e s CV :=
  writer_carry_service_at hrun hnc hsvc hcatch hts hx hy (Or.inl hres) hc hes hFC

/-- A viable prefix of an optimistic write is below the next-slot head walk's result: the write's
counted votes are carried to the cast. -/
theorem optimistic_prefix_before_at {K : AC.CommitteeDict sp.n}
    {g b : Time} (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr
      (AC.committeeStart sp.genesisRoot K))
    (hnc : Compose.NoCollRun dg tr) (hsvc : ACResetService tr H g)
    (_hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    (hcatch : CatchRun tr H g (2 * sp.Δ)) {s : Nat} (hm : gbar g ≤ sp.ts s)
    {x y : Fin sp.n} {c i : Nat} (hx : x ∈ H (tr.time c)) (hy : y ∈ H (tr.time i))
    {D B : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (AC.Vote sp.n)}
    (hopt : AC.OptimisticLockAt tr.projAC x c s D CV)
    (hBD : Anc (tr.HonestBlocksAt H) B D)
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ell e) (hes : e.msg.slot = s + 1)
    (hib : tr.time i ≤ b) (hFD : Anc (tr.HonestBlocksAt H) ell.frame.F D)
    (hB : B ∈ ell.frame.viableTree (AC.voterBlockTree sp e.readPoint ell.frame (s + 1)))
    (haB : ell.frame.Anc (AC.getAnchor sp e.readPoint ell.frame (tr.time i)) B)
    (hK : CommitteeHalfUpTo tr H K g b) :
    ell.frame.Anc B (AC.getHead sp e.readPoint ell.frame (tr.time i)
      (ell.frame.viableTree (AC.voterBlockTree sp e.readPoint ell.frame (s + 1)))
      (AC.mergedVoteView sp e.readPoint ell.frame (s + 1)) s) := by
  have hti := (Compose.Growing.cast_time_at hrun hnc hy hc).1
  rw [hes, AC.ts_succ] at hti
  rw [← AC.viableTree_voteDomain_eq_of_viable ⟨B, hB⟩]
  exact AC.Growing.optimistic_prefix_of_carry_at (goldilocks_ac_projection_from hrun hnc) K
    hK.facts.hP (hK.facts.committeeTAt hrun hnc) hK.facts.hsize hx hopt hBD
    (hK.cs2 s hm (by linarith [sp.toParams.hΔ]) _ (hrun.time_nonneg i) hib) hy hc hes
    (writer_carry_service_at hrun hnc hsvc hcatch hm hx hy (Or.inr hopt) hc hes hFD)
    (AC.viableTree_voterBlockTree_subset_voteDomain hB) haB

end Consensus.Goldilocks.Healing.Growing.KernelProof

end

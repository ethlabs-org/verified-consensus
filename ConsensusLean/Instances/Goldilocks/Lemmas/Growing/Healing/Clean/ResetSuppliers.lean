module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.GrowingPremises
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.AC.Growing
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Compose.Growing.Run
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Pool
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Writer
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.HalfCommittee
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Trees
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.SlowLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Projection
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Arith
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.ServiceCarry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count

public section

/-! # The reset-form suppliers of the finite latest-result and fast-source inductions

The reset-form facts of the clean cluster's inductions, read with each node honest at its own
cut.

* `reset_syncACAt`: from the GST on, the reset service is AC synchrony on the projection, with each
  sender honest at its send or acceptance and each recipient at its call;
* `carry_of_senders`: `Carry_y` for slot-`s` votes, each sent or admitted in `[t_s, t_s + 2Δ)` by
  a node honest then, with heads above the voter's `Σ.F` that are genesis or accepted while
  honest before `t_s + 2Δ`. The deliveries come from the reset service, a head accepted before
  the GST from the catch-up `Catch(2Δ)` (`carry_of_service_senders_atWith`);
* `result_carry_reset_at`, `honest_votes_carry_reset_at`: its instances for the counted votes of a
  result (its writer honest at its update) and for the label-`m` votes of nodes honest at them;
* `writer_merged_reset_at`: the writer-pool merge under that synchrony from `t_s`;
* `live_locks_of_stored_at`: the live locks at a first-successor vote from the stored-lock
  comparisons, the fault bound at the voter's cut and the earlier votes (the static argument on
  the prefix through the vote). -/

namespace Consensus.Goldilocks.Healing.Growing.KernelProof

open AC (ACParams Payload gbar)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {g ΔF a : Time}
variable {hold : Time}

/-- **CS at a slot committee on the AC projection**: from the reset's cut on, the committee
members honest at the later cut are awake and joined at the earlier cut. -/
theorem faultBoundK_late_at
    {b : Time} {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold) {s : Nat}
    (hgs : gbar g ≤ sp.ts s) (hsb : sp.ts s ≤ b)
    {t d : Time} (ht : cutZ sp.toParams g ≤ t) (htd : t ≤ d) (hdb : d ≤ b) :
    AC.FaultBoundK (Generic.dictOfTime sp cm) s tr.projAC (H d) t := by
  have hgt := ProtocolBlocks.gbar_le_of_cutZ_le sp ht
  have ht0 : 0 ≤ t := (AC.gbar_nonneg g).trans hgt
  have hprev : gbar g ≤ sp.ts ((sp.slot t : Int) - 1) := by
    have hnext := (AC.ts_le_iff_le_slot sp ht0 ((sp.slot t : Int) + 1)).not.mpr (by omega)
    have hcut := ProtocolBlocks.lt_cutZ sp g
    simp only [ACParams.ts, not_le] at hnext ⊢
    linarith
  have hsub : (Generic.dictOfTime sp cm).committee s ∩ H d ⊆
      (Generic.dictOfTime sp cm).committee s ∩
        {y | y ∈ H d ∧ tr.projAC.awake y t ∧ AC.JoinedAt tr.projAC y t} := by
    rintro z ⟨hzK, hzd⟩
    have hz := hp.run.antitone htd hzd
    exact ⟨hzK, hzd, hp.awake z t hz hgt (htd.trans hdb), fun k hk hkt =>
      (hp.noRestart z k (hp.run.antitone hkt hz) (Compose.projAC_restartAt.mp hk)
        (hkt.trans (htd.trans hdb))).trans hprev⟩
  have hf := hp.committee_cs2_at hgs hsb (ht0.trans htd) hdb
  have hsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard
    ((Generic.dictOfTime sp cm).committee s) (H d) (Set.toFinite _)
  rw [hp.committeeFacts.hsize s, Set.sdiff_eq] at hsplit
  exact lt_of_lt_of_le (by omega) (Set.ncard_le_ncard hsub)

end Consensus.Goldilocks.Healing.Growing.KernelProof

namespace Consensus.Goldilocks.Healing.Growing.KernelProof

open AC (ACParams Payload Vote gbar)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n} {g ΔF a b : Time}
variable {hold : Time}

/-- A cast of a node honest at its cut, read on the prefix through its time: its frame is held
while honest, its head is in the frame above `F` by the slot's `Δ`, and its slot is the
cut's. -/
theorem castAt_facts_at {ini}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ℓ : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hcast : AC.CastAt tr.projAC y i ℓ e) :
    (FrameOK ℓ.frame ∧ ℓ.frame.tree ⊆ tr.HonestBlocksAt H) ∧
      ((∃ Hd ∈ ℓ.frame.tree, Hd.root = e.msg.head ∧ ℓ.frame.Anc ℓ.frame.F Hd) ∧
        tr.time i ≤ sp.ts e.msg.slot + sp.Δ) ∧
      e.msg.slot = sp.slot (tr.time i) :=
  ⟨Compose.Growing.frameIn_at hrun hnc hy hcast.1,
    Compose.Growing.cast_head_fcRoot_at hrun hnc hy hcast,
    (Compose.Growing.castAt_spec_at hrun hnc hy hcast).2.1⟩

/-! ### The reset service on the AC projection -/

/-- **The reset service gives AC synchrony** on every source window from the GST on, with each
sender honest at its send or acceptance and each recipient at its call. -/
theorem reset_syncACAt
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold) {lo hi : Time}
    (hg : g ≤ lo) :
    SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H) lo hi tr.projAC :=
  hp.sync.toAC.syncACAt hp.run hg

/-! ### Carries after the reset -/

/-- **`Carry_y` from senders honest at their sends, after the reset's cut**: for a node honest at
its slot-`(s+1)` vote, the slot-`s` votes each sent or admitted at a time in `[t_s, t_s + 2Δ)` by
a node honest then, with heads above the voter's `Σ.F` that are genesis or accepted while honest
before `t_s + 2Δ`. Each delivery comes from the reset service, a pre-GST acceptance from the
catch-up. -/
theorem carry_of_senders {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {s : Nat} (hts : cutZ sp.toParams g ≤ sp.ts s)
    {y : Fin sp.n} {i : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hy : y ∈ H (tr.time i))
    (hcast : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1) {CV : Set (Vote sp.n)}
    (hW : ∀ v ∈ CV, v.slot = s ∧
      (∃ w k, w ∈ H (tr.time k) ∧ tr.projAC.SendOrAdmit w k v ∧ sp.ts s ≤ tr.time k ∧
        tr.time k < sp.ts s + 2 * sp.Δ) ∧
      ∃ Hv : AC.Blk sp.n (List (FG.Att sp.n)), Hv.root = v.head ∧
        Anc (tr.HonestBlocksAt H) ℓ.frame.F Hv ∧
        (Hv.root = sp.genesisRoot ∨ ∃ w k, w ∈ H (tr.time k) ∧ tr.projAC.AcceptAt w k Hv ∧
          tr.time k < sp.ts s + 2 * sp.Δ)) :
    AC.CarryAt tr.projAC (tr.HonestBlocksAt H) y i e s CV :=
  carry_of_service_senders_atWith
    (Compose.Growing.goldilocks_ac_projection_from hp.run hp.noColl) (reset_syncACAt hp le_rfl)
    (fun _ _ _ hw ha ht _ _ _ hy hc hi hanc =>
      service_catch_at hp.run hp.catchUp hw ha ht hy hc hi hanc)
    (ProtocolBlocks.gbar_le_of_cutZ_le sp hts) hy hcast hs hW

/-- **A result's counted votes reach the next voters after the reset's cut** (`Carry_y`): the
writer honest at its update, the voter at its slot-`(s+1)` vote, with the voter's `Σ.F` at or
below the result. -/
theorem result_carry_reset_at {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {x : Fin sp.n} {r s : Nat}
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)} (hx : x ∈ H (tr.time r))
    (hres : AC.ResultAt tr.projAC x r s C CV) (hts : cutZ sp.toParams g ≤ sp.ts s)
    {y : Fin sp.n} {i : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hy : y ∈ H (tr.time i))
    (hcast : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1)
    (hFC : Anc (tr.HonestBlocksAt H) ℓ.frame.F C) :
    AC.CarryAt tr.projAC (tr.HonestBlocksAt H) y i e s CV :=
  result_carry_service_at hp.run hp.noColl hp.sync hp.catchUp
    (ProtocolBlocks.gbar_le_of_cutZ_le sp hts) hx hy hres hcast hs hFC

/-- **The label-`m` votes of nodes honest at them, all extending `B`, reach a label-`(m+1)` vote
above `B`** after the reset's cut (`Carry_y`): each vote is its own voter's, sent at its cast
within `Δ` of `t_m`, with its head in its frame, accepted by its voter while honest. -/
theorem honest_votes_carry_reset_at {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {y : Fin sp.n} {i m : Nat}
    {ℓ : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hy : y ∈ H (tr.time i)) (hcast : AC.CastAt tr.projAC y i ℓ e) (hm : e.msg.slot = m + 1)
    (hts : cutZ sp.toParams g ≤ sp.ts m) {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hall : ∀ z q e', z ∈ H (tr.time q) → AC.VoteAt tr.projAC z q e' → e'.msg.slot = m →
      AC.VoteExtends (tr.HonestBlocksAt H) e'.msg B)
    (hFB : Anc (tr.HonestBlocksAt H) ℓ.frame.F B) :
    AC.CarryAt tr.projAC (tr.HonestBlocksAt H) y i e m
      {v | ∃ z q e', z ∈ H (tr.time q) ∧ AC.VoteAt tr.projAC z q e' ∧ e'.msg = v ∧
        v.slot = m} := by
  have hrun := hp.run
  have hΔ : (0 : Time) < sp.Δ := sp.toParams.hΔ
  refine carry_of_senders hp hts hy hcast hm ?_
  rintro v ⟨z, q, e', hz, ⟨ell', hc'⟩, rfl, hslot⟩
  obtain ⟨⟨-, hΦU⟩, ⟨⟨Hd, hHd, hHdr, -⟩, -⟩, -⟩ := castAt_facts_at hrun hp.noColl hz hc'
  obtain ⟨Hv, hHv, hHvr, hBHv⟩ := hall z q e' hz ⟨ell', hc'⟩ hslot
  obtain rfl : Hd = Hv :=
    (Compose.Growing.honest_blocks_coherent hrun hp.noColl).1 (hΦU hHd) hHv (hHdr.trans hHvr.symm)
  obtain ⟨htq, hqt⟩ := Compose.Growing.cast_time_at hrun hp.noColl hz hc'
  rw [hslot] at htq hqt
  refine ⟨hslot, ⟨z, q, hz, ⟨ell', hc'.1, Or.inl ⟨e', hc'.2, rfl⟩⟩, htq, by linarith⟩, Hd, hHdr,
    hFB.trans hBHv, (Compose.Growing.frame_anc_accepted_at hrun hp.noColl hz hc'.1 hHd
      .refl).imp_right fun ⟨k, hk, hacc⟩ => ?_⟩
  have hkq := hrun.time_mono hk
  exact ⟨z, k, hrun.antitone hkq hz, hacc, by linarith⟩

/-- **The next-label voter's merged view of label `s` is in the writer's pool** or names an
equivocator of it, after the reset's cut: the writer-pool merge under the AC synchrony from
`t_s` that the reset service gives. -/
theorem writer_merged_reset_at {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {x : Fin sp.n} {r s : Nat} {C : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)}
    (hx : x ∈ H (tr.time r)) (hres : AC.ResultAt tr.projAC x r s C CV)
    (hts : cutZ sp.toParams g ≤ sp.ts s) {y : Fin sp.n} {i : Nat}
    {ℓ : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hy : y ∈ H (tr.time i)) (hcast : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1) :
    ∀ v ∈ (AC.mergedVoteView sp e.readPoint ℓ.frame (s + 1)).votes, v.slot = s →
      v ∈ (tr.projAC.state x r).pool s ∨
        v.val ∈ AC.equivocators {w | w ∈ (tr.projAC.state x r).pool s} := by
  obtain ⟨ellX, hupd, -⟩ := hres
  exact AC.Growing.writer_merged
    (Compose.Growing.goldilocks_ac_projection_from hp.run hp.noColl) hx hupd hy hcast hs
    (reset_syncACAt hp ((AC.le_gbar g).trans (ProtocolBlocks.gbar_le_of_cutZ_le sp hts)))

set_option linter.unusedVariables false in
/-- **The live locks at a first-successor vote are compatible with `B`**, from the stored-lock
comparisons at the cut, the fault bound at the voter's cut and the earlier votes of nodes honest
at them: the static argument on the prefix through the vote (the growing form of
`AC.live_locks_of_stored_before`). -/
theorem live_locks_of_stored_at {ini}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) (K : AC.CommitteeDict sp.n) (hP : AC.CommitteePAt K tr.projAC H)
    {s : Nat} {B : AC.Blk sp.n (List (FG.Att sp.n))}
    {y : Fin sp.n} {i : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))}
    (hf : 2 * (K.committee (s + 1) ∩ (H (tr.time i))ᶜ).ncard < sp.committeeSize)
    (hy : y ∈ H (tr.time i)) (hcast : AC.CastAt tr.projAC y i ℓ e)
    (hes : e.msg.slot = s + 1) (hB : B ∈ ℓ.frame.tree)
    (hstored : ∀ l ∈ (tr.projAC.state y i).locks, sp.slot (tr.time i) ≤ l.slot + sp.k →
      l.slot ≤ s → ∀ Y ∈ tr.HonestBlocksAt H, Y.root = l.block →
        Compatible (tr.HonestBlocksAt H) Y B)
    (hE : AC.EarlierVotesExtendAt tr.projAC H (tr.HonestBlocksAt H) i (s + 1) B) :
    ∀ L ∈ AC.liveLockBlocks sp e.readPoint.locks ℓ.frame (tr.time i),
      Compatible (tr.HonestBlocksAt H) L B := by
  refine AC.live_locks_of_stored_before
    ((Compose.Growing.goldilocks_ac_projection_from hrun hnc).upTo (hrun.time_nonneg i)) K
    (AC.CommitteePAt.upTo hrun.time_mono hrun.antitone hP _) hf hy
    (AC.upTo_castAt.mpr ⟨le_rfl, hcast⟩) hes
    (by rwa [Compose.Growing.projAC_upTo_state hrun le_rfl]) fun x hx j hj e' hv hslot => ?_
  obtain ⟨hjd, hv⟩ := AC.upTo_voteAt.mp hv
  exact hE x j hj (hrun.antitone hjd hx) e' hv hslot

end Consensus.Goldilocks.Healing.Growing.KernelProof

end

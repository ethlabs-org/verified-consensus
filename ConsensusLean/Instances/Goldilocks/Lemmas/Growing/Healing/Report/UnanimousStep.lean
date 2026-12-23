module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.ProposalCore
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.ServiceCarry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.VoteFrozen
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Next
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transport
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Trivial
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.PivotBase
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Propagating an AC prefix through a slot

The caller supplies viability at the reading call, or shows the frame's finality already
extends the prefix. Cast induction is independent of the transfer rule: a unanimous batch,
an optimistic selection, or a regular result can supply the transfer above finality.
-/

namespace Consensus.Goldilocks.Healing.Growing.UnanimousStep

open AC (ACParams Payload gbar)
open Compose.Growing (acRun_upTo castAt_spec_at cast_head_fcRoot_at)

variable {sp : ACParams} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ini : Fin sp.n → (goldilocksNode sp).State}
  {g ΔF b hold : Time} {m : Nat} {P : AC.Blk sp.n (List (FG.Att sp.n))}

/-- A historical witness in the early part of the previous slot reaches the next read before
freeze, whether the read is a cast or a proposal. -/
theorem relay_before_freeze_atWith {acini : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    (hsync : SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H)
      g (sp.ts m + 2 * sp.Δ) tr.projAC)
    (hcatch : ∀ w kw B, w ∈ H (tr.time kw) → tr.projAC.AcceptAt w kw B →
      tr.time kw < gbar g → ∀ y i ell, y ∈ H (tr.time i) →
      tr.projAC.CallAt y i ell → gbar g + 2 * sp.Δ ≤ tr.time i →
      Anc (tr.HonestBlocksAt H) ell.frame.F B →
      ∃ k ≤ i, tr.projAC.AcceptAt y k B ∧ tr.time k < gbar g + 2 * sp.Δ)
    (hm : gbar g ≤ sp.ts m) {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y i ell)
    (hti : sp.ts (m + 1 : Nat) ≤ tr.time i)
    (hrs : ∀ k ≤ i, tr.projAC.RestartAt y k → tr.time k ≤ sp.ts m)
    (hPU : P ∈ tr.HonestBlocksAt H)
    (hsource : P.root = sp.genesisRoot ∨ ∃ z q, z ∈ H (tr.time q) ∧
      tr.projAC.AcceptAt z q P ∧ tr.time q < sp.ts m + 2 * sp.Δ)
    (hFP : Anc (tr.HonestBlocksAt H) ell.frame.F P) :
    P ∈ ell.frame.tree ∧ (P.root = sp.genesisRoot ∨
      ∃ k ≤ i, tr.projAC.AcceptAt y k P ∧ tr.time k < sp.ts m + 3 * sp.Δ) := by
  have hr := (hac.upTo (hac.localRun.time_nonneg i)).localRun
  have hc' := (Trace.upTo_callAt _).mpr ⟨le_rfl, hc⟩
  have hΔ := sp.toParams.hΔ
  have hts := AC.ts_succ m (sp := sp)
  rcases hsource with hg | ⟨z, q, hz, hq, hqt⟩
  · obtain ⟨G, hG, hGr, hGp⟩ := AC.genesis_mem_of_call sp hr hy i ell hc'
    obtain rfl : P = G := hac.localRun.coherent.1 hPU hG (hg.trans hGr.symm)
    rcases hFP.cases_tail with he | ⟨X, _, hXP⟩
    · exact ⟨he ▸ (AC.frameIn_of_callAt hr hy hc').1.rooted.1, Or.inl hg⟩
    · exact absurd (hXP.2.2.symm.trans hGp) (Option.some_ne_none _)
  have hdl : ∀ k ≤ i, tr.projAC.deadline y k (tr.time q) < sp.ts m + 3 * sp.Δ := fun k hk => by
    have h : tr.projAC.deadline y k (tr.time q) ≤ max (tr.time q) (sp.ts m) + sp.Δ :=
      Compose.ac_deadline_le_of_restarts (fun r hri hrr => hrs r (hri.trans hk) hrr) _
    linarith [max_lt hqt (show sp.ts m < sp.ts m + 2 * sp.Δ by linarith)]
  obtain ⟨k, hki, hk, hkt⟩ : ∃ k ≤ i, tr.projAC.AcceptAt y k P ∧
      tr.time k < sp.ts m + 3 * sp.Δ := by
    by_cases hqg : gbar g ≤ tr.time q
    · obtain ⟨k, hki, hk, hkt⟩ := hsync.2 z q P hz hq
        ((AC.le_gbar g).trans hqg) hqt.le y i ell hy hc
        (by change tr.projAC.deadline y i (tr.time q) ≤ tr.time i
            have := hdl i le_rfl
            linarith) hFP
      exact ⟨k, hki, hk, hkt.trans (hdl k hki)⟩
    · obtain ⟨k, hki, hk, hkt⟩ := hcatch z q P hz hq
        (lt_of_not_ge hqg) y i ell hy hc (by linarith) hFP
      exact ⟨k, hki, hk, by linarith⟩
  exact ⟨AC.mem_tree_of_acceptAt sp hr hy
    (ACTrace.upTo_acceptAt.mpr ⟨hac.localRun.time_mono hki, hk⟩) hki hc' hFP,
    Or.inr ⟨k, hki, hk, hkt⟩⟩

/-- Stock service supplies the native historical witness relay. -/
theorem relay_before_freeze_at
    (hrun : Growing.GoldilocksRun proposer dg H tr ini) (hnc : Compose.NoCollRun dg tr)
    (hsvc : ResetService tr H g ΔF b hold) (hcatch : CatchRun tr H g (2 * sp.Δ))
    (hm : gbar g ≤ sp.ts m) {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y i ell)
    (hti : sp.ts (m + 1 : Nat) ≤ tr.time i)
    (hrs : ∀ k ≤ i, tr.projAC.RestartAt y k → tr.time k ≤ sp.ts m)
    (hPU : P ∈ tr.HonestBlocksAt H)
    (hsource : P.root = sp.genesisRoot ∨ ∃ z q, z ∈ H (tr.time q) ∧
      tr.projAC.AcceptAt z q P ∧ tr.time q < sp.ts m + 2 * sp.Δ)
    (hFP : Anc (tr.HonestBlocksAt H) ell.frame.F P) :
    P ∈ ell.frame.tree ∧ (P.root = sp.genesisRoot ∨
      ∃ k ≤ i, tr.projAC.AcceptAt y k P ∧ tr.time k < sp.ts m + 3 * sp.Δ) :=
  relay_before_freeze_atWith (Compose.Growing.goldilocks_ac_projection_from hrun hnc)
    (KernelProof.service_syncACAt hrun hsvc le_rfl)
    (fun _ _ _ hw ha ht _ _ _ hy hc hi hanc =>
      KernelProof.service_catch_at hrun hcatch hw ha ht hy hc hi hanc)
    hm hy hc hti hrs hPU hsource hFP

/-- A successful proposal extends the finalized root of its call frame. -/
theorem proposal_extends_finalized_at
    (hrun : Growing.GoldilocksRun proposer dg H tr ini) (hnc : Compose.NoCollRun dg tr)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y i ell)
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hd : (AC.acProposal sp (tr.projAC.state y i) ell.frame (tr.time i)).2 = some (d, pay)) :
    Anc (tr.HonestBlocksAt H) ell.frame.F d.head := by
  obtain ⟨hΦ, hsub⟩ := Compose.Growing.frameIn_at hrun hnc hy hc
  obtain ⟨hs, hh⟩ := Compose.acProposal_start_anc_head hΦ hd
  exact Anc.mono hsub (Relation.ReflTransGen.trans (hΦ.rooted.2 _ hs) hh)

/-- The batch transfer at a cast where the prefix is viable and above finality. Counting only
nodes still honest at this cut is sufficient; carry itself includes historically honest votes. -/
theorem next_vote_of_batch_atWith {acini : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    (hsync : SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H)
      g (sp.ts m + 2 * sp.Δ) tr.projAC)
    (hcatch : ∀ w kw B, w ∈ H (tr.time kw) → tr.projAC.AcceptAt w kw B →
      tr.time kw < gbar g → ∀ y i ell, y ∈ H (tr.time i) →
      tr.projAC.CallAt y i ell → gbar g + 2 * sp.Δ ≤ tr.time i →
      Anc (tr.HonestBlocksAt H) ell.frame.F B →
      ∃ k ≤ i, tr.projAC.AcceptAt y k B ∧ tr.time k < gbar g + 2 * sp.Δ)
    (hext : ∀ x j e, x ∈ H (tr.time j) → AC.VoteAt tr.projAC x j e → tr.time j ≤ b →
      e.msg.slot = m → AC.VoteExtends (tr.HonestBlocksAt H) e.msg P)
    (hg : gbar g ≤ sp.ts m) {K : AC.CommitteeDict sp.n}
    (hPK : AC.CommitteePAt K tr.projAC H) (hTK : AC.CommitteeTAt K tr.projAC H)
    (hsize : ∀ s, (K.committee s).ncard = sp.committeeSize)
    {y : Fin sp.n} {i : Nat} {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hy : y ∈ H (tr.time i)) (hc : AC.CastAt tr.projAC y i ell e) (hs : e.msg.slot = m + 1)
    (hib : tr.time i ≤ b)
    (hvotes : ∀ x ∈ K.committee m ∩ H (tr.time i), ∃ q e',
      AC.VoteAt tr.projAC x q e' ∧ e'.msg.slot = m ∧ tr.time q ≤ sp.ts m + sp.Δ)
    (hf : AC.FaultBoundK K m tr.projAC (H (tr.time i)) (tr.time i))
    (hf1 : 2 * (K.committee (m + 1) ∩ (H (tr.time i))ᶜ).ncard < sp.committeeSize)
    (hFP : Anc (tr.HonestBlocksAt H) ell.frame.F P) (hV : AC.ViableAtVote ell e (m + 1) P)
    (ih : AC.EarlierVotesExtendAt tr.projAC H (tr.HonestBlocksAt H) i (m + 1) P) :
    AC.VoteExtends (tr.HonestBlocksAt H) e.msg P := by
  have hΔ := sp.toParams.hΔ
  have hti := (Compose.Growing.SleepyKernel.honest_vote_restarts_at hac hy hc hs).2
  -- an honest slot-`m` vote is cast in `[t_m, t_m + Δ]`, on a block its voter has accepted
  have hcast : ∀ x j ell' e', x ∈ H (tr.time j) → AC.CastAt tr.projAC x j ell' e' →
      e'.msg.slot = m → sp.ts m ≤ tr.time j ∧ tr.time j ≤ sp.ts m + sp.Δ ∧
        ∃ D ∈ tr.HonestBlocksAt H, D.root = e'.msg.head ∧ (D.root = sp.genesisRoot ∨
          ∃ w k, w ∈ H (tr.time k) ∧ tr.projAC.AcceptAt w k D ∧ tr.time k ≤ tr.time j) := by
    intro x j ell' e' hx hv hj
    have hr := hac.upTo (hac.localRun.time_nonneg j)
    have hv' := AC.upTo_castAt.mpr ⟨le_rfl, hv⟩
    obtain ⟨⟨D, hD, hDr, -⟩, hhi⟩ := Compose.cast_head_fcRoot hr.localRun hr.vstart hx hv'
    have hslot : sp.slot (tr.time j) = m := (AC.castAt_spec hr.localRun hx hv').2.1.symm.trans hj
    refine ⟨(AC.ts_le_iff_le_slot sp (hac.localRun.time_nonneg j) _).2 (by exact_mod_cast hslot.ge),
      hj ▸ hhi, D, (AC.frameIn_of_callAt hr.localRun hx hv'.1).2 hD, hDr, ?_⟩
    exact (Compose.frame_anc_accepted hr.localRun hx j ell' hv'.1 D hD D .refl).imp_right
      fun ⟨k, hkj, ha⟩ => ⟨x, k, hac.localRun.antitone (hac.localRun.time_mono hkj) hx,
        (ACTrace.upTo_acceptAt.mp ha).2, hac.localRun.time_mono hkj⟩
  -- every historically honest slot-`m` vote is carried to the cast
  have hcarry : AC.CarryAt tr.projAC (tr.HonestBlocksAt H) y i e m
      (Compose.Growing.honestVotes tr H m) := by
    apply KernelProof.carry_of_service_senders_atWith hac hsync hcatch hg hy hc hs
    rintro v ⟨x, j, e', hx, ⟨ell', hv⟩, rfl, hj⟩
    obtain ⟨hlo, hhi, D, hD, hDr, hacc⟩ := hcast x j ell' e' hx hv hj
    obtain ⟨D', hD', hD'r, hPD⟩ := hext x j e' hx ⟨ell', hv⟩ (by linarith) hj
    obtain rfl : D = D' := hac.localRun.coherent.1 hD hD' (hDr.trans hD'r.symm)
    exact ⟨hj, ⟨x, j, hx, ⟨ell', hv.1, Or.inl ⟨e', hv.2, rfl⟩⟩, hlo, by linarith⟩, D, hDr,
      hFP.trans hPD, hacc.imp_right fun ⟨w, k, hw, ha, hk⟩ => ⟨w, k, hw, ha, by linarith⟩⟩
  have hhalf : sp.committeeSize ≤ 2 * {x | x ∈ H (tr.time i) ∧ ∃ q e', x ∈ H (tr.time q) ∧
      AC.VoteAt tr.projAC x q e' ∧ e'.msg.slot = m}.ncard := by
    have hle := Set.ncard_le_ncard (s := K.committee m ∩ H (tr.time i))
      (t := {x | x ∈ H (tr.time i) ∧ ∃ q e', x ∈ H (tr.time q) ∧ AC.VoteAt tr.projAC x q e' ∧
        e'.msg.slot = m}) fun x hx => by
      obtain ⟨q, e', hv, hvs, hq⟩ := hvotes x hx
      exact ⟨hx.2, q, e', hac.localRun.antitone (by linarith) hx.2, hv, hvs⟩
    have hfaults := AC.cs2_of_cs _ (fun _ hx => hx.1) hf
    have hsplit : (K.committee m ∩ H (tr.time i)).ncard +
        (K.committee m ∩ (H (tr.time i))ᶜ).ncard = (K.committee m).ncard :=
      Set.ncard_inter_add_ncard_sdiff_eq_ncard _ _ (Set.toFinite _)
    rw [hsize m] at hfaults hsplit
    omega
  refine AC.Growing.next_transfer_from hac K hPK hTK hsize hy hc hs ?_ hhalf hcarry hf hf1 hV ih
  intro x q e' hx ⟨ell', hv⟩ hvs
  exact hext x q e' hx ⟨ell', hv⟩ (by linarith [(hcast x q ell' e' hx hv hvs).2.1]) hvs

/-- Propagate through the next-slot casts by cut induction. A prefix already below finality
needs no transfer. Otherwise the caller supplies viable read-point geometry and selects the
transfer rule for its source of support. Both may use the earlier next-slot votes. -/
theorem next_votes_extend_of_viable_atWith {acini : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    (hviable : ∀ y i ell e, y ∈ H (tr.time i) → AC.CastAt tr.projAC y i ell e →
      e.msg.slot = m + 1 → tr.time i ≤ b →
      AC.EarlierVotesExtendAt tr.projAC H (tr.HonestBlocksAt H) i (m + 1) P →
      Anc (tr.HonestBlocksAt H) P ell.frame.F ∨
        (Anc (tr.HonestBlocksAt H) ell.frame.F P ∧ AC.ViableAtVote ell e (m + 1) P))
    (htransfer : ∀ y i ell e, y ∈ H (tr.time i) → AC.CastAt tr.projAC y i ell e →
      e.msg.slot = m + 1 → tr.time i ≤ b → Anc (tr.HonestBlocksAt H) ell.frame.F P →
      AC.ViableAtVote ell e (m + 1) P →
      AC.EarlierVotesExtendAt tr.projAC H (tr.HonestBlocksAt H) i (m + 1) P →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg P) :
    ∀ y i e, y ∈ H (tr.time i) → AC.VoteAt tr.projAC y i e → tr.time i ≤ b →
      e.msg.slot = m + 1 → AC.VoteExtends (tr.HonestBlocksAt H) e.msg P := by
  suffices ∀ i, ∀ y e, y ∈ H (tr.time i) → AC.VoteAt tr.projAC y i e → tr.time i ≤ b →
      e.msg.slot = m + 1 → AC.VoteExtends (tr.HonestBlocksAt H) e.msg P from fun y i => this i y
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rintro y e hy ⟨ell, hc⟩ hib hs
    have hearlier : AC.EarlierVotesExtendAt tr.projAC H (tr.HonestBlocksAt H) i (m + 1) P :=
      fun x j hji hx e' hv hj => ih j hji x e' hx hv
        ((hac.localRun.time_mono hji.le).trans hib) hj
    rcases hviable y i ell e hy hc hs hib hearlier with hPF | ⟨hFP, hV⟩
    · have hp := hac.upTo (hac.localRun.time_nonneg i)
      have hc' := AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
      obtain ⟨D, hD, hDr, hroot⟩ := (Compose.cast_head_fcRoot hp.localRun hp.vstart hy hc').1
      obtain ⟨hΦ, hΦU⟩ := AC.frameIn_of_callAt hp.localRun hy hc'.1
      exact ⟨D, hΦU hD, hDr, hPF.trans (Anc.mono hΦU hroot)⟩
    · exact htransfer y i ell e hy hc hs hib hFP hV hearlier

/-- The stock projection instantiates native cast induction. -/
theorem next_votes_extend_of_viable
    (hrun : Growing.GoldilocksRun proposer dg H tr ini) (hnc : Compose.NoCollRun dg tr)
    (hviable : ∀ y i ell e, y ∈ H (tr.time i) → AC.CastAt tr.projAC y i ell e →
      e.msg.slot = m + 1 → tr.time i ≤ b →
      AC.EarlierVotesExtendAt tr.projAC H (tr.HonestBlocksAt H) i (m + 1) P →
      Anc (tr.HonestBlocksAt H) P ell.frame.F ∨
        (Anc (tr.HonestBlocksAt H) ell.frame.F P ∧ AC.ViableAtVote ell e (m + 1) P))
    (htransfer : ∀ y i ell e, y ∈ H (tr.time i) → AC.CastAt tr.projAC y i ell e →
      e.msg.slot = m + 1 → tr.time i ≤ b → Anc (tr.HonestBlocksAt H) ell.frame.F P →
      AC.ViableAtVote ell e (m + 1) P →
      AC.EarlierVotesExtendAt tr.projAC H (tr.HonestBlocksAt H) i (m + 1) P →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg P) :
    ∀ y i e, y ∈ H (tr.time i) → AC.VoteAt tr.projAC y i e → tr.time i ≤ b →
      e.msg.slot = m + 1 → AC.VoteExtends (tr.HonestBlocksAt H) e.msg P :=
  next_votes_extend_of_viable_atWith (Compose.Growing.goldilocks_ac_projection_from hrun hnc)
    hviable htransfer

/-- A base vote batch propagates through later slots; a proposal in the base slot itself is not
needed. The successor callbacks can use the previous slot's votes to establish viability. -/
theorem later_heads_of_step {s N : Nat}
    (hbase : ∀ y i e, y ∈ H (tr.time i) → AC.VoteAt tr.projAC y i e → tr.time i ≤ b →
      e.msg.slot = s → AC.VoteExtends (tr.HonestBlocksAt H) e.msg P)
    (hstep : ∀ m, s ≤ m → m + 1 ≤ N →
      (∀ y i e, y ∈ H (tr.time i) → AC.VoteAt tr.projAC y i e → tr.time i ≤ b →
        e.msg.slot = m → AC.VoteExtends (tr.HonestBlocksAt H) e.msg P) →
      (∀ y i e, y ∈ H (tr.time i) → AC.VoteAt tr.projAC y i e → tr.time i ≤ b →
        e.msg.slot = m + 1 → AC.VoteExtends (tr.HonestBlocksAt H) e.msg P) ∧
      (∀ y i ell, y ∈ H (tr.time i) → tr.projAC.CallAt y i ell → ell.call = .proposal →
        tr.time i = sp.ts (m + 1 : Nat) → tr.time i ≤ b → ∀ d pay,
        (AC.acProposal sp (tr.projAC.state y i) ell.frame (tr.time i)).2 = some (d, pay) →
          Anc (tr.HonestBlocksAt H) P d.head)) :
    ∀ r, s ≤ r → r ≤ N →
      (∀ y i e, y ∈ H (tr.time i) → AC.VoteAt tr.projAC y i e → tr.time i ≤ b →
        e.msg.slot = r → AC.VoteExtends (tr.HonestBlocksAt H) e.msg P) ∧
      (s < r → ∀ y i ell, y ∈ H (tr.time i) → tr.projAC.CallAt y i ell → ell.call = .proposal →
        tr.time i = sp.ts r → tr.time i ≤ b → ∀ d pay,
        (AC.acProposal sp (tr.projAC.state y i) ell.frame (tr.time i)).2 = some (d, pay) →
          Anc (tr.HonestBlocksAt H) P d.head) := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hsr hrN
    by_cases h : r = s
    · subst r
      exact ⟨hbase, fun h => (lt_irrefl _ h).elim⟩
    · cases r with
      | zero => omega
      | succ m =>
        obtain ⟨hv, hp⟩ := hstep m (by omega) hrN (ih m (by omega) (by omega) (by omega)).1
        exact ⟨hv, fun _ => hp⟩

end Consensus.Goldilocks.Healing.Growing.UnanimousStep

end

module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedInvariant
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Transfer
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Population
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Selected-law transport of an outage lock floor

The AC step preserves the lock floor. The selected FG transition changes no AC
state, and bounded held-store geometry transports the carried block's ancestry.
-/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Payload)

variable {sp : ACParams}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {horizon : Time}
  {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  (D : OutageLockPremisesWith law labels horizon tr H proposer dg ini)

include D

/-- Unlocking uses the AC slot committee, independently of the selected FG law.
Only votes of the previous slot require compatibility with the carried block. -/
theorem unlockKeeps_of_voteCompat_with {G : Set (Fin sp.n)} {y : Fin sp.n} {j : Nat}
    (hy : y ∈ H (tr.time j)) (hG : G ⊆ H (tr.time j))
    (hf : 2 * (D.K.committee (sp.slot (tr.time j) - 1) ∩ Gᶜ).ncard < sp.committeeSize)
    {B : AC.Blk sp.n (List (FG.Att sp.n))} (hB : B ∈ (tr.state y j).fg.toFrame.tree)
    (hcompat : ∀ x ∈ G, ∀ k < j, ∀ e, HVoteAt tr H x k e →
      (e.msg.slot : Int) = (sp.slot (tr.time j) : Int) - 1 →
      VoteCompat (tr.HonestBlocksAt H) e.msg B) :
    UnlockKeeps tr y j B := by
  intro ℓ hc
  have hd := D.hrun.time_nonneg j
  have hr := D.acRun.upTo hd
  have hP := AC.CommitteePAt.upTo D.hrun.time_mono D.hrun.antitone D.facts.hP (tr.time j)
  obtain ⟨hfr, hstep, -, -⟩ := D.hrun.cutLaw y j _ hc hy
  obtain ⟨hΦ, hΦU⟩ := SleepyKernel.frameIn_at D.hrun D.acRun hy (projAC_callAt.2 hc)
  rw [hfr] at hstep hΦ hΦU
  -- pool votes across the cut are committee votes, cast by their validators if honest
  have pool : ∀ m ≤ j + 1, ∀ s, ∀ v ∈ (tr.state y m).ac.pool s, v.slot = s ∧
      v.val ∈ D.K.committee s ∧
      (v.val ∈ H (tr.time j) → ∃ k e, HVoteAt tr H v.val k e ∧ e.msg = v) := by
    intro m hm s v hv
    have hp := projAC_stateWith (D.hrun.upTo hd).toLocalRun hy m
    rw [RunTrace.upTo_projAC, Trace.upTo_state tr y fun k hk => D.hrun.time_mono (by omega)] at hp
    rw [← hp] at hv
    refine ⟨AC.state_pool_slot sp hr.localRun hr.vstart hy m s v hv, hP.1 y hy m s v hv,
      fun hvH => ?_⟩
    obtain ⟨k, -, e, he, hev⟩ := hr.honest.pool_vote y hy m s v hv hvH
    obtain ⟨hk, he⟩ := AC.upTo_voteAt.1 he
    exact ⟨k, e, hVoteAt_iff.2 ⟨D.hrun.antitone hk hvH, he⟩, hev⟩
  have held : ∀ v ∈ AC.heldVotes (tr.state y j).ac (tr.state y (j + 1)).ac
      (Node.frame (tr.state y j)), v.val ∈ D.K.committee v.slot ∧
      (v.val ∈ H (tr.time j) → ∃ k e, HVoteAt tr H v.val k e ∧ e.msg = v) := by
    intro v hv
    rcases AC.mem_heldVotes.1 hv with ⟨s, hv⟩ | ⟨s, hv⟩ | ⟨-, w, hw, w', hw', hne, h, h'⟩
    · obtain ⟨rfl, h⟩ := pool j (by omega) s v hv
      exact h
    · obtain ⟨rfl, h⟩ := pool (j + 1) le_rfl s v hv
      exact h
    · obtain ⟨hs, hK, hcast⟩ := pool _ le_rfl _ w hw
      obtain ⟨hs', -, hcast'⟩ := pool _ le_rfl _ w' hw'
      refine ⟨h ▸ hK, fun hvH => ?_⟩
      obtain ⟨k, e, he, rfl⟩ := hcast (h ▸ hvH)
      obtain ⟨k', e', he', rfl⟩ := hcast' (h' ▸ hvH)
      rw [h', ← h] at he'
      exact absurd (congrArg (·.msg) (SleepyKernel.one_vote_per_slot_at D.hrun D.acRun he he'
        (hs.trans hs'.symm)).2) hne
  have good : ∀ v ∈ AC.heldVotes (tr.state y j).ac (tr.state y (j + 1)).ac
      (Node.frame (tr.state y j)), v.val ∈ G ∪ (D.K.committee (sp.slot (tr.time j) - 1))ᶜ →
      (v.slot : Int) = (sp.slot (tr.time j) : Int) - 1 →
      v.val ∈ G ∧ ∃ k e, HVoteAt tr H v.val k e ∧ e.msg = v := by
    intro v hv hg hs
    have hvG := hg.resolve_right fun hn => hn (by
      rw [← show v.slot = sp.slot (tr.time j) - 1 by omega]
      exact (held v hv).1)
    exact ⟨hvG, (held v hv).2 (hG hvG)⟩
  refine AC.unlockTarget_unlockView_held_of_honest_slot
    (Hn := G ∪ (D.K.committee (sp.slot (tr.time j) - 1))ᶜ) y ℓ.call
    (by rw [tr.state_succ_of_call hc, hstep]) hΦ _ hB
    (fun s v hv => (pool j (by omega) s v hv).1) (fun s v hv => (pool _ le_rfl s v hv).1)
    (fun C hC => AC.frame_validPayload sp hr.localRun hy
      ((Trace.upTo_callAt_of_le _ le_rfl).mpr (projAC_callAt.mpr hc)) C (hfr ▸ hC))
    (fun v hv w hw hg hwv hs hslot => ?_) (fun v hv hg hs Hd hHd hHdr => ?_)
    (by rwa [Set.compl_union, compl_compl, Set.inter_comm])
  · obtain ⟨hvG, k, e, he, rfl⟩ := good v hv hg hslot
    obtain ⟨k', e', he', rfl⟩ := (held w hw).2 (hwv ▸ hG hvG)
    rw [hwv] at he'
    exact congrArg (·.msg) (SleepyKernel.one_vote_per_slot_at D.hrun D.acRun he he' hs).2
  · obtain ⟨hvG, k, e, he, rfl⟩ := good v hv hg hs
    have hk := (SleepyKernel.vote_cut_lt D.acRun he rfl
      ((AC.ts_le_iff_le_slot sp hd _).2 (by push_cast; omega))).2
    obtain ⟨Hd', hHd', hHd'r, hcomp⟩ := voteCompat_iff.mp (hcompat _ hvG k hk e he hs)
    obtain rfl : Hd = Hd' := D.coherent.1 (hΦU hHd) hHd' (hHdr.trans hHd'r.symm)
    exact hcomp.imp
      (ProtocolBlocks.Frame.anc_tree_of_anc_U D.coherent hΦ hΦU hHd · hB)
      (ProtocolBlocks.Frame.anc_tree_of_anc_U D.coherent hΦ hΦU hB · hHd)

/-- The retained holders outnumber their opponents in each AC band committee. -/
theorem two_mul_lt_K_with {m : Nat} (h₁ : D.j₀ ≤ m) (h₂ : m ≤ D.j₀ + sp.k)
    (hr : ∃ x i, x ∈ H (tr.time i) ∧ tr.IsCall x i ∧ sp.ts m ≤ tr.time i) :
    2 * (D.K.committee m ∩ ((H D.z)ᶜ ∪ D.W)).ncard < sp.committeeSize :=
  D.facts.hsize m ▸ two_mul_opponents_lt_of_disjoint D.hA₀ D.hW.2 (D.hopponentsK m h₁ h₂ hr)

/-- The vote invariant excludes every retained non-opponent from unlocking
against the protected block, including votes preceding the outage. -/
theorem voteCompat_of_not_opponent_with {i : Nat} (hinv : OutageVoteInvWith D i)
    {x : Fin sp.n} {k : Nat} (hk : k < i) {e : AC.Em sp (List (FG.Att sp.n))}
    (hv : HVoteAt tr H x k e) (hs : D.j₀ ≤ e.msg.slot)
    (hxz : e.msg.slot ≤ D.j₀ + sp.k → x ∈ H D.z ∧ x ∉ D.W) :
    VoteCompat (tr.HonestBlocksAt H) e.msg D.P := by
  by_cases hlate : D.j₀ + sp.k < e.msg.slot
  · exact hinv.late x k hk e hv hlate
  have hσ := D.hσ
  by_cases hpre : tr.time k ≤ D.b₀ ∨ x ∈ D.A₀
  · exact (hinv.votes x k hk e hv (by omega) (by omega) hpre).voteCompat
  exfalso
  push Not at hpre
  have hΔ := sp.toParams.hΔ
  obtain ⟨hx, ℓ, hc, he⟩ := hVoteAt_iff.mp hv
  have hslot := (SleepyKernel.castAt_spec_at D.hrun D.acRun hx ⟨hc, he⟩).2.1
  have hts := (AC.ts_le_iff_le_slot sp (D.hrun.time_nonneg k) e.msg.slot).2 (by rw [hslot])
  have hte := (SleepyKernel.cast_head_fcRoot_at D.hrun D.acRun hx ⟨hc, he⟩).2
  have hcall : tr.IsCall x k := ⟨_, projAC_callAt.mp hc⟩
  obtain ⟨hxz, hxW⟩ := hxz (by omega)
  have hjs := ts_le_ts (sp := sp) hs
  have hsK := ts_le_ts (sp := sp) (not_lt.1 hlate)
  exact (D.hawake x (tr.time k) (by linarith [D.ha])
    (D.hzc _ (by linarith) ⟨x, k, hx, hcall, le_rfl⟩) hxz
    (D.hrun.awake_of_call x k hx hcall)).elim hpre.2 hxW

/-- The outage vote invariant supplies the unlock premise in the whole lock band. -/
theorem unlockKeeps_with {k : Nat} (hvi : OutageVoteInvWith D k) {y : Fin sp.n}
    (hy : y ∈ H (tr.time k)) (hc : tr.IsCall y k)
    (hP : D.P ∈ (tr.state y k).fg.toFrame.tree)
    (hs : (D.j₀ : Int) + 1 ≤ sp.slot (tr.time k))
    (hsK : sp.slot (tr.time k) ≤ D.j₀ + sp.k) : UnlockKeeps tr y k D.P := by
  have hΔ := sp.toParams.hΔ
  have hd := D.hrun.time_nonneg k
  have hlt : tr.time k < sp.ts (D.j₀ + sp.k + 1 : Nat) := lt_of_not_ge fun h => by
    have := (AC.ts_le_iff_le_slot sp hd _).1 h
    omega
  rw [AC.ts_succ] at hlt
  have hkz := D.hzc (tr.time k) (by linarith) ⟨y, k, hy, hc, le_rfl⟩
  have hts : sp.ts (sp.slot (tr.time k) - 1 : Nat) ≤ tr.time k :=
    (AC.ts_le_iff_le_slot sp hd _).mpr (by omega)
  refine unlockKeeps_of_voteCompat_with D hy
    (fun x (hx : x ∈ H D.z ∩ D.Wᶜ) => D.hrun.antitone hkz hx.1) ?_ hP
    fun x hx k' hk' e hv hes =>
      voteCompat_of_not_opponent_with D hvi hk' hv (by omega) fun _ => hx
  rw [Set.compl_inter, compl_compl]
  exact two_mul_lt_K_with D (by omega) (by omega) ⟨y, k, hy, hc, hts⟩

/-- A carried floor block stays above its base in a later bounded honest frame. -/
theorem floor_frame_transport_with {y : Fin sp.n} {i i' : Nat} {t : Time}
    (ht0 : 0 ≤ t) (hth : t ≤ horizon) (ht : ∀ k < i', tr.time k ≤ t) (hy : y ∈ H t)
    (hii' : i ≤ i') {B₀ B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hB0 : B₀ ∈ (tr.state y i').fg.toFrame.tree) (hB : B ∈ (tr.state y i).fg.toFrame.tree)
    (h : (tr.state y i).fg.toFrame.Anc B₀ B) :
    B ∈ (tr.state y i').fg.toFrame.tree ∧ (tr.state y i').fg.toFrame.Anc B₀ B := by
  have hsub := D.geometry.tree_mono y i' t ht0 hth ht hy i hii'
  have h1 : Anc (tr.state y i').fg.tree B₀ B := (h.mono fun X hX => hX.1).mono hsub
  exact ⟨⟨hsub hB.1, hB0.2.trans h1⟩, Anc.restrict hB0.2 h1⟩

/-- At a protected call above the base, the unlock is of an older slot or keeps the base. -/
private theorem unlock_of_votes {k : Nat} (hvi : OutageVoteInvWith D k)
    {x : Fin sp.n} (hx : x ∈ H (tr.time k)) {j m : Nat} (hj : D.j₀ ≤ j + 1)
    (hk : sp.slot (tr.time k) ≤ m) (hmK : m ≤ D.j₀ + sp.k)
    (hP : D.P ∈ (tr.state x k).fg.toFrame.tree) {ℓ} (hc : tr.CallAt x k (.ac ℓ)) :
    (sp.slot (tr.time k) : Int) - 1 ≤ j ∨ AC.unlockTarget sp (Node.frame (tr.state x k))
      (AC.unlockView (tr.state x k).ac (Node.frame (tr.state x k)) (tr.time k) ℓ.call)
        ((sp.slot (tr.time k) : Int) - 1) D.P = D.P := by
  by_cases hs : (sp.slot (tr.time k) : Int) - 1 ≤ j
  · exact Or.inl hs
  · exact Or.inr (unlockKeeps_with D hvi hx ⟨_, hc⟩ hP (by omega) (hk.trans hmK) ℓ hc)

/-- Protection survives a real call: the vote invariant makes its unlock keep the base. The
finalized alternative is transported by geometry, not by stock FG reachability. -/
theorem prot_step_of_votes_with {k : Nat} (hvi : OutageVoteInvWith D k)
    {x : Fin sp.n} (hx : x ∈ H (tr.time k)) (hc : tr.IsCall x k)
    {j m : Nat} (hj : D.j₀ ≤ j + 1) (hk : sp.slot (tr.time k) ≤ m)
    (hmK : m ≤ D.j₀ + sp.k)
    (hva : D.P ∈ (Node.frame (tr.state x k)).tree →
      (Node.frame (tr.state x k)).AncestorCandidate D.P)
    (hF : Compatible (tr.HonestBlocksAt H) (tr.state x (k + 1)).fg.F D.P)
    (hp : FloorAt tr x k D.P j m ∨ Anc (tr.HonestBlocksAt H) D.P (tr.state x k).fg.F) :
    FloorAt tr x (k + 1) D.P j m ∨
      Anc (tr.HonestBlocksAt H) D.P (tr.state x (k + 1)).fg.F := by
  have hd := D.hrun.time_nonneg k
  have hh := D.call_le_horizon x k hc
  have ht : ∀ q < k + 1, tr.time q ≤ tr.time k :=
    fun q hq => D.hrun.time_mono (Nat.lt_succ_iff.mp hq)
  by_cases hroot : Anc (tr.HonestBlocksAt H) D.P (tr.state x (k + 1)).fg.F
  · exact Or.inr hroot
  have hfl := hp.resolve_right fun h => hroot
    (h.trans (D.geometry.F_mono x (k + 1) _ hd hh ht hx k (Nat.le_succ k)))
  obtain ⟨-, -, -, -, B, hB, -, hPB⟩ := id hfl
  have hP : D.P ∈ (tr.state x k).fg.toFrame.tree := AC.mem_of_anc hPB hB
  have hPt := D.geometry.tree_mono x (k + 1) _ hd hh ht hx k (Nat.le_succ k) hP.1
  have hΦ := D.geometry.frameOK x k _ hd hh (fun q hq => ht q (by omega)) hx
  have hold : ∃ l ∈ (tr.state x (k + 1)).ac.locks, l.slot = j ∧ m ≤ l.expiry ∧
      ∃ B ∈ (tr.state x k).fg.toFrame.tree, B.root = l.block ∧
        (tr.state x k).fg.toFrame.Anc D.P B := by
    obtain ⟨c, hc⟩ := hc
    have hlaw := D.hrun.cutLaw x k c hc hx
    rw [tr.state_succ_of_call hc]
    cases c with
    | ac ℓ =>
      obtain ⟨hfr, hstep, _, _⟩ := hlaw
      rw [hfr] at hstep
      have h := AC.exists_step_locks_floor x ℓ.call hΦ hd hP
        (AC.viableAncestor_self hΦ hP (hva hP).symm) hk
        (unlock_of_votes D hvi hx hj hk hmK hP hc) hfl
      rwa [hstep] at h
    | fg ℓ =>
      cases ℓ with
      | block C acc =>
        cases acc with
        | true => rw [hlaw.2.2.1]; exact hfl
        | false => rw [hlaw.2]; exact hfl
      | attestation a => rw [hlaw.2.1]; exact hfl
      | attest C s =>
        cases s with
        | none => rw [hlaw.2]; exact hfl
        | some a => rw [hlaw.2.2]; exact hfl
  obtain ⟨l, hl, hlj, hle, B, hB, hBr, hPB⟩ := hold
  obtain ⟨hB', hPB'⟩ := floor_frame_transport_with D hd hh ht hx (Nat.le_succ k)
    ⟨hPt, D.geometry.lift_anc x (k + 1) _ hd hh ht hx _ _ (hF.resolve_right hroot) hPt⟩ hB hPB
  exact Or.inl ⟨l, hl, hlj, hle, B, hB', hBr, hPB'⟩

/-- A protected cast extends the base: the vote invariant makes its previous-slot unlock keep it,
and the AC run supplies the actual read point and vote head. -/
theorem vote_extends_of_prot_of_votes_with {k : Nat} (hvi : OutageVoteInvWith D k)
    {x : Fin sp.n} {j m : Nat} (hj : D.j₀ ≤ j + 1) (hk : sp.slot (tr.time k) ≤ m)
    (hmK : m ≤ D.j₀ + sp.k)
    (hva : D.P ∈ (Node.frame (tr.state x k)).tree →
      (Node.frame (tr.state x k)).AncestorCandidate D.P)
    (hp : FloorAt tr x k D.P j m ∨ Anc (tr.HonestBlocksAt H) D.P (tr.state x k).fg.F)
    {e : AC.Em sp (List (FG.Att sp.n))} (hv : HVoteAt tr H x k e) :
    AC.VoteExtends (tr.HonestBlocksAt H) e.msg D.P := by
  obtain ⟨hx, ℓ, hc, he⟩ := hVoteAt_iff.mp hv
  obtain ⟨hΦ, hΦU⟩ := SleepyKernel.frameIn_at D.hrun D.acRun hx hc
  have hfr := SleepyKernel.frame_of_projAC_at D.hrun hx hc
  rcases hp with ⟨l, hl, hlj, hle, B, hB, hBr, hPB⟩ | hroot
  swap
  · obtain ⟨⟨Hd, hHd, hHdr, hFHd⟩, -⟩ :=
      SleepyKernel.cast_head_fcRoot_at D.hrun D.acRun hx ⟨hc, he⟩
    have hFHd := hFHd.mono hΦU
    rw [hfr] at hFHd
    exact ⟨Hd, hΦU hHd, hHdr, hroot.trans hFHd⟩
  have hr := D.acRun.upTo (D.hrun.time_nonneg k)
  have hcast := AC.upTo_castAt.mpr ⟨le_refl (tr.time k), hc, he⟩
  have hproj : (tr.projAC.upTo (tr.time k)).state x k = (tr.state x k).ac :=
    (Trace.upTo_state tr.projAC x fun q hq => D.hrun.time_mono hq.le).trans
      (SleepyKernel.projAC_state_at D.hrun hx)
  have hP : D.P ∈ (Node.frame (tr.state x k)).tree := AC.mem_of_anc hPB hB
  have hu := unlock_of_votes D hvi hx hj hk hmK hP (projAC_callAt.mp hc)
  replace hva := hva hP
  rw [← Node.frame] at hB hPB
  rw [← hfr] at hB hPB hP hva hu
  rw [← hproj] at hl hu
  obtain ⟨C, hC, hPC⟩ := AC.exists_readPoint_liveLockBlocks_floor hr.localRun hx hcast hP
    (AC.viableAncestor_self hΦ hP hva.symm) hk hu ⟨l, hl, hlj, hle, B, hB, hBr, hPB⟩
  obtain ⟨Hd, hHd, hHdr, hPHd⟩ := AC.castAt_head_anc hr.localRun hx hcast (Or.inl hC)
    (AC.castAt_compatible_of_live hr.localRun hr.vstart hx hcast (Or.inl hC)) hPC
  exact ⟨Hd, hΦU hHd, hHdr, hPHd.mono hΦU⟩

end Consensus.Goldilocks.Compose.Growing

end

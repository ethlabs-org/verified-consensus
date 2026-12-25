module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Service.Agree
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Service.LockVeto
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Induction
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.TransferLater
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Defs
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.GrowingPremises
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Regimes.Growing
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Agree
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Chain
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transfer
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Defs
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Finalized
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Family

public section

/-! # Goldilocks under `Sleepy` with growing faults: every honest vote from slot `s` on extends `P`

For the proposal `P` of slot `s` by a proposer honest at `t_s + Δ`, up to `b`, for any quorum rule
under `FaultyFail`:

* every honest slot-`s` vote is `P` (`honest_slot_votes_eq_proposal_at`), and every later honest
  vote extends it (`votes_extend_proposal_at`), by induction on the slot;
* `P` is compatible with every origin within `b` (`proposal_compatible_origins_at`), so with `Σ.F`
  and with every stored lock, which are on their chain;
* `Σ.F` compatible with `P` is at or below it, while blocks have a slot at most `s + 1`
  (`frame_F_anc_of_compatible`, `updater_F_anc_of_compatible`). -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Vote Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ΔF : Time} {proposer : Nat → Fin sp.n}

/-- The proposal of a proposer honest at its proposal is a block held while honest. -/
theorem proposal_honest_at {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr)
    {p : Fin sp.n} {k : Nat} {P : AC.Blk sp.n (List (FG.Att sp.n))} (hp : p ∈ H (tr.time k))
    (hP : tr.ProposesAt p k P) : P ∈ tr.HonestBlocksAt H := by
  have hd := hrun.time_nonneg k
  have hr := hrun.upTo hd
  have hP' : (tr.upTo (tr.time k)).ProposesAt p k P :=
    ⟨(RunTrace.upTo_ownBlockAt tr).2 ⟨le_rfl, hP.1⟩, hP.2.1, hP.2.2⟩
  have hacc := Compose.proposal_accepted hr (hnc.upTo _) hp hP'
  refine upTo_subset hrun hd ⟨p, hp, k + 1, ?_⟩
  rw [Trace.state_succ_of_call _ hacc,
    (Store.tree_grows _ _ _ _ (Compose.fg_reachable hr.toLocalRun hp _)).1 P _
      (hr.cutLaw p hp _ _ hacc).2.1]
  exact Set.mem_insert _ _

/-- A block that every honest vote of a slot in `[s, m]` up to `b` extends is compatible with every
origin within `b` of a label at most `m`: an origin of a label below `s` is extended by every
honest slot-`s` vote (S2), and a later one has an honest supporter of its own slot. -/
private theorem compatible_of_votes_extend {ini}
    (hrun : Growing.GoldilocksRun proposer dg H tr ini) (hnc : NoCollRun dg tr) {b : Time}
    (hsync : SleepyServiceBefore tr H ΔF b) (hinv : SleepyInvariantUpTo tr H b)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hBK : CommitteeBoundsFrom tr H K 0 b) {P : AC.Blk sp.n (List (FG.Att sp.n))} {s m : Nat}
    (hsb : sp.ts s + sp.Δ ≤ b) (hsm : s ≤ m)
    (hext : ∀ σ, s ≤ σ → σ ≤ m → ∀ x j e, HVoteAt tr H x j e → e.msg.slot = σ → tr.time j ≤ b →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg P)
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {l : Nat} (hC : OriginWithin tr H C l b) (hl : l ≤ m) :
    Compatible (tr.HonestBlocksAt H) P C := by
  have hU := honestBlocksAt_coherent hrun hnc
  obtain ⟨σ, x, k, e, hσ, hσm, hv, hes, hkb, hCe⟩ : ∃ σ x k e, s ≤ σ ∧ σ ≤ m ∧
      HVoteAt tr H x k e ∧ e.msg.slot = σ ∧ tr.time k ≤ b ∧
        AC.VoteExtends (tr.HonestBlocksAt H) e.msg C := by
    rcases Nat.lt_or_ge l s with hls | hls
    · have hcount := faults_lt_voters hrun hnc hKB hBK (s := s) (Nat.zero_le _) le_rfl hsb
        (by linarith [sp.toParams.hΔ])
      obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (Nat.zero_lt_of_lt hcount).ne'
      obtain ⟨-, k, e, hv, hes⟩ := votersAt_iff.1 hx
      obtain ⟨hx, ℓ, hc⟩ := hVoteAt_iff.1 hv
      have hkt := (cast_head_fcRoot_at hrun hnc hx hc).2
      rw [hes] at hkt
      have hkb := hkt.trans hsb
      exact ⟨s, x, k, e, le_rfl, hsm, hv, hes, hkb,
        hinv.vote_extends C l hC x k e hv hkb (by omega)⟩
    · obtain ⟨x, k, e, hv, hkb, hes, hCe⟩ := honest_supporter_at hrun hnc hKB
        (hsync.toFrom hrun) hBK (Nat.zero_le _) (ts_natCast_nonneg _) hC
      exact ⟨l, x, k, e, hls, hl, hv, hes, hkb, hCe⟩
  obtain ⟨Hd, hHd, hHdr, hPH⟩ := hext σ hσ hσm x k e hv hes hkb
  obtain ⟨Hd', hHd', hHdr', hCH⟩ := hCe
  obtain rfl := hU.1 hHd hHd' (hHdr.trans hHdr'.symm)
  exact Anc.total hU hPH hCH

/-- **Every honest slot-`s` vote is `P`**, for a proposer honest at `t_s + Δ`, through
`b ≥ t_s + Δ` (a slot-`s` vote is cast by `t_s + Δ`). -/
theorem honest_slot_votes_eq_proposal_at {ini}
    (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {b : Time} (hsync : SleepyServiceBefore tr H ΔF b)
    (hF : FaultyFail tr H b) (hinv : SleepyInvariantUpTo tr H b) {p : Fin sp.n} {k : Nat}
    {P : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat} (hp : p ∈ H (sp.ts s + sp.Δ))
    (hP : tr.ProposesAt p k P) (hPs : P.slot = s) (hsb : sp.ts s + sp.Δ ≤ b)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hBK : CommitteeBoundsFrom tr H K 0 b) :
    ∀ x j e, HVoteAt tr H x j e → e.msg.slot = s → e.msg.head = P.root := by
  intro x j e hv hes
  obtain ⟨hx, ℓ, hc⟩ := hVoteAt_iff.1 hv
  have h := (cast_head_fcRoot_at hrun hnc hx hc).2
  rw [hes] at h
  exact honest_votes_eq_proposal_at hrun hnc hsync hF hinv hp hP hPs
    (by linarith [sp.toParams.hΔ]) hKB hBK x j e hv hes (h.trans hsb)

/-- **Every honest vote from slot `s` on extends `P`**, up to `b`, for the proposal `P` of slot `s`
by a proposer honest at `t_s + Δ`: by induction on the slot, each step a later transfer
(`later_transfer_step_at`) from the votes of the slot before. -/
theorem votes_extend_proposal_at {ini}
    (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {b : Time} (hsync : SleepyServiceBefore tr H ΔF b)
    (hF : FaultyFail tr H b) (hinv : SleepyInvariantUpTo tr H b) {p : Fin sp.n} {k : Nat}
    {P : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat} (hp : p ∈ H (sp.ts s + sp.Δ))
    (hP : tr.ProposesAt p k P) (hPs : P.slot = s) (hsb : sp.ts s + sp.Δ ≤ b)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hBK : CommitteeBoundsFrom tr H K 0 b) :
    ∀ σ, s ≤ σ → ∀ x j e, HVoteAt tr H x j e → e.msg.slot = σ → tr.time j ≤ b →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg P := by
  have hΔ := sp.toParams.hΔ
  have hk : tr.time k = sp.ts s := by rw [hP.2.2, sp.slotTime_eq, hPs]; rfl
  have hPU := proposal_honest_at hrun hnc (hrun.antitone (by rw [hk]; linarith) hp) hP
  intro σ
  induction σ using Nat.strong_induction_on with
  | _ σ ihσ =>
    intro hsσ x j
    rcases hsσ.eq_or_lt with rfl | hlt
    · exact fun e hv hes _ => ⟨P, hPU, (honest_slot_votes_eq_proposal_at hrun hnc hsync hF hinv
        hp hP hPs hsb hKB hBK x j e hv hes).symm, .refl⟩
    obtain ⟨m, rfl⟩ : ∃ m, σ = m + 1 := ⟨σ - 1, by omega⟩
    induction j using Nat.strong_induction_on generalizing x with
    | _ j ih =>
      intro e hv hes hjb
      obtain ⟨hx, ℓ, hc⟩ := hVoteAt_iff.1 hv
      have hBc : ∀ C l, OriginWithin tr H C l b → l ≤ m →
          Compatible (tr.HonestBlocksAt H) P C := fun C l hC hl =>
        compatible_of_votes_extend hrun hnc hsync hinv hKB hBK hsb (by omega)
          (fun σ h1 h2 => ihσ σ (by omega) h1) hC hl
      refine later_transfer_step_at hrun hnc hKB (hsync.toFrom hrun) hBK (g := 0) (rL := 0)
        (rO := 0) (Nat.zero_le _) (by rw [add_zero]; exact ts_natCast_nonneg _) hx hc hes hjb
        (fun _ _ _ => Nat.zero_le _) (HealedOrigin.compatible_of_origins hrun hnc hBc)
        (vote_frame_at hrun hnc hKB hsync hF hBK hx hc hes hjb hBc)
        (fun x' k' e' hv' hs' => ihσ m (by omega) (by omega) x' k' e' hv' hs' ?_)
        (fun z j' hj' hz e' hv' hs' => ih j' hj' z e' (hVoteAt_iff.2 ⟨hz, hv'⟩) hs'
          ((hrun.time_mono hj'.le).trans hjb))
      -- a slot-`m` vote is cast before the slot-`(m+1)` vote
      obtain ⟨hx', ℓ', hc'⟩ := hVoteAt_iff.1 hv'
      have h1 := (cast_head_fcRoot_at hrun hnc hx' hc').2
      have h2 := (cast_time_at hrun hnc hx hc).1
      rw [hs'] at h1
      rw [hes] at h2
      simp only [ACParams.ts] at h1 h2
      push_cast at h2
      linarith

/-- **The proposal of an honest proposer is compatible with every origin within `b`**. -/
theorem proposal_compatible_origins_at {ini}
    (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {b : Time} (hsync : SleepyServiceBefore tr H ΔF b)
    (hF : FaultyFail tr H b) (hinv : SleepyInvariantUpTo tr H b) {p : Fin sp.n} {k : Nat}
    {P : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat} (hp : p ∈ H (sp.ts s + sp.Δ))
    (hP : tr.ProposesAt p k P) (hPs : P.slot = s) (hsb : sp.ts s + sp.Δ ≤ b)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hBK : CommitteeBoundsFrom tr H K 0 b) :
    ∀ C l, OriginWithin tr H C l b → Compatible (tr.HonestBlocksAt H) P C := fun _ l hC =>
  compatible_of_votes_extend hrun hnc hsync hinv hKB hBK hsb (Nat.le_max_right l s)
    (fun σ h _ => votes_extend_proposal_at hrun hnc hsync hF hinv hp hP hPs hsb hKB hBK σ h)
    hC (Nat.le_max_left l s)

/-- **`Σ.F` of a call is at or below `P`** when it is compatible with `P`, at a time of a slot at
most `s + 1`: `Σ.F` is genesis, or strictly below a block of the frame, of a slot at most `s + 1`,
so of a slot at most `s`, and a compatible block of a slot at most that of `P` is below it. -/
theorem frame_F_anc_of_compatible {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {P : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat}
    (hPU : P ∈ tr.HonestBlocksAt H) (hPs : P.slot = s) {y : Fin sp.n} {i : Nat}
    (hy : y ∈ H (tr.time i)) {ℓ : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y i ℓ)
    (hsl : sp.slot (tr.time i) ≤ s + 1)
    (hFR : Compatible (tr.HonestBlocksAt H) (tr.state y i).fg.F P) :
    Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F P := by
  have hU := honestBlocksAt_coherent hrun hnc
  have hR := Healing.Growing.fg_reachable_at hrun (hrun.time_nonneg i)
    (fun k hk => hrun.time_mono hk.le) hy
  have hcoh := (Store.accepted_tree _ _ _ _ hR).2.1
  by_cases hg : (tr.state y i).fg.F =
      sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload
  · rw [hg]
    exact (honestAt_genesis_anc hrun hPU).2
  obtain ⟨B, hBt, -, hFB, hne⟩ := ProtocolBlocks.F_lt_finalizer hR hg
  have hBf : B ∈ ℓ.frame.tree := by rw [frame_of_projAC_at hrun hy hc]; exact ⟨hBt, hFB⟩
  have hBs := frame_slot_le_at hrun hnc hy hc B hBf
  have hFs : (tr.state y i).fg.F.slot < B.slot := (Anc.slot_le hcoh hFB).2 hne
  rcases hFR with h | hPF
  · exact h
  by_cases hPFe : P = (tr.state y i).fg.F
  · exact hPFe ▸ .refl
  have := (Anc.slot_le hU hPF).2 hPFe
  omega

/-- **The updater's `Σ.F` is at or below `P`** when it is compatible with `P`: the update of slot
`s` is at a time of slot `s + 1`. -/
theorem updater_F_anc_of_compatible {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {P : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat}
    (hPU : P ∈ tr.HonestBlocksAt H) (hPs : P.slot = s) {y : Fin sp.n} {k₀ : Nat}
    (hy : y ∈ H (tr.time k₀)) {ℓ : ACLabel (goldilocksNode sp)}
    (hu : AC.UpdateAt tr.projAC y k₀ s ℓ)
    (hFR : Compatible (tr.HonestBlocksAt H) (tr.state y k₀).fg.F P) :
    Anc (tr.HonestBlocksAt H) (tr.state y k₀).fg.F P := by
  refine frame_F_anc_of_compatible hrun hnc hPU hPs hy hu.1 (le_of_eq ?_) hFR
  have ht : tr.time k₀ = sp.ts s + 6 * sp.Δ := hu.2.2.1
  rw [ht, (AC.slot_arithmetic sp s).2.2]
  simpa using (AC.slot_arithmetic sp (s + 1)).1 2 (by omega)

end Consensus.Goldilocks.Compose.Growing

end

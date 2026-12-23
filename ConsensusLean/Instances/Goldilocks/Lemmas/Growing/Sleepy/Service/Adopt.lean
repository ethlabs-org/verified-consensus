module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Service.Held
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Service.Batch
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Adopt
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Timing
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Relay
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Local
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.LocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.LockVeto
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.StockGeometry
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Goldilocks under `Sleepy` with growing faults: the proposal is adopted by its slot's update

For the proposal `P` of slot `s` by a proposer honest at `t_s + Δ` and the update of slot `s` (at
`d = t_s + 6Δ`) of a node honest then, under the service from `a ≤ t_s`:

* `proposal_held_at_update_from`: `P` is in the update's frame, above its `Σ.F` (the proposer's
  acceptance is relayed to the updater, honest at its call, by `t_s + Δ`);
* `proposal_majority_at_update_from`, **the double-count channel** (TL §1.5), charged at `d`: the
  slot-`s` voters still honest at `d` (`VotersAt s d`) support `P`, and
  `|K s ∩ (H d)ᶜ| < |VotersAt s d|` (`faults_lt_voters`);
* `adopt_result_of`, `update_adopts_of`: the update returns `P`, and, when it is not vetoed, the
  record moves to `P` or keeps a deeper block;
* `result_not_vetoed_at`: no result of an update of a node honest then is vetoed. -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Vote Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ΔF : Time} {proposer : Nat → Fin sp.n}

/-- **`P` is in the updater's frame, above its `Σ.F`**, under the service from `a ≤ t_s`, when the
updater's `Σ.F` is below `P`: the acceptance relay brings `P`, accepted at `t_s` by its proposer
honest then, to the updater (restarts at or before `t_s`) before `t_s + Δ`. -/
theorem proposal_held_at_update_from {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {a κ b : Time} (hsync : SleepyServiceFrom tr H ΔF a κ b)
    {p : Fin sp.n} {k : Nat}
    {P : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat} (hp : p ∈ H (sp.ts s + sp.Δ))
    (hP : tr.ProposesAt p k P) (hPs : P.slot = s) (ha : a ≤ sp.ts s) {y : Fin sp.n} {k₀ : Nat}
    (hy : y ∈ H (tr.time k₀)) {ℓ : ACLabel (goldilocksNode sp)}
    (hu : AC.UpdateAt tr.projAC y k₀ s ℓ) (hb : tr.time k₀ ≤ b)
    (hFP : Anc (tr.HonestBlocksAt H) (tr.state y k₀).fg.F P) :
    P ∈ ℓ.frame.tree ∧ ℓ.frame.Anc ℓ.frame.F P := by
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  obtain ⟨hΦ, hΦU⟩ := frameIn_at hrun hnc hy hu.1
  replace hFP : Anc (tr.HonestBlocksAt H) ℓ.frame.F P := by
    rw [frame_of_projAC_at hrun hy hu.1]
    exact hFP
  -- `P` is accepted by its proposer at `t_s`, and the AC cut of that block follows
  have htk : tr.time k = sp.ts s := by rw [hP.2.2, sp.slotTime_eq, hPs]; rfl
  have hpk : p ∈ H (tr.time k) := hrun.antitone (by rw [htk]; linarith) hp
  obtain ⟨ℓ', hc', hcall', ht'⟩ := Growing.LocalRun.accept_next hrun.toLocalRun hpk
    (Growing.LocalRun.accept_of_proposesAt hrun.toLocalRun hnc hrun.genesis_root_ok
      (fun y => requirements_from sp (hrun.vstart y)) hpk hP).1
  have hk1 : tr.time (k + 1) = sp.ts s := ht'.trans htk
  -- the updater's restarts are at or before `t_s`, so its deadline for `t_s` is `t_s + Δ`
  have hdl : tr.projAC.deadline y k₀ (tr.time (k + 1)) ≤ tr.time k₀ := by
    refine (ac_deadline_le_of_restarts (update_restarts_at hrun hnc hy hu) _).trans ?_
    rw [hk1, max_self]
    linarith [show tr.time k₀ = sp.ts s + 6 * sp.Δ from hu.2.2.1]
  obtain ⟨k', hk', hAz, -⟩ := hsync.acRelay p (k + 1) P (ht'.symm ▸ hpk)
    ⟨ℓ', projAC_callAt.2 hc', hcall'⟩ (hk1 ▸ ha) y k₀ ℓ hy hu.1 (hdl.trans hb) hdl hFP
  have hPt := mem_tree_of_acceptAt_at hrun hnc hy hAz hk' hu.1 hFP
  exact ⟨hPt, hΦ.rooted.2 P hPt⟩

/-- **`P` has a strict majority at the update's test**, under the service from `a ≤ t_s` with its
catch-up before `a + κ ≤ t_s + 2Δ` and the counts from `σ₀ ≤ s`, for `P` held at the update and
every honest slot-`s` vote `P`: the double-count channel charged at the update's cut
`d = t_s + 6Δ`. The slot-`s` voters still honest at `d` have one slot-`s` vote each, which is `P`,
in the pool and resolved before `t_s + 2Δ`; every other voter of the pool is a member of `K s`
compromised by `d`; and `|K s ∩ (H d)ᶜ| < |VotersAt s d|`. -/
theorem proposal_majority_at_update_from {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {a κ b : Time} (hsync : SleepyServiceFrom tr H ΔF a κ b) {σ₀ : Nat}
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hBK : CommitteeBoundsFrom tr H K σ₀ b) {P : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat}
    (hσ₀ : σ₀ ≤ s) (ha : a ≤ sp.ts s) (hκ : a + κ ≤ sp.ts s + 2 * sp.Δ) {y : Fin sp.n}
    {k₀ : Nat} (hy : y ∈ H (tr.time k₀)) {ℓ : ACLabel (goldilocksNode sp)}
    (hu : AC.UpdateAt tr.projAC y k₀ s ℓ) (hb : tr.time k₀ ≤ b) (hPt : P ∈ ℓ.frame.tree)
    (hall : ∀ x j e, HVoteAt tr H x j e → e.msg.slot = s → e.msg.head = P.root) :
    (AC.voters {v | v ∈ (tr.state y k₀).ac.pool s}).ncard <
      2 * AC.confirmationScore sp (tr.state y k₀).ac ℓ.frame s P := by
  have ht : tr.time k₀ = sp.ts s + 6 * sp.Δ := hu.2.2.1
  have hle : ∀ k < k₀, tr.time k ≤ tr.time k₀ := fun k hk => hrun.time_mono hk.le
  have hbatch := honest_batch_at_update_from hrun hnc hsync hy hu hb ha hκ hPt hall
  rw [← projAC_state_at hrun hy]
  set d := tr.time k₀
  set A := tr.projAC.state y k₀
  refine majority_of_voter_cover (X := VotersAt tr H s d) (O := K.committee s ∩ (H d)ᶜ) ?_
    (S := AC.supporters ℓ.frame ⟨{v | v ∈ A.pool s}, {v | v ∈ A.pool s ∧
      AC.resolutionTime A ℓ.frame v < AC.ETime.of (sp.ts s + 2 * sp.Δ)}⟩ s P) (fun x hxv => ?_)
    (faults_lt_voters hrun hnc hKB hBK hσ₀ (by rw [ht]; linarith [sp.toParams.hΔ]) hb ht.le)
  · rintro w ⟨v, hv, rfl⟩
    by_cases hw : v.val ∈ H d
    · obtain ⟨j, -, e, he, rfl⟩ := pool_vote_at hrun hnc hy hv hw
      exact Or.inl (votersAt_iff.2 ⟨hw, j, e, he, state_pool_slot_at hrun hnc hy s _ hv⟩)
    · exact Or.inr ⟨hKB.hP.1 d y hy k₀ hle s v hv, hw⟩
  · obtain ⟨hxd, j, e, hv, hs⟩ := votersAt_iff.1 hxv
    obtain ⟨hx, ℓx, hcx⟩ := hVoteAt_iff.1 hv
    exact ⟨honest_pool_not_equivocator_at hrun hnc (hrun.time_nonneg k₀) hy hle s hxd, e.msg,
      hbatch x j e hv hxd hs, (castAt_spec_at hrun hnc hx hcx).1, by exact_mod_cast hs, P, hPt,
      (hall x j e hv hs).symm, .refl⟩

set_option linter.unusedVariables false in
/-- **No result of an update of a node honest then is vetoed**: a live lock block is an ancestor
of a stored lock block, on the origin chain (S1); the result is an origin; blocks on the origin
chain are compatible. -/
theorem result_not_vetoed_at {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {b : Time} (hb0 : 0 ≤ b) (hinv : SleepyInvariantUpTo tr H b)
    {y : Fin sp.n} {k₀ s : Nat} (hy : y ∈ H (tr.time k₀)) {ℓ : ACLabel (goldilocksNode sp)}
    (hu : AC.UpdateAt tr.projAC y k₀ s ℓ) (hb : tr.time k₀ ≤ b)
    {C : AC.Blk sp.n (List (FG.Att sp.n))}
    (hC : AC.getConfirmation sp (tr.state y k₀).ac ℓ.frame s = some C) :
    ¬ AC.conflictsWithLock sp (tr.state y k₀).ac.locks ℓ.frame (tr.time k₀) C :=
  SleepyKernel.result_not_vetoed_at hrun (honestBlocksAt_coherent hrun hnc)
    (SleepyKernel.stock_geometry hrun hnc b) hinv hy hu hb hC

/-- **The update of slot `s` returns exactly `P`** when `P` is held above `Σ.F` with a strict
majority at the update's test: every block with a strict majority is on one chain with it, and no
block above it has a resolved slot-`s` supporter. -/
theorem adopt_result_of {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr)
    {P : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat} (hPs : P.slot = s) {y : Fin sp.n} {k₀ : Nat}
    (hy : y ∈ H (tr.time k₀)) {ℓ : ACLabel (goldilocksNode sp)}
    (hu : AC.UpdateAt tr.projAC y k₀ s ℓ) (hPt : P ∈ ℓ.frame.tree)
    (hFP : ℓ.frame.Anc ℓ.frame.F P)
    (hmaj : (AC.voters {v | v ∈ (tr.state y k₀).ac.pool s}).ncard <
      2 * AC.confirmationScore sp (tr.state y k₀).ac ℓ.frame s P) :
    AC.getConfirmation sp (tr.state y k₀).ac ℓ.frame s = some P := by
  exact getConfirmation_eq_of_majority (frameIn_at hrun hnc hy hu.1).1 hPs hPt hFP hmaj

/-- **An update whose result is `P`, not vetoed, adopts `P`**: after it, the record of the
updater names a block of the update's frame that extends `P` (the record moves to `P` or keeps a
deeper block). -/
theorem update_adopts_of {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr)
    {P : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat} {y : Fin sp.n} {k₀ : Nat}
    (hy : y ∈ H (tr.time k₀)) {ℓ : ACLabel (goldilocksNode sp)}
    (hu : AC.UpdateAt tr.projAC y k₀ s ℓ)
    (hC : AC.getConfirmation sp (tr.state y k₀).ac ℓ.frame s = some P)
    (hv : ¬ AC.conflictsWithLock sp (tr.state y k₀).ac.locks ℓ.frame (tr.time k₀) P) :
    ∃ E ∈ ℓ.frame.tree, E.root = (tr.state y (k₀ + 1)).ac.latestConfirmed ∧
      Anc (tr.HonestBlocksAt H) P E := by
  have hHB := (frameIn_at hrun hnc hy hu.1).2
  obtain ⟨hc, hcall, ht, hj⟩ := hu
  rw [projAC_state_at hrun hy] at hj
  have hc := projAC_callAt.1 hc
  obtain ⟨-, hstep, -, -⟩ := hrun.cutLaw y k₀ (.ac ℓ) hc hy
  classical
  have hrec : (tr.state y (k₀ + 1)).ac.latestConfirmed =
      if AC.AncR ℓ.frame P (tr.state y k₀).ac.latestConfirmed then
        (tr.state y k₀).ac.latestConfirmed else P.root := by
    rw [Trace.state_succ_of_call _ hc,
      show (tr.post k₀).ac = _ from (congrArg Prod.fst hstep).symm, hcall]
    exact Compose.acOnTick_update_record y ht hj hC hv
  have hPt : P ∈ ℓ.frame.tree := (AC.deepest_mem hC).1.1
  split_ifs at hrec with hA
  · obtain ⟨R, hR, hRr, hPR⟩ := hA
    exact ⟨R, hR, hRr.trans hrec.symm, hPR.mono hHB⟩
  · exact ⟨P, hPt, hrec.symm, Relation.ReflTransGen.refl⟩

end Consensus.Goldilocks.Compose.Growing

end

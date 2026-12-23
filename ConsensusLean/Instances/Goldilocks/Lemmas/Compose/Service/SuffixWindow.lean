module
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Kernel.SuffixViability
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Kernel.SuffixHold
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Agree
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.SuffixBase
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Chain
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Provenance
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Compare
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transfer
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.PivotBase
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewAgree
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.WalkEnd
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.BestChild
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.GoldilocksAC
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Ready
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.FrameFrozen
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Goldilocks under `Sleepy`: the suffix of the proposal walk under windowed service

The suffix steps, generic in the service start. The leaves read the service as
`SuffixService` (the AC service window from a start `a₀` with the catch-up of older acceptances
before `a₀ + κ ≤ t_{s−1}`), and the voter's facts at `Q` (its `fc_root` below `Q`, and every
held descendant of `Q` viable) as premises:

* `suffix_agree_of`: on the suffix from the pivot, the proposer's best child is the voter's;
* `old_child_ineligible_of`: no old child of `Q` is eligible at the voter;
* `proposal_at_voter_of`: `P` is in the voter's viable voter block tree.

The first two apply the facts of `Kernel/SuffixRelay` and `Kernel/SuffixHold` to the AC projection,
where their premises are a `ServiceKernel.ProposalVote` (`proposalVote`). The growing-fault forms
apply them on a prefix. -/

namespace Consensus.Goldilocks.Compose

open AC (ACParams Vote Payload)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n}

section Run

variable {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ΔF : Time}

/-- An accepted block is an honest block. -/
private theorem accepted_honest {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    {y : Fin sp.n} (hy : y ∈ H)
    {k : Nat} {B : AC.Blk sp.n (List (FG.Att sp.n))} (hk : tr.AcceptAt y k B) :
    B ∈ tr.HonestBlocks H := by
  have h := hrun.toLocalRun
  refine ⟨y, hy, k + 1, ?_⟩
  rw [tr.state_succ_of_call hk,
    (Store.tree_grows _ _ _ _ (fg_reachable h hy _)).1 B _ (h.cutLaw y hy _ _ hk).2.1]
  exact Set.mem_insert _ _

/-- **The service of the suffix lemmas** for slot `s`: the AC service window from `a` through `b`,
with the catch-up of older acceptances before `a + κ ≤ t_{s−1}` at calls through `b`. -/
structure SuffixService (H : Set (Fin sp.n)) (tr : GoldilocksTrace sp)
    (a κ b : Time) (s : Nat) : Prop where
  window : AC.ServiceWindowBefore H (tr.HonestBlocks H) a b tr.projAC
  caught : CatchACWindowBefore tr.projAC H (tr.HonestBlocks H) a κ b
  kappa : 0 ≤ κ
  start : a + κ ≤ sp.ts ((s : Int) - 1)

end Run

section Proposal

variable {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ΔF : Time}

/-- The payload of the honest proposal `P` is the payload of any `ac_proposal` call of its
proposer at `t_s`: the node has one tick at `t_s`, whose second cut is that call. -/
private theorem proposal_payload_eq {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    {p : Fin sp.n} (hp : p ∈ H)
    {k : Nat} {P : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat} (hP : tr.ProposesAt p k P)
    (hPs : P.slot = s) {i : Nat} {ℓp : ACLabel (goldilocksNode sp)}
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hc : tr.projAC.CallAt p i ℓp) (hcall : ℓp.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts s) : P.acPayload = pay := by
  obtain ⟨i', ℓ', d', pay', hc', hcall', hd', hti', -, hpay'⟩ := proposal_data hrun hp hP hPs
  obtain ⟨g, x, fgDue, hg, -, rfl, -⟩ := proposal_call_in_tick hrun hp hc hcall
  obtain ⟨g', x', fgDue', hg', -, rfl, -⟩ := proposal_call_in_tick hrun hp hc' hcall'
  rw [hti] at hg
  rw [hti'] at hg'
  obtain rfl := hrun.tick_unique p hp g g' _ ⟨x, fgDue, hg⟩ ⟨x', fgDue', hg'⟩
  cases (projAC_callAt.1 hc).2.symm.trans (projAC_callAt.1 hc').2
  cases hd.symm.trans hd'
  exact hpay'

end Proposal

section Leaves

variable {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ΔF : Time} {ini} (hrun : GoldilocksRun proposer dg H tr ini)
  (hnc : NoCollRun dg tr) (hsl : tr.SleepyRun H ΔF) {p : Fin sp.n} (hp : p ∈ H) {k : Nat}
  {P : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat} (hP : tr.ProposesAt p k P)
  (hPs : P.slot = s) (hpj : AC.joined sp (tr.state p k).ac (tr.time k)) {i : Nat}
  {ℓp : ACLabel (goldilocksNode sp)} {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
  {pay : Payload sp.n} (hc : tr.projAC.CallAt p i ℓp) (hcall : ℓp.call = .proposal)
  (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
  (hti : tr.time i = sp.ts s) (hPQ : P.parent = some d.head.root)
  {D : AC.Blk sp.n (List (FG.Att sp.n))} (hsD : ℓp.frame.Anc d.start D)
  (hDQ : ℓp.frame.Anc D d.head)
  (hviab : ∀ X, ℓp.frame.Anc D X → ℓp.frame.Anc X d.head → X ∈ ℓp.frame.viableHeads)
  {y : Fin sp.n} (hy : y ∈ H) {j : Nat}
  {ℓy : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
  (hcy : AC.CastAt tr.projAC y j ℓy e) (hes : e.msg.slot = s)

include hrun hnc hsl hp hP hPs hpj hc hcall hd hti hPQ hsD hDQ hviab hy hcy hes

omit hsl hpj hcall hti hsD hDQ hviab hy hcy hes in
/-- `P` is a child of the duty head in the honest blocks, so the duty head is below slot `s`. -/
private theorem head_anc_proposal :
    Anc (tr.HonestBlocks H) d.head P ∧ d.head.slot < s := by
  have hr := (goldilocks_ac_projection_from hrun hnc).localRun
  obtain ⟨hΦp, hΦpU⟩ := AC.frameIn_of_callAt hr hp hc
  have hQ := hΦpU (AC.acProposal_head_mem hΦp hd)
  have hPU := accepted_honest hrun hp (proposal_accepted hrun hnc hp hP)
  exact ⟨.single ⟨hQ, hPU, hPQ⟩, hPs ▸ hr.coherent.2 _ hQ P hPU hPQ⟩

omit hsl hpj hcall hti hsD hDQ hviab in
/-- **The voter holds the proposal** when its `Σ.F` is below `Q`: an early vote names a slot-`s`
block of its frame (`AC.cast_proposal`), which is `P` (`eq_of_slot`); a vote at `t_s + Δ` follows
the relay of `P`, accepted by its proposer at `t_s`, to the voter (restarted at or before
`t_{s−1}`). -/
private theorem voter_holds_proposal {a₀ κ b : Time} (hsync : SuffixService H tr a₀ κ b s)
    (hjb : tr.time j ≤ b) (hFQ : Anc (tr.HonestBlocks H) ℓy.frame.F d.head) :
    P ∈ ℓy.frame.tree := by
  have hr := (goldilocks_ac_projection_from hrun hnc).localRun
  obtain ⟨hQP, hs0⟩ := head_anc_proposal hrun hnc hp hP hPs hc hd hPQ
  by_cases ht : tr.projAC.time j < sp.ts e.msg.slot + sp.Δ
  · obtain ⟨P', hP't, hP's, -⟩ := AC.cast_proposal hr hy hcy ht
    rwa [eq_of_slot hrun hp hP ((AC.frameIn_of_callAt hr hy hcy.1).2 hP't)
      (hP's.trans (hes.trans hPs.symm))] at hP't
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have hacc := proposal_accepted hrun hnc hp hP
  obtain ⟨ℓ, hcl, hbl, htl⟩ := accept_next hrun.toLocalRun hp hacc
  have htk : tr.time k = sp.ts ((s' + 1 : Nat) : Int) := by
    rw [hP.2.2, sp.slotTime_eq, hPs]; rfl
  have hts : sp.ts ((s' + 1 : Nat) : Int) = sp.ts (s' : Int) + 4 * sp.Δ := by
    simp only [ACParams.ts]; push_cast; ring
  have hΔ := sp.toParams.hΔ
  have hst := hsync.start
  rw [show ((s' + 1 : Nat) : Int) - 1 = s' by omega] at hst
  rw [hes] at ht
  have ht' : sp.ts ((s' + 1 : Nat) : Int) + sp.Δ ≤ tr.time j := not_lt.1 ht
  refine ServiceKernel.relay_mem_window_before hr hsync.window hsync.caught hp hy
    (accepted_honest hrun hp hacc) hcy.1 hjb
    (show _ ≤ tr.time j by linarith only [hst, hts, ht', hΔ])
    (honest_vote_restarts hrun hnc hy hcy hes).1
    (Or.inr ⟨k + 1, ⟨ℓ, projAC_callAt.2 hcl, hbl⟩, ?_⟩) (hFQ.trans hQP)
  change max (tr.time (k + 1)) (sp.ts (s' : Int)) + sp.Δ ≤ tr.time j
  rwa [htl, htk, max_eq_left (by rw [hts]; linarith only [hΔ])]

omit hsl hpj hsD hDQ hviab in
/-- The premises of the suffix facts over the AC projection (`ServiceKernel.ProposalVote`). -/
private theorem proposalVote {a₀ κ b : Time} (hsync : SuffixService H tr a₀ κ b s)
    (hdeadline : tr.time j = sp.ts s + sp.Δ) (hib : tr.time i ≤ b) (hjb : tr.time j ≤ b)
    (hFQ : Anc (tr.HonestBlocks H) ℓy.frame.F d.head) :
    ServiceKernel.ProposalVote proposer tr.projAC H (tr.HonestBlocks H) a₀ κ b s p y i j ℓp ℓy d
      pay e P where
  window := hsync.window
  caught := hsync.caught
  kappa := hsync.kappa
  start := hsync.start
  proposer_mem := hp
  voter_mem := hy
  proposer_eq := by
    rw [← hPs, ← (accept_facts hrun.toLocalRun hp (proposal_accepted hrun hnc hp hP)).2.1, hP.2.1]
  call := hc
  call_eq := hcall
  result := hd
  call_time := hti
  cast := hcy
  cast_slot := hes
  cast_time := hdeadline
  call_le := hib
  cast_le := hjb
  held := voter_holds_proposal hrun hnc hp hP hPs hc hd hPQ hy hcy hes hsync hjb hFQ
  slot := hPs
  payload := proposal_payload_eq hrun hp hP hPs hc hcall hd hti
  parent := hPQ
  unique := fun _ hP't hP's => eq_of_slot hrun hp hP
    ((AC.frameIn_of_callAt (goldilocks_ac_projection_from hrun hnc).localRun hy hcy.1).2 hP't)
    (hP's.trans hPs.symm)

omit hsl hP hPs hpj hcall hd hti hPQ hsD hDQ hviab hy hcy hes in
/-- Above a viable head of the proposer's frame, every block of the frame is a viable head. -/
private theorem viableHeads_of_anc (X B : AC.Blk sp.n (List (FG.Att sp.n)))
    (hX : X ∈ ℓp.frame.viableHeads) (hB : B ∈ ℓp.frame.tree)
    (hXB : Anc (tr.HonestBlocks H) X B) : B ∈ ℓp.frame.viableHeads := by
  rw [frame_of_projAC hrun hp hc] at hX hB ⊢
  have hanc := honest_held_anc hrun hnc hp hXB hB.1
  exact ⟨hB.1, hB.2,
    ServiceKernel.viable_descendant hanc (honest_held_height hrun hnc hp hanc).1 hX.2.2⟩

omit hsl hp hP hPs hpj hc hcall hd hti hPQ hsD hDQ hviab hes hnc in
/-- A block of the voter's frame above `Q` is a viable head there. -/
private theorem voter_viableHeads {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hflQ : ∀ B ∈ (tr.state y j).fg.tree, Anc (tr.HonestBlocks H) d.head B →
      (tr.state y j).fg.IsViable B)
    (hB : B ∈ ℓy.frame.tree) (hQB : Anc (tr.HonestBlocks H) d.head B) :
    B ∈ ℓy.frame.viableHeads := by
  rw [frame_of_projAC hrun hy hcy.1] at hB ⊢
  exact ⟨hB.1, hB.2, hflQ B hB.1 hQB⟩

omit hsl hpj hsD in
/-- **No old child of `Q` is eligible at the voter** (the `X = Q` case of the
leaves): a child `B ≠ P` of `Q` (of a slot below `s`) in the voter's viable voter block tree is
stamped before the vote freeze (it is not an ancestor of the slot-`s` block `P`), so it is in the
proposer's tree, and a viable head there (its height is at least `Q`'s, a proposer viable head);
the proposal walk stopped at `Q`, so `B` has no strict majority in the proposal's view; the views
agree on `B` (`ServiceKernel.ProposalVote.views_agree`), and `Q` is a viable head of the voter,
so `B` is ineligible at the voter too. Under the suffix service from `a₀` with its catch-up
(`SuffixService`), given the voter's `fc_root` below `Q` and viability of every held descendant
of `Q`. -/
theorem old_child_ineligible_of {a₀ κ b : Time}
    (hsync : SuffixService H tr a₀ κ b s)
    (hdeadline : tr.time j = sp.ts s + sp.Δ)
    (hib : tr.time i ≤ b) (hjb : tr.time j ≤ b)
    (hfcQ : Anc (tr.HonestBlocks H) ℓy.frame.F d.head)
    (hflQ : ∀ B ∈ (tr.state y j).fg.tree, Anc (tr.HonestBlocks H) d.head B →
      (tr.state y j).fg.IsViable B)
    {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hB : B ∈ ℓy.frame.viableTree (AC.voterBlockTree sp e.readPoint ℓy.frame s))
    (hBQ : B.parent = some d.head.root) (hBs : B.slot < s) :
    ¬ AC.headEligible sp ℓy.frame (tr.time j)
      (AC.mergedVoteView sp e.readPoint ℓy.frame s) ((s : Int) - 1) B := by
  have run := goldilocks_ac_projection_from hrun hnc
  have h := proposalVote hrun hnc hp hP hPs hc hcall hd hti hPQ hy hcy hes hsync hdeadline hib hjb
    hfcQ
  obtain ⟨hΦy, hΦyU⟩ := AC.frameIn_of_callAt run.localRun hy hcy.1
  exact h.old_child_ineligible run (hviab d.head hDQ .refl)
    (voter_viableHeads hrun hy hcy hflQ (AC.frame_mem_of_between sp run.localRun.coherent hΦy hΦyU
      h.held (h.head_anc run).1 hfcQ) .refl)
    (viableHeads_of_anc hrun hnc hp hc) B hB hBQ hBs

end Leaves

/-- **The suffix** under the suffix service from `a₀` with its catch-up (`SuffixService`), given
viability of every held descendant of `Q` at the voter. -/
theorem suffix_agree_of {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
    {H : Set (Fin sp.n)} {tr : GoldilocksTrace sp} {ini}
    (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {a₀ κ b : Time} {s : Nat} (hs : SuffixService H tr a₀ κ b s)
    {p : Fin sp.n} (hp : p ∈ H) {k : Nat}
    {P : AC.Blk sp.n (List (FG.Att sp.n))} (hP : tr.ProposesAt p k P)
    (hPs : P.slot = s) {i : Nat}
    {ℓp : ACLabel (goldilocksNode sp)} {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    {pay : Payload sp.n} (hc : tr.projAC.CallAt p i ℓp) (hcall : ℓp.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts s) (hPQ : P.parent = some d.head.root)
    {D : AC.Blk sp.n (List (FG.Att sp.n))} (hsD : ℓp.frame.Anc d.start D)
    (hDQ : ℓp.frame.Anc D d.head)
    (hviab : ∀ X, ℓp.frame.Anc D X → ℓp.frame.Anc X d.head → X ∈ ℓp.frame.viableHeads)
    {y : Fin sp.n} (hy : y ∈ H) {j : Nat}
    {ℓy : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hcy : AC.CastAt tr.projAC y j ℓy e) (hes : e.msg.slot = s)
    (hdeadline : tr.time j = sp.ts s + sp.Δ)
    (hib : tr.time i ≤ b) (hjb : tr.time j ≤ b)
    (hflQ : ∀ B ∈ (tr.state y j).fg.tree, Anc (tr.HonestBlocks H) d.head B →
      (tr.state y j).fg.IsViable B) :
    ∀ X, ℓp.frame.Anc D X → ℓp.frame.Anc X d.head →
      Anc (tr.HonestBlocks H) (AC.getAnchor sp e.readPoint ℓy.frame (tr.time j)) X →
      X ≠ d.head →
      ∀ C, AC.IsBest sp (AC.headScore sp ℓp.frame (AC.View.ofLists pay) ((s : Int) - 1))
          {B | B ∈ ℓp.frame.viableTree ℓp.frame.tree ∧ B.parent = some X.root ∧
            AC.headEligible sp ℓp.frame (tr.time i) (AC.View.ofLists pay)
              ((s : Int) - 1) B} C →
        AC.IsBest sp (AC.headScore sp ℓy.frame (AC.mergedVoteView sp e.readPoint ℓy.frame s)
            ((s : Int) - 1))
          {B | B ∈ ℓy.frame.viableTree (AC.voterBlockTree sp e.readPoint ℓy.frame s) ∧
            B.parent = some X.root ∧ AC.headEligible sp ℓy.frame (tr.time j)
              (AC.mergedVoteView sp e.readPoint ℓy.frame s) ((s : Int) - 1) B} C := by
  have _hpath := hDQ
  intro X hDX hXQ hanc
  have run := goldilocks_ac_projection_from hrun hnc
  obtain ⟨hΦy, hΦyU⟩ := AC.frameIn_of_callAt run.localRun hy hcy.1
  have hFX := ((AC.fcRoot_anc_getAnchor hΦy e.readPoint (tr.time j)).mono hΦyU).trans hanc
  have h := proposalVote hrun hnc hp hP hPs hc hcall hd hti hPQ hy hcy hes hs hdeadline hib hjb
    (hFX.trans (hXQ.mono (AC.frameIn_of_callAt run.localRun hp hc).2))
  exact h.suffix_agree run (voter_viableHeads hrun hy hcy hflQ h.held (h.head_anc run).1) hsD hviab
    (viableHeads_of_anc hrun hnc hp hc) X hDX hXQ hanc

/-- **`P` is in the voter's viable voter block tree** under the suffix service from `a₀` with its
catch-up (`SuffixService`), given the voter's `fc_root` below `Q` and viability of every held
descendant of `Q`. -/
theorem proposal_at_voter_of {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
    {H : Set (Fin sp.n)} {tr : GoldilocksTrace sp} {ini}
    (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {a₀ κ b : Time} {s : Nat} (hs : SuffixService H tr a₀ κ b s)
    {p : Fin sp.n} (hp : p ∈ H) {k : Nat}
    {P : AC.Blk sp.n (List (FG.Att sp.n))} (hP : tr.ProposesAt p k P)
    (hPs : P.slot = s) {i : Nat}
    {ℓp : ACLabel (goldilocksNode sp)} {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    {pay : Payload sp.n} (hc : tr.projAC.CallAt p i ℓp)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hPQ : P.parent = some d.head.root) {y : Fin sp.n}
    (hy : y ∈ H) {j : Nat} {ℓy : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hcy : AC.CastAt tr.projAC y j ℓy e)
    (hes : e.msg.slot = s) (hjb : tr.time j ≤ b)
    (hfcQ : Anc (tr.HonestBlocks H) ℓy.frame.F d.head)
    (hflQ : ∀ B ∈ (tr.state y j).fg.tree, Anc (tr.HonestBlocks H) d.head B →
      (tr.state y j).fg.IsViable B) :
    P ∈ ℓy.frame.viableTree (AC.voterBlockTree sp e.readPoint ℓy.frame s) := by
  have hr := (goldilocks_ac_projection_from hrun hnc).localRun
  have hPt := voter_holds_proposal hrun hnc hp hP hPs hc hd hPQ hy hcy hes hs hjb hfcQ
  have hdom : P ∈ AC.voterBlockTree sp e.readPoint ℓy.frame s :=
    ⟨hPt, Or.inr ⟨P, hPt, hPs, .refl⟩⟩
  exact Frame.mem_viableTree_iff.mpr ⟨hdom, (AC.frameIn_of_callAt hr hy hcy.1).1.rooted.2 P hPt, P,
    hdom, voter_viableHeads hrun hy hcy hflQ hPt
      (head_anc_proposal hrun hnc hp hP hPs hc hd hPQ).1, .refl⟩

end Consensus.Goldilocks.Compose

end

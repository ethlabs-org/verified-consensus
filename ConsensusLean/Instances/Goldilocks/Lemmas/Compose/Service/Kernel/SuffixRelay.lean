module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Trace
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Pool
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewAgree
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Kernel.SuffixPath
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.BestChild
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Ready
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transport
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Kernel.FrameFrozen
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Acceptance relay and the proposer's and voter's agreement from AC execution

The proposer's restart bound (`proposal_call_restarts`), the relay of an accepted block into a frame
(`relay_mem_window_before`), and, for a proposal call and a vote at its slot's deadline
(`ProposalVote`), the agreement of the two vote views (`ProposalVote.views_agree`) and of the best
children on the suffix of the proposal walk (`ProposalVote.suffix_agree`). These arguments retain
the supplied block universe and do not inspect the node's block handler or event labels. -/

namespace Consensus.Goldilocks.Compose.ServiceKernel

open AC (ACParams Payload)

variable {sp : ACParams} {FGP : Type} {H : Set (Fin sp.n)}
  {U : Set (AC.Blk sp.n FGP)} {tr : AC.GTrace sp FGP}

/-- A successful proposal call has no restart after the previous slot boundary. -/
theorem proposal_call_restarts {ini}
    (hr : ACLocalRun (AC.goldilocksAC sp FGP) H U tr ini)
    {p : Fin sp.n} (hp : p ∈ H) {i : Nat} {ℓp : ACLabel (AC.goldilocksAC sp FGP)}
    {d : DutyHead sp.n FGP (Payload sp.n)} {pay : Payload sp.n}
    (hc : tr.CallAt p i ℓp) (hcall : ℓp.call = .proposal)
    (hd : (AC.acProposal sp (tr.state p i) ℓp.frame (tr.time i)).2 = some (d, pay)) :
    ∀ c ≤ i, tr.RestartAt p c → tr.time c ≤ sp.ts ((sp.slot (tr.time i) : Int) - 1) := by
  have hx := hr.exec i ℓp hc.2 (hc.1 ▸ hp)
  rw [hc.1, hcall] at hx
  have hpost : tr.post i = (AC.acProposal sp (tr.state p i) ℓp.frame (tr.time i)).1 :=
    (congrArg Prod.fst hx).symm
  have hj : AC.joined sp (tr.post i) (tr.time i) := by
    rw [hpost]
    exact (AC.acProposal_joined_post sp _ _ _).2 (AC.acProposal_joined hd)
  exact ((AC.joined_awake sp) _ H _ tr hr p hp i ℓp hc hj).2

/-- Window service and catch-up deliver an accepted ancestor into a call's frame. -/
theorem relay_mem_window_before {ini}
    (hr : ACLocalRun (AC.goldilocksAC sp FGP) H U tr ini)
    {a₀ κ b : Time} (hsync : AC.ServiceWindowBefore H U a₀ b tr)
    (hcat : CatchACWindowBefore tr H U a₀ κ b)
    {x z : Fin sp.n} (hx : x ∈ H) (hz : z ∈ H)
    {B : AC.Blk sp.n FGP} (hBU : B ∈ U) {jz : Nat}
    {ℓz : ACLabel (AC.goldilocksAC sp FGP)} (hcz : tr.CallAt z jz ℓz)
    (hb : tr.time jz ≤ b) (hκz : a₀ + κ ≤ tr.time jz) {a : Time}
    (hrs : ∀ c ≤ jz, tr.RestartAt z c → tr.time c ≤ a)
    (hacc : B.root = sp.genesisRoot ∨ ∃ kx, tr.AcceptAt x kx B ∧
      max (tr.time kx) a + sp.Δ ≤ tr.time jz)
    (hF : Anc U ℓz.frame.F B) : B ∈ ℓz.frame.tree := by
  have hU := hr.coherent
  obtain ⟨hΦ, -⟩ := AC.frameIn_of_callAt hr hz hcz
  rcases hacc with hg | ⟨kx, hkx, hdl⟩
  · obtain ⟨G, hGU, hGr, hGp⟩ := AC.genesis_mem_of_call sp hr hz _ _ hcz
    obtain rfl : B = G := hU.1 hBU hGU (hg.trans hGr.symm)
    obtain h | ⟨c, -, hcp⟩ := (Relation.ReflTransGen.cases_tail_iff _ _ _).1 hF
    · exact h ▸ hΦ.rooted.1
    · exact absurd (hcp.2.2.symm.trans hGp) (Option.some_ne_none _)
  have hd := (ac_deadline_le_of_restarts hrs _).trans hdl
  by_cases hka : a₀ ≤ tr.time kx
  · obtain ⟨k', hk', hAz, -⟩ := hsync.relay x hx kx B hkx hka z hz jz ℓz hcz (hd.trans hb) hd hF
    exact AC.mem_tree_of_acceptAt sp hr hz hAz hk' hcz hF
  · obtain ⟨k', hk', hAz, -⟩ :=
      hcat.relay x hx kx B hkx (lt_of_not_ge hka) z hz jz ℓz hcz hκz hb hF
    exact AC.mem_tree_of_acceptAt sp hr hz hAz hk' hcz hF

/-- The premises of the suffix facts: the window service from `a` through `b` with its catch-up
before `a + κ ≤ t_{s−1}`; the proposal call of the honest proposer `p` of slot `s` at `t_s`, with
duty head `d` and payload `pay`; the honest slot-`s` vote of `y` cast at `t_s + Δ`; and `P`, the
only slot-`s` block that the voter holds, with the payload `pay` and the parent `d.head`. -/
structure ProposalVote (proposer : Nat → Fin sp.n) (tr : AC.GTrace sp FGP) (H : Set (Fin sp.n))
    (U : Set (AC.Blk sp.n FGP)) (a κ b : Time) (s : Nat) (p y : Fin sp.n) (i j : Nat)
    (ℓp ℓy : ACLabel (AC.goldilocksAC sp FGP)) (d : DutyHead sp.n FGP (Payload sp.n))
    (pay : Payload sp.n) (e : AC.Em sp FGP) (P : AC.Blk sp.n FGP) : Prop where
  window : AC.ServiceWindowBefore H U a b tr
  caught : CatchACWindowBefore tr H U a κ b
  kappa : 0 ≤ κ
  start : a + κ ≤ sp.ts ((s : Int) - 1)
  proposer_mem : p ∈ H
  voter_mem : y ∈ H
  proposer_eq : p = proposer s
  call : tr.CallAt p i ℓp
  call_eq : ℓp.call = .proposal
  result : (AC.acProposal sp (tr.state p i) ℓp.frame (tr.time i)).2 = some (d, pay)
  call_time : tr.time i = sp.ts s
  cast : AC.CastAt tr y j ℓy e
  cast_slot : e.msg.slot = s
  cast_time : tr.time j = sp.ts s + sp.Δ
  call_le : tr.time i ≤ b
  cast_le : tr.time j ≤ b
  held : P ∈ ℓy.frame.tree
  slot : P.slot = s
  payload : P.acPayload = pay
  parent : P.parent = some d.head.root
  unique : ∀ P' ∈ ℓy.frame.tree, P'.slot = s → P' = P

namespace ProposalVote

variable {proposer : Nat → Fin sp.n} {ini : Fin sp.n → AC.ACState sp.n} {a κ b : Time} {s : Nat}
  {p y : Fin sp.n} {i j : Nat} {ℓp ℓy : ACLabel (AC.goldilocksAC sp FGP)}
  {d : DutyHead sp.n FGP (Payload sp.n)} {pay : Payload sp.n} {e : AC.Em sp FGP}
  {P : AC.Blk sp.n FGP} (h : ProposalVote proposer tr H U a κ b s p y i j ℓp ℓy d pay e P)
include h

/-- The proposal call is in slot `s`. -/
theorem call_slot : sp.slot (tr.time i) = s := by
  rw [h.call_time]
  exact AC.slot_of_mem sp s le_rfl ((AC.ts_lt_iff sp).2 (by push_cast; omega))

variable (run : AC.ACRun proposer tr H U ini)
include run

/-- `P` is a child of the duty head in `U`, so the duty head is below slot `s`. -/
theorem head_anc : Anc U d.head P ∧ d.head.slot < s := by
  have hr := run.localRun
  obtain ⟨hΦp, hΦpU⟩ := AC.frameIn_of_callAt hr h.proposer_mem h.call
  have hQ := hΦpU (AC.acProposal_head_mem hΦp h.result)
  have hP := (AC.frameIn_of_callAt hr h.voter_mem h.cast.1).2 h.held
  exact ⟨.single ⟨hQ, hP, h.parent⟩, h.slot ▸ hr.coherent.2 _ hQ P hP h.parent⟩

/-- A block that the voter stamped before the freeze is relayed into the proposer's frame. -/
theorem early_mem {B : AC.Blk sp.n FGP} (hB : B ∈ ℓy.frame.tree)
    (hst : e.readPoint.blockStamp B.root < AC.ETime.of (AC.freeze sp s))
    (hF : Anc U ℓp.frame.F B) : B ∈ ℓp.frame.tree := by
  have hr := run.localRun
  have hy := h.voter_mem
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  have hts : sp.ts (s : Int) = sp.ts ((s : Int) - 1) + 4 * sp.Δ := by simp only [ACParams.ts]; ring
  have hrs := proposal_call_restarts hr h.proposer_mem h.call h.call_eq h.result
  rw [h.call_slot] at hrs
  refine relay_mem_window_before hr h.window h.caught hy h.proposer_mem
    ((AC.frameIn_of_callAt hr hy h.cast.1).2 hB) h.call h.call_le
    (by rw [h.call_time, hts]; linarith only [h.start, hΔ]) hrs ?_ hF
  refine (frame_anc_accepted hr hy j ℓy h.cast.1 B hB B .refl).imp_right
    fun ⟨kx, _, hA⟩ => ⟨kx, hA, ?_⟩
  have hge := blockStamp_ge_of_accept hr hy hA (AC.accept_ne_genesis sp hr hy hA) (j + 1) (by omega)
  rw [Trace.state_succ_of_call _ h.cast.1, ← AC.readPoint_blockStamp_eq hr hy h.cast] at hge
  have hlt := AC.etime_of_lt_of.1 (hge.trans_lt hst)
  simp only [AC.freeze] at hlt
  rw [h.call_time, hts]
  linarith only [hΔ, max_le hlt.le (le_add_of_nonneg_right (mul_nonneg zero_le_three hΔ.le))]

/-- A block other than `P` of the voter block tree, above the proposer's `F`, is in the proposer's
frame: it was relayed before the freeze, or it is at or below the duty head. -/
theorem old_mem {B : AC.Blk sp.n FGP} (hB : B ∈ AC.voterBlockTree sp e.readPoint ℓy.frame s)
    (hBP : B ≠ P) (hF : Anc U ℓp.frame.F B) : B ∈ ℓp.frame.tree := by
  have hU := run.localRun.coherent
  obtain ⟨hΦp, hΦpU⟩ := AC.frameIn_of_callAt run.localRun h.proposer_mem h.call
  obtain ⟨-, hΦyU⟩ := AC.frameIn_of_callAt run.localRun h.voter_mem h.cast.1
  rcases hB.2 with hst | ⟨P', hP', hPs, hBP'⟩
  · exact h.early_mem run hB.1 hst hF
  obtain rfl := h.unique P' hP' hPs
  have hQ := AC.acProposal_head_mem hΦp h.result
  rcases Relation.ReflTransGen.cases_tail (hBP'.mono hΦyU) with heq | ⟨Y, hBY, hY⟩
  · exact absurd heq.symm hBP
  obtain rfl : Y = d.head := hU.1 hY.1 (hΦpU hQ)
    (Option.some_injective _ (hY.2.2.symm.trans h.parent))
  exact AC.frame_mem_of_between sp hU hΦp hΦpU hQ hBY hF

/-- At the vote deadline the proposer and voter have the same merged vote view. -/
theorem views_agree :
    AC.equivocators (AC.View.ofLists pay).votes =
        AC.equivocators (AC.mergedVoteView sp e.readPoint ℓy.frame s).votes ∧
      AC.voters (AC.View.ofLists pay).votes =
        AC.voters (AC.mergedVoteView sp e.readPoint ℓy.frame s).votes ∧
      ∀ X ∈ ℓp.frame.tree, X ∈ ℓy.frame.tree →
        AC.supporters ℓp.frame (AC.View.ofLists pay) ((s : Int) - 1) X =
          AC.supporters ℓy.frame (AC.mergedVoteView sp e.readPoint ℓy.frame s)
            ((s : Int) - 1) X := by
  have hr := run.localRun
  have hp := h.proposer_mem
  have hy := h.voter_mem
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by have := (h.head_anc run).2; omega⟩
  have hcast : (((s' + 1 : Nat) : Int) - 1) = (s' : Int) := by push_cast; ring
  have hts : sp.ts ((s' + 1 : Nat) : Int) = sp.ts (s' : Int) + 4 * sp.Δ := by
    simp only [ACParams.ts]; push_cast; ring
  have start := h.start
  rw [hcast] at start
  refine hcast ▸ AC.view_agree_window_before run run.vstart hp hy h.proposer_eq
    ⟨h.call, h.call_eq, d, h.result⟩ h.call_time h.cast h.cast_slot ⟨P, h.held, h.slot, h.payload⟩
    h.window h.cast_time (by linarith only [start, h.kappa]) h.call_le h.cast_le
    (fun Hd hHd _ hst hF => h.early_mem run hHd hst hF) fun _ _ Hd hHd _ hF => ?_
  refine relay_mem_window_before hr h.window h.caught hp hy
    ((AC.frameIn_of_callAt hr hp h.call).2 hHd) h.cast.1 h.cast_le
    (by rw [h.cast_time, hts]; linarith only [start, hΔ])
    (Growing.SleepyKernel.honest_vote_restarts hr hy h.cast h.cast_slot).1 ?_ hF
  refine (frame_anc_accepted hr hp i ℓp h.call Hd hHd Hd .refl).imp_right
    fun ⟨kx, hkx, hA⟩ => ⟨kx, hA, ?_⟩
  rw [h.cast_time]
  linarith only [max_le (h.call_time ▸ hr.time_mono hkx)
    (show sp.ts (s' : Int) ≤ sp.ts (s' + 1 : Nat) by rw [hts]; linarith only [hΔ])]

/-- Deadline suffix agreement from AC service and held-frame viability geometry. -/
theorem suffix_agree {D : AC.Blk sp.n FGP} (hPv : P ∈ ℓy.frame.viableHeads)
    (hsD : ℓp.frame.Anc d.start D)
    (hviab : ∀ X, ℓp.frame.Anc D X → ℓp.frame.Anc X d.head → X ∈ ℓp.frame.viableHeads)
    (hdesc : ∀ X B, X ∈ ℓp.frame.viableHeads → B ∈ ℓp.frame.tree → Anc U X B →
      B ∈ ℓp.frame.viableHeads) :
    ∀ X, ℓp.frame.Anc D X → ℓp.frame.Anc X d.head →
      Anc U (AC.getAnchor sp e.readPoint ℓy.frame (tr.time j)) X → X ≠ d.head →
      ∀ C, AC.IsBest sp (AC.headScore sp ℓp.frame (AC.View.ofLists pay) ((s : Int) - 1))
          {B | B ∈ ℓp.frame.viableTree ℓp.frame.tree ∧ B.parent = some X.root ∧
            AC.headEligible sp ℓp.frame (tr.time i) (AC.View.ofLists pay) ((s : Int) - 1) B} C →
        AC.IsBest sp
          (AC.headScore sp ℓy.frame (AC.mergedVoteView sp e.readPoint ℓy.frame s) ((s : Int) - 1))
          {B | B ∈ ℓy.frame.viableTree (AC.voterBlockTree sp e.readPoint ℓy.frame s) ∧
            B.parent = some X.root ∧ AC.headEligible sp ℓy.frame (tr.time j)
              (AC.mergedVoteView sp e.readPoint ℓy.frame s) ((s : Int) - 1) B} C := by
  have hr := run.localRun
  have hU := hr.coherent
  obtain ⟨hΦp, hΦpU⟩ := AC.frameIn_of_callAt hr h.proposer_mem h.call
  obtain ⟨hΦy, hΦyU⟩ := AC.frameIn_of_callAt hr h.voter_mem h.cast.1
  have hQt := AC.acProposal_head_mem hΦp h.result
  obtain ⟨hQP, hslt⟩ := h.head_anc run
  obtain ⟨heq, hvot, hsup⟩ := h.views_agree run
  intro X hDX hXQ hanc hne C hC
  have hCQ := winner_on_path hΦp h.result h.call_time (hsD.trans hDX) hXQ hne hC
  obtain ⟨⟨hCp, -⟩, hCX, -⟩ := hC.1
  have hXt := AC.mem_of_anc hXQ hQt
  have hCy := winner_voter_tree hU hΦy hΦyU h.held h.slot hPv hanc (hΦpU hXt)
    (hΦpU hCp) hCX ((hCQ.mono hΦpU).trans hQP)
  have hCs := (Anc.slot_le hΦp.coherent hCQ).1
  have hslot := h.call_slot
  refine AC.isBest_transfer (hviab X hDX hXQ) (by omega) hvot
    (fun B hBp hBy => (AC.headScore_congr sp heq (hsup B hBp hBy)).symm)
    (fun B hB => hB.1) (fun B hB => hB.1.1) hCy ?_ hC
  intro B hB hBX
  have hXB : Anc U X B := .single ⟨hΦpU hXt, hΦyU hB.1.1, hBX⟩
  have hBt := h.old_mem run hB.1 (by
    rintro rfl
    exact hne (hU.1 (hΦpU hXt) (hΦpU hQt) (Option.some_injective _ (hBX.symm.trans h.parent))))
    (((hΦp.rooted.2 X hXt).mono hΦpU).trans hXB)
  exact Frame.mem_viableTree_iff.mpr
    ⟨hBt, hΦp.rooted.2 B hBt, B, hBt, hdesc X B (hviab X hDX hXQ) hBt hXB, .refl⟩

end ProposalVote

end Consensus.Goldilocks.Compose.ServiceKernel

end

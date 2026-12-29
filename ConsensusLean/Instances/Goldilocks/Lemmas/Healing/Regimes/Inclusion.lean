module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Regimes.Sleepy
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Chain
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.ConfirmationLocks
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
import ConsensusLean.Lemmas.Tactic.Linarith
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Compare
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.FrameBase
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Deadline
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolAt
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.DeclaredVoteTransfer
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.BestChild
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Regimes.Outputs
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.FastExpiry
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Tick
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Handlers
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Opponents
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.MergedOpponents
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.DeclaredVotes
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.HandlerCuts
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Confirmation
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Projection.Run

public section

/-! # Goldilocks milestone Regimes: R.2 run facts under `Sleepy`

Two facts of the run for the sleepy rows: a proposer ready at its slot start proposes
(`ready_proposer_proposes`: its tick's `ac_proposal` returns a proposal since it is joined, and
C0.3 accepts the own block); the point after all events at `t` is between two events of every
node (`cutAfter_boundary`).

The file is in the Healing layer for the tick facts of `Healing/Projection/Run`. -/

namespace Consensus.Goldilocks.Regimes

open AC (ACParams Payload)
open Compose

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Set (Fin sp.n)}
  {tr : GoldilocksTrace sp}

/-- **A proposer ready at its slot start proposes** (node-level: its tick at `t_s` runs
the proposal step, `ac_proposal` returns a proposal since it is joined, and C0.3 accepts the own
block). -/
theorem ready_proposer_proposes {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr)
    {s : Nat} (hs : 0 < s) (hready : ReadyAt tr H (catchUp sp) (proposer s) (sp.ts s)) :
    ∃ k P, tr.ProposesAt (proposer s) k P ∧ tr.time k = sp.ts s := by
  have hΔ := sp.toParams.hΔ
  set p := proposer s
  have hp := hready.1
  have ht0 : 0 ≤ sp.ts s := by simp only [ACParams.ts]; positivity
  have hslot : sp.toParams.slotOf (sp.ts s) = s :=
    AC.slot_of_mem sp s le_rfl (by simp only [ACParams.ts]; push_cast; linarith)
  have hpub : sp.toParams.IsPublic (sp.ts s) := ⟨4 * s, by simp only [ACParams.ts]; ring⟩
  have hc : (8 : Time) * sp.Δ ≤ catchUp sp + 1 := by simp only [catchUp]; linarith
  have hJ := ready_implies_joined_of hrun hp ht0 hc hready.2
  obtain ⟨j, x, fgDue, hg⟩ := hrun.tick_of_awake p hp _ ht0 hpub hJ.1
  have hP : Node.Proposes proposer p (sp.ts s) :=
    ⟨by rw [hslot]; exact hs, by rw [hslot, sp.slotTime_eq]; simp only [ACParams.ts],
      by rw [hslot]⟩
  obtain ⟨hc₀, ht₀⟩ := Healing.tick_first_cut hg
  have hj : AC.joined sp (tr.state p j).ac (sp.ts s) :=
    ((joined_projection_from hrun hp _).2.1 j ⟨_, hc₀⟩
      (fun ⟨ℓ, hc', hr⟩ => by
        have := Option.some.inj (hc₀.2.symm.trans hc'.2)
        simp only [Node.acCall, Cut.ac.injEq] at this
        rw [← this] at hr
        cases hr) ht₀).1 hJ.2
  -- `ac_proposal` after the tick's `ac_on_tick` returns a proposal: the tick keeps `restart_time`
  have hj' : AC.joined sp (Node.tickStep proposer dg p (tr.state p j) (sp.ts s) x .acTick).1.ac
      (sp.ts s) := by
    change AC.joined sp ((goldilocksNode sp).step p (tr.state p j).ac
      (Node.frame (tr.state p j)) (sp.ts s) .tick).1 (sp.ts s)
    unfold AC.joined at hj ⊢
    rw [AC.step_restartTime p _ _ _ .tick (by simp)]
    exact hj
  obtain ⟨⟨d, pay⟩, hr⟩ := Option.ne_none_iff_exists'.1
    (show (Node.acProposal (Node.tickStep proposer dg p (tr.state p j) (sp.ts s) x .acTick).1
      (sp.ts s)).2.2 ≠ none from mt AC.acProposal_none_iff.mp (not_not.2 hj'))
  obtain ⟨hacc, ht₂⟩ := Healing.own_block_accepted hrun.toLocalRun
    (requirements_from sp (hrun.vstart p)) hrun.genesis_root_ok hnc hp hg hP hr
  refine ⟨j + 2, _, ⟨⟨⟨true, hacc⟩, ?_⟩, rfl, ?_⟩, ht₂⟩
  · -- the own block is the third cut of the tick, so not the first of a group
    have hlen : 2 <
        (Node.exec proposer dg p (tr.state p j) (sp.ts s) (.tick x fgDue)).2.length := by
      have h1 : (Node.tickStep proposer dg p (tr.state p j) (sp.ts s) x .acTick).2.length = 1 := rfl
      change 2 < (Node.onTick proposer dg p (tr.state p j) (sp.ts s) x fgDue).2.length
      rw [Healing.onTick_eq, Healing.proposal_cuts_some hP hr]
      simp only [List.length_append, List.length_cons, Node.onBlock, Node.mkBlock, lt_irrefl,
        ↓reduceIte]
      split <;> simp <;> omega
    have := (hg.2.1 2 hlen).2.2.2.1
    omega
  · rw [ht₂]
    simp only [Node.mkBlock]
    rw [hslot, sp.slotTime_eq]
    rfl

/-! ## Reads after all events -/

/-- The point after all events at `t` is between two events of every node. -/
theorem cutAfter_boundary {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : GoldilocksRun proposer dg H tr ini)
    {y : Fin sp.n} (hy : y ∈ H) {j : Nat}
    {t : Time} (hj : CutAfter tr j t) : Boundary tr y j := by
  rintro ⟨c, hc⟩
  obtain ⟨j₀, e, k, hg, rfl, -⟩ := call_in_group hrun.toLocalRun hy hc
  have h₀ := hg.2.1 0 (List.length_pos_iff.2 hg.1)
  rw [Nat.add_zero] at h₀
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact h₀.2.2.2.1
  · linarith [hj.1 j₀ (by omega), hj.2, h₀.2.1]

end Consensus.Goldilocks.Regimes

end

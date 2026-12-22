module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.ConfirmationLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.WriteMode
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Client
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Chain
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Locks
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Restart
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Run
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.StepBits
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.RecordLocks
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Handlers
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.HeldCertificates

public section

/-! # Goldilocks under `Sleepy`: where records and locks come from

The provenance part of S1, which needs no
comparability: it holds of every Goldilocks run, by the handlers alone.

* The record `latest_confirmed` is written only by `update_latest_confirmed`, with the result of a
  non-vetoed update or an optimistic selection; restarts keep it. So it names genesis or an
  origin, a block of the node's tree (`record_origin`).
* Every stored lock sits below an origin of its own slot from an earlier cut (`lock_origin`): the
  update of slot `s` locks blocks on its result's path, an optimistic check locks its selection,
  and the lock functions only move locks back (`AC.locks_move_back`). `AC.lock_provenanceU` does
  not tie an update's locks to its result, so both facts come from one induction over the cuts
  of the node (`good_state`), which follows each AC handler (`Good`, `Down`). -/

namespace Consensus.Goldilocks.Compose

open AC (ACParams Vote Payload)
open RecordLocks

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}

/-! ### The AC functions write the record and the locks only from selections

`Good R G A`: the record of `A` satisfies `R` and each stored lock `G`. When `G` is closed under
moving a lock back in the frame (`Down`), every AC function keeps `Good`, given `R` and `G` of the
blocks it newly selects: an optimistic selection (a fast lock of the current slot) and the result
of a non-vetoed update (locks of its slot on ancestors of the result). -/

/-! ### The record and the locks at the cuts of an honest node -/

/-- An FG cut of an honest node leaves its AC state. -/
private theorem ac_of_fg {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat}
    {ℓ : FGLabel sp.toParams (Payload sp.n)} (hc : tr.CallAt y i (.fg ℓ)) :
    (tr.post i).ac = (tr.state y i).ac := RecordLocks.ac_of_fg hrun hy hc

/-- A changed record is an actual selection at this cut, not merely an
origin somewhere in the run. Restarts and FG calls retain the record. -/
theorem record_step_origin {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : GoldilocksRun proposer dg H tr ini)
    {y : Fin sp.n} (hy : y ∈ H) (i : Nat) :
    (tr.state y (i + 1)).ac.latestConfirmed = (tr.state y i).ac.latestConfirmed ∨
      ∃ C ∈ (tr.state y i).fg.tree, C.root = (tr.state y (i + 1)).ac.latestConfirmed ∧
        ∃ s CV, AC.ResultAt tr.projAC y i s C CV ∨
          AC.OptimisticLockAt tr.projAC y i s C CV := by
  let R := fun r => r = (tr.state y i).ac.latestConfirmed ∨
    ∃ C ∈ (tr.state y i).fg.tree, C.root = r ∧
      ∃ s CV, AC.ResultAt tr.projAC y i s C CV ∨ AC.OptimisticLockAt tr.projAC y i s C CV
  by_cases hc : ∃ c, tr.CallAt y i c
  · obtain ⟨c, hc⟩ := hc
    rw [tr.state_succ_of_call hc]
    cases c with
    | fg ℓ => exact Or.inl (congrArg AC.ACState.latestConfirmed (ac_of_fg hrun hy hc))
    | ac ℓ =>
      obtain ⟨hfr, hstep, _, _⟩ := hrun.cutLaw y hy i _ hc
      have hΦ : FrameOK ℓ.frame :=
        hfr ▸ Store.frame_realization _ _ _ _ (fg_reachable hrun.toLocalRun hy i)
      have hΦT : ℓ.frame.tree ⊆ (tr.state y i).fg.tree := by
        rw [hfr]; exact fun _ h => h.1
      have hpc : tr.projAC.CallAt y i ℓ := projAC_callAt.2 hc
      have hps := projAC_state hrun.toLocalRun hy i
      have h : Good R (fun _ => True) (tr.state y i).ac :=
        good_iff.2 ⟨Or.inl rfl, fun _ _ => trivial⟩
      have hD : Down ℓ.frame (fun _ => True) :=
        down_iff.2 fun _ _ _ _ _ _ _ _ _ _ _ => trivial
      have opt : ∀ A₀, AC.OptimisticPoint tr.projAC y i ℓ A₀ → ∀ B,
          AC.optimisticSelect sp A₀ ℓ.frame (tr.time i) = some B →
          R B.root ∧ ∀ _ : Nat, True := by
        intro A₀ hpt B hsel
        have hB : B ∈ ℓ.frame.tree := by
          exact AC.optimisticSelect_mem_tree hsel
        exact ⟨Or.inr ⟨B, hΦT hB, rfl, _, _, Or.inr ⟨ℓ, A₀, hpt, rfl, hsel, rfl⟩⟩, fun _ => trivial⟩
      have emit : ∀ e ∈ ℓ.emits, ∀ B, AC.optimisticSelect sp
          (AC.admitVote sp e.readPoint (tr.time i) e.msg) ℓ.frame (tr.time i) = some B →
          R B.root ∧ ∀ _ : Nat, True := fun e he => opt _ ⟨hpc, Or.inr (Or.inr ⟨e, he, rfl⟩)⟩
      have hpost := congrArg Prod.fst hstep
      have hem := congrArg Prod.snd hstep
      dsimp only at hpost hem
      change R (tr.post i).ac.latestConfirmed
      rw [← hpost]
      cases hcall : ℓ.call with
      | tick =>
        rw [hcall] at hem
        apply (good_iff.1 (good_onTick hΦ hD y h (fun e he => emit e (hem ▸ he)) ?_)).1
        intro ht hs0 hj C hC
        have hu : AC.UpdateAt tr.projAC y i (sp.slot (tr.time i) - 1) ℓ := by
          refine ⟨hpc, hcall, ?_, hps ▸ hj⟩
          change tr.time i = _
          conv_lhs => rw [ht]
          simp only [ACParams.ts]
          push_cast [Nat.cast_sub hs0]
          ring
        exact ⟨Or.inr ⟨C, hΦT (AC.deepest_mem hC).1.1, rfl, _, _,
          Or.inl ⟨ℓ, hu, hps ▸ hC, rfl⟩⟩, fun _ _ _ _ _ => trivial⟩
      | proposal => exact (good_iff.1 (good_proposal h _)).1
      | toFG => exact (good_iff.1 (good_toFG h _)).1
      | message m =>
        rw [hcall] at hem
        exact (good_iff.1 (good_tryVote hΦ hD y (good_optimistic hΦ hD (good_admitVote h _ _)
          (opt _ ⟨hpc, Or.inl ⟨m, hcall, by rw [hps]; rfl⟩⟩))
          (fun e he => emit e (hem ▸ he)))).1
      | block B =>
        rw [hcall] at hem
        exact (good_iff.1 (good_tryVote hΦ hD y (good_optimistic hΦ hD (good_blockReceipt h _ _)
          (opt _ ⟨hpc, Or.inr (Or.inl ⟨B, hcall, by rw [hps]; rfl⟩)⟩))
          (fun e he => emit e (hem ▸ he)))).1
      | restart =>
        change R (AC.acRestart sp y (tr.state y i).ac ℓ.frame (tr.time i)).1.latestConfirmed
        rw [(AC.restart_state sp _ y _ ℓ.frame (tr.time i) hΦ (hrun.time_nonneg i)).2.2.1]
        exact Or.inl rfl
  · rw [tr.state_succ_of_not fun c hc' => hc ⟨c, hc'⟩]
    exact Or.inl rfl

/-- `Good` at every cut of an honest node: its record names a block of its tree that is genesis
or an origin, and each stored lock a block of its tree below an origin of its slot from an
earlier cut. -/
private theorem good_state {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {y : Fin sp.n}
    (hy : y ∈ H) (i : Nat) :
    Good (RecOK tr H (tr.state y i).fg.tree i) (LockOK tr H (tr.state y i).fg.tree i)
      (tr.state y i).ac :=
  RecordLocks.good_state hrun (honest_coherent hrun hnc)
    (fun _ hz k _ => Store.frame_realization _ _ _ _ (fg_reachable hrun.toLocalRun hz k))
    (fun _ hz => (Store.accepted_tree _ _ _ _ (fg_reachable hrun.toLocalRun hz 0)).2.2.1)
    hy (le_refl i)

/-- The record names a held genesis or an actual origin strictly before this cut. -/
theorem record_origin_before {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {y : Fin sp.n} (hy : y ∈ H) (i : Nat) :
    ∃ C ∈ (tr.state y i).fg.tree, C.root = (tr.state y i).ac.latestConfirmed ∧
      (C.root = sp.genesisRoot ∨ ∃ s, OriginBefore tr H C s i) :=
  recOK_iff.1 (good_iff.1 (good_state hrun hnc hy i)).1

/-- **The record names genesis or an origin**, a block of the node's tree. -/
theorem record_origin {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr)
    {y : Fin sp.n} (hy : y ∈ H) (i : Nat) :
    ∃ C ∈ (tr.state y i).fg.tree, C.root = (tr.state y i).ac.latestConfirmed ∧
      (C.root = sp.genesisRoot ∨ ∃ s, Origin tr H C s) :=
  have ⟨C, hC, hCr, h⟩ := recOK_iff.1 (good_iff.1 (good_state hrun hnc hy i)).1
  ⟨C, hC, hCr, h.imp_right fun ⟨s, hs⟩ => ⟨s, hs.origin⟩⟩

/-- **Every stored lock sits below an origin of its slot** whose event precedes the cut, and names
a block of the node's tree. -/
theorem lock_origin {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr)
    {y : Fin sp.n} (hy : y ∈ H) (i : Nat) :
    ∀ l ∈ (tr.state y i).ac.locks, ∃ L ∈ (tr.state y i).fg.tree, L.root = l.block ∧
      ∃ C, OriginBefore tr H C l.slot i ∧ Anc (tr.HonestBlocks H) L C :=
  fun l hl => lockOK_iff.1 ((good_iff.1 (good_state hrun hnc hy i)).2 l hl)

end Consensus.Goldilocks.Compose

end

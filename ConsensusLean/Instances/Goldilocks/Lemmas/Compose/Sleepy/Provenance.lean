module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Chain
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.RecordLocks

public section

/-! # Goldilocks under `Sleepy`: where records and locks come from

The provenance part of S1, which needs no
comparability: it holds of every Goldilocks run, by the handlers alone.

* The record `latest_confirmed` is written only by `update_latest_confirmed`, with the result of a
  non-vetoed update or an optimistic selection; restarts keep it. So it names genesis or an
  origin, a block of the node's tree (`record_origin`).
* Every stored lock sits below an origin of its own slot from an earlier cut (`lock_origin`): the
  update of slot `s` locks blocks on its result's path, an optimistic check locks its selection,
  and the lock functions only move locks back (`AC.locks_move_back`). `AC.lock_provenance` does
  not tie an update's locks to its result, so both facts come from one induction over the cuts
  of the node (`RecordLocks.good_state`), over the record and lock changes of each AC call
  (`RecordLocks.call_steps`). -/

namespace Consensus.Goldilocks.Compose

open AC (ACParams Vote Payload)
open RecordLocks

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}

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
      have hps := projAC_state hrun.toLocalRun hy i
      have hs := call_steps (projAC_callAt.2 hc) hΦ (hrun.time_nonneg i) (hps.symm ▸ hstep)
      rw [hps] at hs
      let R := fun r => r = (tr.state y i).ac.latestConfirmed ∨
        ∃ C ∈ (tr.state y i).fg.tree, C.root = r ∧
          ∃ s CV, AC.ResultAt tr.projAC y i s C CV ∨ AC.OptimisticLockAt tr.projAC y i s C CV
      have h : Good R (fun _ => True) (tr.state y i).ac :=
        good_iff.2 ⟨Or.inl rfl, fun _ _ => trivial⟩
      exact (good_iff.1 (h.steps hΦ (down_iff.2 fun _ _ _ _ _ _ _ _ _ _ _ => trivial) hs
        (fun B hB ⟨CV, hO⟩ => ⟨Or.inr ⟨B, hΦT hB, rfl, _, CV, Or.inr hO⟩, fun _ => trivial⟩)
        fun C hC ⟨CV, hR⟩ => ⟨Or.inr ⟨C, hΦT hC, rfl, _, CV, Or.inl hR⟩,
          fun _ _ _ _ _ => trivial⟩)).1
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
  have ⟨C, hC, hCr, h⟩ := record_origin_before hrun hnc hy i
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

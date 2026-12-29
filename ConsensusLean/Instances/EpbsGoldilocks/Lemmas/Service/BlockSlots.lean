module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Spec.Reads
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.NetService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FrameHeaders
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.IngestInd
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LocalStep

/-! # Every AC block entry is of a slot at most its stamp's

`BlockSlots`: a block enters a node's AC block list only through the AC block call of an accepted
item, stamped at the node's clock, and an item of a later slot is ignored on receipt
(`Family.futureSlot`); erasure and restarts keep the slot. So an honest node never holds a block
of a later slot than its receipt. -/

public section

namespace Consensus.EpbsGoldilocks

open Model Family Wire CallLog

section Local

variable {ep : EpbsParams} {p : Public}

/-- Every AC block entry is of a slot at most the slot of its stamp. -/
def BlockSlots (L : Local ep p) : Prop :=
  ∀ e ∈ L.node.ac.blocks, e.1.slot ≤ (params L).slot e.2

theorem blockSlots_iff {L : Local ep p} :
    BlockSlots L ↔ ∀ e ∈ L.node.ac.blocks, e.1.slot ≤ (params L).slot e.2 := Iff.rfl

/-- What a step from `L` to `U` does to the AC block log: it keeps the log, up to the payment
evidence, and may add one block of a slot already started and of a new root, stamped with the
clock. -/
private def BlocksStep (L U : Local ep p) : Prop :=
  U.node.ac.blocks = L.node.ac.blocks ∨ U.node.ac.blocks = (eraseState L.node.ac).blocks ∨
    ∃ B : Beacon p.n, B.slot ≤ (params L).slot L.time ∧
      (∀ f ∈ (eraseState L.node.ac).blocks, f.1.root ≠ B.root) ∧
      U.node.ac.blocks = (eraseBlock B, L.time) :: (eraseState L.node.ac).blocks

private theorem blocksStep_local {L U : Local ep p} {ℓ} (s : LocalStep AnyObj L U ℓ) :
    BlocksStep L U := by
  classical
  cases s with
  | message o m =>
    exact .inr (.inl (AC.step_blocks (params L) L.key L.node.ac (Goldilocks.Node.frame L.node)
      L.time (.message m) nofun))
  | block o ds B d _ _ _ _ hs =>
    change BlocksStep L {L with node := (Goldilocks.Node.onBlock L.key (declared L d).node
      L.time B).1}
    obtain ⟨-, h⟩ | ⟨fg, -, h⟩ := onBlock_cases (S := declared L d) hs
    · exact .inl (congrArg (fun r => r.1.ac.blocks) h)
    · have h := congrArg (fun r => r.1.ac.blocks) h
      by_cases hr : ∃ C u, (C, u) ∈ (eraseState L.node.ac).blocks ∧ C.root = B.root
      · refine .inr (.inl (h.trans ?_))
        change (AC.tryHead (params L) (AC.optimistic (params L) (if _ then _ else _) _ _) _ _
          _).1.blocks = _
        rw (config := {transparency := .default}) [AC.tryHead_blocks, AC.optimistic_blocks,
          ite_eq_left hr]
        rfl
      · exact .inr (.inr ⟨B, Nat.le_of_not_lt hs, fun f hf hfr => hr ⟨f.1, f.2, hf, hfr⟩,
          h.trans (AC.step_block_blocks (params L) L.key _ _ L.time B hr)⟩)
  | _ => exact .inl rfl

private theorem blocksStep_own {L U : Local ep p} {d ℓ} (s : OwnStep L U d ℓ) :
    BlocksStep L U := by
  have call (t : Time) (c) (hc : ∀ B, c ≠ .block B) :=
    AC.step_blocks (params L) L.key L.node.ac (Goldilocks.Node.frame L.node) t c hc
  cases s with
  | tick t => exact .inr (.inl (call t .tick nofun))
  | proposal => exact .inr (.inl (call L.time .proposal nofun))
  | toFG => exact .inr (.inl (call L.time .toFG nofun))
  | _ => exact .inl rfl

private theorem BlockSlots.erase {L : Local ep p} (h : BlockSlots L) :
    ∀ e ∈ (eraseState L.node.ac).blocks, e.1.slot ≤ (params L).slot e.2 := by
  intro e he
  obtain ⟨⟨B, t⟩, hB, rfl⟩ := List.mem_map.mp he
  exact h (B, t) hB

private theorem BlockSlots.step {L U : Local ep p} (s : BlocksStep L U) (h : BlockSlots L) :
    BlockSlots U := by
  intro e he
  rcases s with s | s | ⟨B, hB, -, s⟩ <;> rw [s] at he
  · exact h e he
  · exact h.erase e he
  · rcases List.mem_cons.mp he with rfl | he
    · exact hB
    · exact h.erase e he

end Local

/-! ### The stamp of a block entry is the time of its insertion -/

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **Every AC block entry of every node at every cut is of a slot at most its stamp's.** -/
theorem blockSlots_atCut (r : (epbsSystem ep V).Run) (v : V) (i : Nat) :
    BlockSlots (Reads.atCut r v i) := by
  refine RunInv.stateBefore (rho := r.2) (v := v) (Ok := AnyObj) (I := BlockSlots)
    { step := fun s => BlockSlots.step (blocksStep_local s)
      own := fun s => BlockSlots.step (blocksStep_own s)
      pending := fun _ _ _ => trivial
      digests := fun _ _ _ => trivial
      inbox := fun _ _ _ _ _ => trivial
      drain := fun h => h
      receive_start := fun _ h => h
      clock := fun _ _ h => h
      deliver := fun _ h => h
      restart := fun _ h => h.erase } (fun e he => ?_) i
  change e ∈ [((params (Reads.atCut r v 0)).toParams.genesisBlock
    (epbsAC (params (Reads.atCut r v 0))).genesisPayload, (0 : Time))] at he
  obtain rfl := List.mem_singleton.mp he
  exact Nat.zero_le _

end Consensus.EpbsGoldilocks

end

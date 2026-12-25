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

section Insert

variable {ep : EpbsParams} {p : Public}

/-- From a reference list `S` of erased entries, at time `T`: `S` is kept, and every other entry is
stamped `T` and of a root not in `S`. -/
private def NewAt (S : List (Beacon p.n × Time)) (T : Time) (l : List (Beacon p.n × Time)) : Prop :=
  (∀ f ∈ S, f ∈ l) ∧ ∀ e ∈ l, e ∈ S ∨ (e.2 = T ∧ ∀ f ∈ S, f.1.root ≠ e.1.root)

variable {S : List (Beacon p.n × Time)}

private theorem NewAt.erase (hS : ∀ f ∈ S, eraseBlock f.1 = f.1) {T : Time} {A : State p.n}
    (h : NewAt S T A.blocks) : NewAt S T (eraseState A).blocks := by
  refine ⟨fun f hf => List.mem_map.mpr ⟨f, h.1 f hf, Prod.ext (hS f hf) rfl⟩, fun e he => ?_⟩
  obtain ⟨⟨B, u⟩, hB, rfl⟩ := List.mem_map.mp he
  refine (h.2 _ hB).imp_left fun hB => ?_
  change (eraseBlock B, u) ∈ S
  rwa [show eraseBlock B = B from hS _ hB]

private theorem NewAt.step (hS : ∀ f ∈ S, eraseBlock f.1 = f.1) {T : Time} {L U : Local ep p}
    (s : BlocksStep L U) (hT : L.time = T) (h : NewAt S T L.node.ac.blocks) :
    NewAt S T U.node.ac.blocks := by
  rcases s with s | s | ⟨B, -, hB, s⟩ <;> rw [s]
  · exact h
  · exact h.erase hS
  · have h := h.erase hS
    exact ⟨fun f hf => List.mem_cons_of_mem _ (h.1 f hf), List.forall_mem_cons.mpr
      ⟨.inr ⟨hT, fun f hf => hB f (h.1 f hf)⟩, h.2⟩⟩

end Insert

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

/-- **One event adds only entries stamped with its time, of new roots.** -/
theorem blocks_event (r : (epbsSystem ep V).Run) (hv : (epbsSystem ep V).Valid r) (v : V)
    (j : Nat) : ∀ e ∈ (Reads.atCut r v (j + 1)).node.ac.blocks,
      e ∈ (Reads.atCut r v j).node.ac.blocks ∨
        (e.2 = evtTime r j ∧ ∀ f ∈ (Reads.atCut r v j).node.ac.blocks, f.1.root ≠ e.1.root) := by
  let S : List (Beacon (pubOf r.1).n × Time) := (Reads.atCut r v j).node.ac.blocks
  have hS : ∀ f ∈ S, eraseBlock f.1 = f.1 := Family.blocks_erased hv v j
  have h₀ : NewAt S (evtTime r j) S := ⟨fun _ h => h, fun e (h : e ∈ S) => Or.inl h⟩
  have key : LogDutyInv (Reads.atCut r v j) (DutyAt (evtTime r j)) AnyObj fun L _ =>
      NewAt S (evtTime r j) L.node.ac.blocks ∧ L.time = evtTime r j :=
    { step := fun s h => ⟨h.1.step hS (blocksStep_local s) h.2, by cases s <;> exact h.2⟩
      own := fun s _ h => ⟨h.1.step hS (blocksStep_own s) h.2, by cases s <;> exact h.2⟩
      pending := fun _ _ _ => trivial
      inbox := fun _ _ _ _ _ => trivial
      drain := fun h => h
      start := fun t hd h => ⟨h.1, hd t (.inr rfl)⟩ }
  exact (key.next_cut_valid hv ((digestsOk_iff _ _).mpr fun _ _ _ => trivial)
    (Q := fun L _ => NewAt S (evtTime r j) L.node.ac.blocks) (fun h => h.1) h₀
    (fun _ => ⟨h₀, rfl⟩) (fun _ => ⟨h₀, rfl⟩) (fun _ _ _ _ _ => trivial) (h₀.erase hS)).2

/-- **Every AC block entry of a node at cut `i` is genesis, or was inserted at an event `k < i`
where the node accepted a block erasing to it, stamped with that event's time.** -/
theorem block_entry_inserted (r : (epbsSystem ep V).Run) (hv : (epbsSystem ep V).Valid r)
    (v : V) : ∀ i, ∀ e ∈ (Reads.atCut r v i).node.ac.blocks,
      e ∈ (Reads.atCut r v 0).node.ac.blocks ∨
        ∃ k < i, e.2 = evtTime r k ∧ ∃ D, eraseBlock D = e.1 ∧ AcceptAt r v k D := by
  intro i
  induction i with
  | zero => exact fun e he => Or.inl he
  | succ i ih =>
    intro e he
    rcases blocks_event r hv v i e he with h | ⟨ht, hroot⟩
    · rcases ih e h with h0 | ⟨k, hk, h1⟩
      · exact Or.inl h0
      · exact Or.inr ⟨k, by omega, h1⟩
    · right
      obtain ⟨D, hD, hDe⟩ :=
        (blockCorrespondence_iff.mp (blockCorrespondence_atCut r v (i + 1))).2.1 _ _ he
      have hn : D ∉ (Reads.atCut r v i).node.fg.tree := by
        intro hDi
        obtain ⟨t', ht'⟩ := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r v i)).1 D hDi
        exact hroot _ ht' (by rw [← hDe])
      exact ⟨i, Nat.lt_succ_self i, ht, D, hDe, (Family.new_block hv v hn hD).1⟩

end Consensus.EpbsGoldilocks

end

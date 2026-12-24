module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Coherent
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Unforgeable
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Spec.Reads
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Certificates
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.FixedFaults

public section

/-! # FG store facts at the event cuts of an ePBS run

The FG store of a node at an event cut (`Reads.atCut`) is the store of the run trace's FG
projection at the cut's offset, so the projection's facts hold at the event cuts, for every node:
the blocks the nodes hold are coherent (`held_coherent`). -/

namespace Consensus.EpbsGoldilocks.FGProjection.RunCuts

open Goldilocks Model Consensus.EpbsGoldilocks.Family Calls

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- The blocks that some node holds at some event cut. -/
def HeldBlocks (r : (epbsSystem ep V).Run) : Set (Beacon (Fintype.card V)) :=
  {B | ∃ y i, B ∈ (Reads.atCut r y i).node.fg.tree}

theorem mem_heldBlocks {r : (epbsSystem ep V).Run} {B : Beacon (Fintype.card V)} :
    B ∈ HeldBlocks r ↔ ∃ y i, B ∈ (Reads.atCut r y i).node.fg.tree := Iff.rfl

variable (r : (epbsSystem ep V).Run)

/-- The store at an event cut is the projection's store at the cut's offset. -/
private theorem mem_atCut_tree (hn : 0 < (pubOf r.1).n) {y : V} {i : Nat}
    {B : Beacon (Fintype.card V)} : B ∈ (Reads.atCut r y i).node.fg.tree ↔
      B ∈ ((runTrace r.2 hn).projFG.store (r.2.ownKey y)
        (offs r.2 hn (min i r.2.events.length))).tree := by
  have hs : r.2.stateBefore (min i r.2.events.length) = r.2.stateBefore i := by
    by_cases h : i ≤ r.2.events.length
    · rw [Nat.min_eq_left h]
    · have h' : r.2.events.length ≤ i := by omega
      rw [Nat.min_eq_right h']
      simp only [Model.Run.stateBefore, List.take_of_length_le h', List.take_of_length_le le_rfl]
  change _ ↔ B ∈ ((runTrace r.2 hn).projFG.state (r.2.ownKey y)
    (offs r.2 hn (min i r.2.events.length))).1.tree
  rw [state_offs r.2 hn (Nat.min_le_right _ _), hs,
    show r.2.key (r.2.ownKey y) = y from r.2.key.apply_symm_apply y]
  rfl

/-- A held block is in its holder's final tree. -/
private theorem final_of_held {B : Beacon (Fintype.card V)} (hB : B ∈ HeldBlocks r) :
    ∃ v, B ∈ (r.2.stateBefore r.2.events.length v).st.node.fg.tree := by
  obtain ⟨y, i, hB⟩ := hB
  have hn : 0 < (pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨y⟩
  refine ⟨r.2.key (r.2.ownKey y), fg_tree_final r.2 hn _ _ ((mem_atCut_tree r hn).mp hB)⟩

/-- **The held blocks are coherent.** Without an observed hash collision, roots are injective on
the blocks the nodes hold, and slots increase along their parent edges. -/
theorem held_coherent (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {S : Set (Beacon (Fintype.card V))} (hS : S ⊆ HeldBlocks r) : Coherent S := by
  have hroot := final_root_injOn r hv hnc
  refine ⟨hroot.mono fun B hB => final_of_held r (hS hB), fun B hB C hC hp => ?_⟩
  obtain ⟨y, i, hCt⟩ := hS hC
  have hn : 0 < (pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨y⟩
  have hCs := (mem_atCut_tree r hn).mp hCt
  obtain ⟨-, hcoh, -, hanc⟩ := Store.accepted_tree _ _ _ _ (fg_reachable r.2 hn (r.2.ownKey y)
    (offs r.2 hn (min i r.2.events.length)))
  rcases Relation.ReflTransGen.cases_tail (hanc C hCs) with hG | ⟨X, -, hX, -, hXC⟩
  · rw [hG] at hp; cases hp
  · have hXr : X.root = B.root := Option.some.inj (hXC.symm.trans hp)
    have hXH : X ∈ HeldBlocks r := ⟨y, i, (mem_atCut_tree r hn).mpr hX⟩
    have hXB : X = B := hroot (final_of_held r hXH) (final_of_held r (hS hB)) hXr
    subst hXB
    exact hcoh.2 X hX C hCs hXC

end Consensus.EpbsGoldilocks.FGProjection.RunCuts

end

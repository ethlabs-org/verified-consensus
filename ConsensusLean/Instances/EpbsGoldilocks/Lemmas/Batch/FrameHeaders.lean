module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.NodeEffect
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Inclusion
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FullParentSample

/-! # Accepted FG headers are retained at the output boundary -/

public section

namespace Consensus.EpbsGoldilocks.Family

open Goldilocks Model Wire

variable {ep : EpbsParams} {p : Public} {hn : 0 < p.n}

/-- The AC's block log holds exactly the stored blocks, and none carries payment evidence. -/
def Covered (st : NodeSt ep p hn) : Prop :=
  (∀ B ∈ st.ac.blocks.map Prod.fst, eraseBlock B = B) ∧
  ∀ B : Beacon p.n, st.fg.blocks B.root = some B ↔ B ∈ st.ac.blocks.map Prod.fst

theorem Covered.erase {st : NodeSt ep p hn} (h : Covered st) :
    (eraseState st.ac).blocks = st.ac.blocks := by
  change st.ac.blocks.map (Prod.map eraseBlock id) = _
  conv_rhs => rw [← List.map_id st.ac.blocks]
  apply List.map_congr_left
  rintro ⟨B,u⟩ hm
  change (eraseBlock B,u) = (B,u)
  rw [h.1 B (List.mem_map_of_mem (f := Prod.fst) hm)]

private theorem Covered.keep {st st' : NodeSt ep p hn} (h : Covered st)
    (hf : st'.fg.blocks = st.fg.blocks)
    (ha : st'.ac.blocks = st.ac.blocks ∨ st'.ac.blocks = (eraseState st.ac).blocks) :
    Covered st' := by
  have ha := ha.elim id (·.trans h.erase)
  unfold Covered
  rwa [hf, ha]

private theorem Covered.inv (k : Fin p.n) : NodeInv (hn := hn) (ep := ep) k Covered := by
  intro st st' hs h
  rcases hs.log fun B hB => by rw [(h.2 B).mpr hB]; exact Option.some_ne_none _ with
    ⟨hf, ha⟩ | ⟨B, t, hB, hf, ha⟩
  · exact h.keep hf ha
  have fresh (C : Beacon p.n) (hr : C.root = B.root) : C ∉ st.ac.blocks.map Prod.fst := by
    intro hm
    have hb := (h.2 C).mpr hm
    rw [hr, hB.fresh] at hb
    cases hb
  unfold Covered
  rw [ha, h.erase, hf]
  refine ⟨fun C hC => ?_, fun C => ?_⟩
  · rcases List.mem_cons.mp hC with rfl | hC
    exacts [hB.erased, h.1 C hC]
  · let retained : List (Beacon p.n) := st.ac.blocks.map Prod.fst
    change Function.update st.fg.blocks B.root (some B) C.root = some C ↔ C ∈ B :: retained
    rw [List.mem_cons]
    by_cases hr : C.root = B.root
    · have hnot : C ∉ retained := fresh C hr
      rw [hr, Function.update_self, or_iff_left hnot]
      exact Option.some_inj.trans eq_comm
    · rw [Function.update_of_ne hr, or_iff_right (fun he => hr (congrArg Block.root he))]
      exact h.2 C

private theorem Covered.init (k : Fin p.n) (own : Role → Bool) :
    Covered (hn := hn) (Family.init ep p k own).node := by
  let a := epbsAC (clock ep p (Nat.zero_lt_of_lt k.isLt))
  let G := (clock ep p (Nat.zero_lt_of_lt k.isLt)).toParams.genesisBlock a.genesisPayload
  change (∀ B ∈ [G], eraseBlock B = B) ∧
    ∀ B, (if B.root = ep.genesisRoot then some G else none) = some B ↔ B ∈ [G]
  refine ⟨?_, ?_⟩
  · intro B hB
    obtain rfl := List.mem_singleton.mp hB
    rfl
  · intro B
    rw [List.mem_singleton]
    constructor
    · split
      · exact fun h => (Option.some.inj h).symm
      · intro h; cases h
    · rintro rfl
      exact ite_eq_left rfl

theorem covered_atCut {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (i : Nat) :
    Covered (hn := Nat.zero_lt_of_lt (r.2.ownKey v).isLt) (Reads.atCut r v i).node :=
  (Covered.inv _).stateBefore (fun own => .init _ own) i

/-- Every header in the current FG frame is retained in the AC path log. -/
theorem frame_header_retained {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (i : Nat) :
    let L := Reads.atCut r v i
    ∀ B ∈ (Goldilocks.Node.frame L.node).tree, B ∈ L.node.ac.blocks.map Prod.fst := by
  intro L B hB
  exact ((covered_atCut r v i).2 B).mp hB.1

/-- The FG store and the AC path log hold the same headers, pruned or not. -/
theorem store_header_retained {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (i : Nat) (B : Beacon (Fintype.card V)) :
    (Reads.atCut r v i).node.fg.blocks B.root = some B ↔
      B ∈ (Reads.atCut r v i).node.ac.blocks.map Prod.fst :=
  (covered_atCut r v i).2 B

/-- A header of the AC path log carries no payment evidence. -/
theorem header_erased {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (i : Nat) :
    ∀ B ∈ (Reads.atCut r v i).node.ac.blocks.map Prod.fst, eraseBlock B = B :=
  (covered_atCut r v i).1

end Consensus.EpbsGoldilocks.Family

end

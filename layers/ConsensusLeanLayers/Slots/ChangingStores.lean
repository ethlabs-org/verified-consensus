module
public import ConsensusLeanLayers.Slots.Names
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Fresh
import ConsensusLeanLayers.Slots.NamesProof
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Held

public section

/-! # From names of blocks to the stores of nodes

The levels speak of blocks by name, and `LeadersFinal` of the stores in which nodes hold them. Two
facts are enough to go from one to the other, for each engine that is read through `Slots/Names`. -/

namespace Consensus.Layers.Slots.Reading.IsStore

open Goldilocks Goldilocks.TableRule ProtocolBlocks

variable {V : Type} {x : Reading V} {st st' : Store x.P x.Payload}
  {A B : NodeBlock x.P x.Payload}

/-- **If a block is below another, its chain begins the chain of the other**, also if two nodes hold
them. -/
theorem chain_prefix (hx : x.Sound) (hs : x.IsStore st) (hs' : x.IsStore st') (hA : A ∈ st.tree)
    (hB : B ∈ st'.tree) (h : Below (⟨A.root⟩ : Name x) ⟨B.root⟩) :
    (st.σ A.root).chain <+: (st'.σ B.root).chain := by
  obtain ⟨A', hA', e, ha⟩ := (hs'.below_iff hx hB).1 h
  obtain rfl : A' = A := hx.coherent.1 (hs'.sub hA') (hs.sub hA) e
  rw [← hs.chain_eq hx hA, hs'.chain_eq hx hA']
  exact held_anc_prefix hs'.reachable ha

/-- **Leaders that come in time finalize the first block**, in the store of a node whose block `B`
is above all of theirs: if the chain gains a height from each of them to every one a round of `m`
slots later. -/
theorem window (hx : x.Sound) (hs : x.IsStore st) {O : Set Nat} {m : Nat}
    (hO : TimelyLeaders O m x.P.fg.δt) {P : Nat → NodeBlock x.P x.Payload} (hB : B ∈ st.tree)
    (hP : ∀ j ∈ O, P j ∈ x.held) (below : ∀ j ∈ O, Below (⟨(P j).root⟩ : Name x) ⟨B.root⟩)
    (slots : ∀ j ∈ O, (P j).slot = (P 0).slot + j)
    (up : ∀ i ∈ O, ∀ j ∈ O, i + m ≤ j →
      x.record.height ⟨(P i).root⟩ < x.record.height ⟨(P j).root⟩) :
    P 0 ∈ st.tree ∧ st.Anc (P 0) B ∧ FinalizesAt st (P 0) B := by
  have key : ∀ j ∈ O, P j ∈ st.tree ∧ st.Anc (P j) B := fun j hj => by
    obtain ⟨A, hA, e, ha⟩ := (hs.below_iff hx hB).1 (below j hj)
    obtain rfl : A = P j := hx.coherent.1 (hs.sub hA) (hP j hj) e
    exact ⟨hA, ha⟩
  refine ⟨(key 0 hO.1).1, (key 0 hO.1).2, finalizesAt_of_timelyLeaders hs.reachable hO
    (fun j hj => (key j hj).1) (fun j hj => (key j hj).2) slots fun i hi j hj h => ?_⟩
  have := up i hi j hj h
  rwa [hs.height hx (key i hi).1, hs.height hx (key j hj).1] at this

end Consensus.Layers.Slots.Reading.IsStore
end

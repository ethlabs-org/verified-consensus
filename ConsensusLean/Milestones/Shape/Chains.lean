module
public import ConsensusLean.ProtocolBlocks.Spec.Blocks
public import ConsensusLean.Spec.Model.Objects

@[expose] public section

/-! # Rules for the output chains of a chain shape

Linkage, increasing positions and provenance, as predicates on a chain. Chains are compared
structurally, never through digests. -/

namespace Consensus.Blocks.Chain

variable {Info : Type}

/-- Each header names the previous one: the first names `prev`, each later one
the digest of its predecessor under `hash`. -/
def LinkedFrom (hash : Header Info → Nat) : ParentRef → Chain Info → Prop
  | _, [] => True
  | prev, h :: t => h.parent = prev ∧ LinkedFrom hash (.digest (hash h)) t

/-- The chain is linked from the root under `hash`. -/
def Linked (hash : Header Info → Nat) (c : Chain Info) : Prop := LinkedFrom hash .root c

/-- Positions strictly increase along the chain, starting above `start`. -/
def PosFrom : Nat → Chain Info → Prop
  | _, [] => True
  | prev, h :: t => prev < h.pos ∧ PosFrom h.pos t

/-- Positions strictly increase along the chain, starting above 0 (the root's
position). -/
def PosIncreasing (c : Chain Info) : Prop := PosFrom 0 c

/-- Provenance: every header is in `seen` as an item signed in a role that
`ok` accepts for it (the shape passes its closed `ProposalRole`). -/
def Provenant {n : Nat} {Role Body : Type} (seen : Set (Model.Obj n Role (Header Info) Body))
    (ok : Header Info → Role → Prop) (c : Chain Info) : Prop :=
  ∀ h ∈ c, ∃ k r cs, ok h r ∧ Model.Obj.mk (.signed k r) (.item h) cs ∈ seen

end Consensus.Blocks.Chain
end

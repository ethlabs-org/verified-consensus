module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.ForkChoice

@[expose] public section

/-! # The refined chain through a tip, and the release and payment counts

`refinedPath` returns the retained beacon path through the tip, oldest first, with a payload status
for each block; both node outputs use it. On the waiting-builder path, before or at the release
cutoff, the node queues the first eligible current-slot envelope if it has not already released in
that slot. Eligibility requires at least `releaseCount` distinct HEAD signers supporting that root.
A proposal includes payment evidence for each held block from either of the preceding two slots with
at least `paymentCount` distinct HEAD signers supporting its root. Both counts take the committee
size. What the evidence does to balances is in `Milestones/Spec/Settlement`: no certified statement
reads it. -/

namespace Consensus.EpbsGoldilocks

variable {n : Nat}

/-- Reconstruct the canonical prefix from retained headers, including strict ancestors
pruned from the FG frame. Only a matching parent binding contributes its status. -/
noncomputable def refinedPath (blocks : List (Beacon n)) (tip : Node) : List (Beacon n × Status) :=
  let rec collect : Nat → Node → List (Beacon n × Status)
    | 0, _ => []
    | k + 1, x => match blocks.find? (fun B => B.root == x.root) with
      | none => []
      | some B =>
        let parent := B.parent.bind fun p => blocks.find? (fun C => C.root == p && C.slot < B.slot)
        let before := match parent with
          | none => []
          | some C => collect k ⟨C.root,
              if B.acPayload.parentPayload = some C.acPayload.bid.digest then .full else .empty⟩
        before ++ [(B, x.status)]
  collect blocks.length tip

def releaseCount (N : Nat) := (3 * N + 4) / 5
def paymentCount (N : Nat) := (4 * N + 4) / 5

end Consensus.EpbsGoldilocks

end

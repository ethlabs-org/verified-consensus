module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Spec.Settlement
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Spec.System

@[expose] public section

namespace Consensus.EpbsGoldilocks.Reads

variable {n : Nat}

/-- Payload receipt stamps: the first receipt time of each payload, recorded on envelope receipt. -/
def samples (A : State n) := A.observations

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- Concrete node at an event cut. A cut index distinguishes simultaneous events. -/
noncomputable def atCut (r : (epbsSystem ep V).Run) (v : V) (i : Nat) :
    Family.Local ep (Model.pubOf r.1) :=
  (r.2.stateBefore i v).st

/-- Tallies consumed by this event, in execution order; the final event also has a post-state. -/
noncomputable def talliesAt (r : (epbsSystem ep V).Run) (v : V) (i : Nat) :=
  let pre := (atCut r v i).node.ac.tallies
  let post := (atCut r v (i+1)).node.ac.tallies
  (post.take (post.length - pre.length)).reverse

/-- Root-specific builder checks within one event, ordered by processed subobject. -/
noncomputable def releaseChecksAt (r : (epbsSystem ep V).Run) (v : V) (i : Nat) :=
  let pre := (atCut r v i).releaseChecks
  let post := (atCut r v (i+1)).releaseChecks
  (post.take (post.length - pre.length)).reverse

noncomputable def views (r : (epbsSystem ep V).Run) (v : V) (i : Nat) (t : Time)
    (proposer : Bool) :=
  let L := atCut r v i
  AC.views (Family.params L) L.node.ac (Goldilocks.Node.frame L.node) t proposer

/-- Replay from opening balances on the chosen output, accepting only actually signed,
assigned proof objects in a canonical carrier. -/
noncomputable def ledger (r : (epbsSystem ep V).Run) (v : V) (i : Nat) (o : Output) :=
  let L := atCut r v i
  let chain := Family.chain L o
  let evidence := fun root => L.certificates.filterMap fun (carrier, e) =>
    if carrier = root then some e else none
  ledgerFold (fun k => ep.collateral k.val) L.node.ac.holds id (fun s => r.2.sel (.c1 s))
    (fun w => Family.backed L.seen (.head w)) evidence chain

end Consensus.EpbsGoldilocks.Reads

end

module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Inclusion

@[expose] public section

/-! # A1.1 at an ePBS HEAD cast

Compare the observations made by the two duties, not a reconstruction of their votes from
the pools at the end of the slot. No liveness, aligned pins or honest committee is assumed. -/

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] (ep : EpbsParams)

/-- Bridge a recorded tally to a walk input. Replay that very frame, time and role and
match the entire tally added there, before `tryHead` marks its emitted ballot. Quantifying
over every matching input includes the actual call even if later packet parts add samples. -/
def WalkInput (sp : Goldilocks.AC.ACParams) (q : Tally sp.n) (proposer : Bool)
    (A : State sp.n) : Prop :=
  (AC.walk sp A q.frame q.time proposer).1.tallies = {q with emittedHead := none} :: A.tallies

/-- The local state the proposal duty of event `i` at time `t` reads at node `v`: the clock
applied to the state before the event, then the `.tick` duty with its own recordings. -/
noncomputable def proposalRead (r : (epbsSystem ep V).Run) (i : Nat) (v : V) (t : Time) :
    Family.Local ep (Model.pubOf r.1) :=
  let nd := r.2.stateBefore i v
  let pre : Model.Node (Model.protoOf (epbsFamily ep) r.1) :=
    ⟨(Model.protoOf (epbsFamily ep) r.1).clock nd.st t (Model.mempool r.2.inbox v t), nd.seen⟩
  (r.2.dutyStep v pre (.tick t)).1.st

end Consensus.EpbsGoldilocks

end

module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint

@[expose] public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] (r : (epbsSystem ep V).Run)

/-- Source as returned by the logged AC call, also when the subsequent FG signing
attempt is refused. The AC pre-state is internal to the engine event. -/
def ReportEntry (y : V) (i p : Nat) (Φ : Frame (Fintype.card V)) (B : Beacon (Fintype.card V)) :=
  ∃ e, (eventLog r y i)[p]? = some e ∧ ∃ ℓ, e.cut = .ac ℓ ∧ ℓ.call = .toFG ∧ ℓ.frame = Φ ∧
    ((epbsAC (Family.params (Reads.atCut r y i))).toFG e.acPre ℓ.frame (evtTime r i)).2 = some B

def CompatibleNodes (x y : Node) := RunExtends r x y ∨ RunExtends r y x

def CleanRun := (epbsSystem ep V).Valid r ∧ ¬ (epbsSystem ep V).Excuse r

end Consensus.EpbsGoldilocks

end

module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy

@[expose] public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} (r : (epbsSystem ep V).Run)

def slotStart (s : Nat) : Time := 4 * r.1.ΔAC * s

def HonestProposal (i : Nat) (B : Beacon (Fintype.card V)) := Proposed ep r i B ∧
  r.2.point.HonestAt (r.2.key B.proposer) (slotStart r B.slot + r.1.ΔAC)

/-- The advertised heal coefficient is `24k + 20T + 36X + 76`. The final route needs all of it
(`final_opening_before_anchor`). -/
theorem healCoeff_ge (ep : EpbsParams) (X : ℕ+) (cap : Capability) :
    24 * ep.k + 20 * ep.timeout + 36 * (X : Nat) + 76 ≤ (epbsContract ep).params.heal cap X :=
  le_rfl

/-- The heal coefficient covers the catch-up and one delay more, so the readers are ready before the
heal point (`ProtocolBlocks.ready_le_heal`). -/
theorem catchUp_lt_healCoeff (ep : EpbsParams) (X : ℕ+) (cap : Capability) :
    (12 : Time) + 1 ≤ ((epbsContract ep).params.heal cap X : Time) := by
  exact_mod_cast (show 12 + 1 ≤ _ by omega).trans (healCoeff_ge ep X cap)

/-- **What healing needs of the timeout**: an FG vote arrives by it, and the reset fits before
the heal point. How soon honest leaders come is a matter of the final window alone
(`ProtocolBlocks.TimelyLeaders`). -/
structure HealTimeout (ep : EpbsParams) : Prop where
  slots : ep.fgSlots ≤ ep.timeout
  six : 6 ≤ ep.timeout

end Consensus.EpbsGoldilocks

end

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

/-- Read the pre-call frame's floor, including in an event with multiple AC/FG cuts. -/
def ReportInFrame (y : V) (i : Nat) := ∀ p Φ B, ReportEntry r y i p Φ B →
  ∃ R ∈ Φ.tree, eraseBlock R = B ∧ Φ.Anc Φ.F R

def FrameWindow (lo hi : Time) (M : Nat) (top : Prop) (J : Beacon (Fintype.card V)) :=
  ∀ y i p, p < (eventLog r y i).length → r.2.point.HonestAt y (evtTime r i) →
  lo ≤ evtTime r i → evtTime r i ≤ hi →
  let fg := fgBeforeCall r y i p
  fg.hmax = M ∧ (fg.hmax = fg.hj + 1 ↔ top) ∧ (top → fg.J = J)

def HealedFrom (u : Nat) (z : Time) := ∀ i j B C, HonestProposal r i B → HonestProposal r j C →
  u ≤ B.slot → B.slot < C.slot → slotStart r C.slot + 6*r.1.ΔAC ≤ z →
  Goldilocks.Anc (HonestBlocks r) B C

/-- The proved bound, in delays, for the start of the floors after the reset. The reset itself comes
at most `k` slots later (`ResetWithin`). -/
def resetCoeff (ep : EpbsParams) (X : Nat) := 16*ep.k + 16*X + 16*(ep.timeout+X) + 48

/-- What the proofs need of the advertised heal coefficient: `24k + 20T + 36X + 83`. The final route
needs all of it (`final_opening_before_anchor`). -/
theorem healCoeff_ge (ep : EpbsParams) (X : ℕ+) (cap : Capability) :
    24 * ep.k + 20 * ep.timeout + 36 * (X : Nat) + 83 ≤ (epbsContract ep).params.heal cap X := by
  change _ ≤ 40 * ep.k + 28 * ep.timeout + 44 * (X : Nat) + 75
  have := X.pos
  have := ep.two_le_k
  omega

/-- The heal coefficient covers the catch-up and one delay more, so the readers are ready before the
heal point (`ProtocolBlocks.ready_le_heal`). -/
theorem catchUp_lt_healCoeff (ep : EpbsParams) (X : ℕ+) (cap : Capability) :
    (19 : Time) + 1 ≤ ((epbsContract ep).params.heal cap X : Time) := by
  exact_mod_cast (show 19 + 1 ≤ _ by omega).trans (healCoeff_ge ep X cap)

/-- The sign-gap-zero reserve, in delays, fits the advertised heal coefficient even
at the smallest allowed timeout. This does not claim existence of a reset. -/
theorem resetCoeff_fits (ep : EpbsParams) (X : ℕ+) (cap : Capability)
    (h : 3 * ep.fgSlots ≤ ep.timeout) :
    19 + (resetCoeff ep X + 8 * ep.k + 4 * (X : Nat) + 34) + 3 ≤
      (epbsContract ep).params.heal cap X := by
  refine le_trans ?_ (healCoeff_ge ep X cap)
  unfold resetCoeff
  have := ep.two_le_fgSlots
  omega

end Consensus.EpbsGoldilocks

end

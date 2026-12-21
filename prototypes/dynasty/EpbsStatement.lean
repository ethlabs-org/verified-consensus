module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol
public import ConsensusLean.Instances.Goldilocks.DynastyRule.Statement

@[expose] public section

/-! # ePBS with dynasties: the statement

Prototype, stated and not proved. The protocol is the ePBS family with one field changed: its
finality quorums are those of `DynastyRule.quorum`. Everything else is shared: the table, the
regimes and the four facts about the validator set are those of Goldilocks with dynasties, read
from the ePBS node. The payload committee, the available-chain committee and the builders do not
change with a dynasty.

A request counts when a beacon block carries it. A transaction that only a payload carries is in
the read but never changes the set, so one builder cannot change the set or block a change by
withholding; `SetCorrect.read` is therefore an inclusion, not an equality. -/

namespace Consensus.EpbsGoldilocks
noncomputable section
open Goldilocks Goldilocks.DynastyRule Blocks Model

/-- ePBS that counts finality votes with the dynasty tables. -/
def EpbsParams.dynasty (ep : EpbsParams) : EpbsParams := { ep with quorum := DynastyRule.quorum }

/-- Slots of four delays, each led by its proposer; the regimes watch the slot's head committee. -/
def leaders (ep : EpbsParams) : Leaders (epbsFamily ep) where
  grid p := ⟨4 * p.ΔAC, Int.mul_pos (by decide) p.ΔAC_pos⟩
  role _ s := .proposer s
  committee p t := some (.c1 (t / (4 * p.ΔAC)).toNat)

/-- The numbers of `epbsContract` and its two leader patterns. -/
def advert (ep : EpbsParams) : Advert where
  Idx := ℕ+
  idx_nonempty := inferInstance
  params := (epbsContract ep).params
  progress cap X := { gap := X, hold := 1, pattern := if cap = .final then
    ⟨[0, ep.fgSlots, 2 * ep.fgSlots, 3 * ep.fgSlots], by simp⟩ else Pattern.single }

/-- The Goldilocks node inside an ePBS node. -/
def host (ep : EpbsParams) (p : Public) (hn : 1 ≤ p.n) : Host (epbsFamily ep) p where
  P := (clock ep p hn).toParams
  A := epbsAC (clock ep p hn)
  node L := L.node
  now L := L.time

/-- **ePBS with dynasties is correct**: the statement of Goldilocks with dynasties, at the ePBS
node. The bound on the timeout is that of the stock ePBS claim. -/
def DynastyCorrect (ep : EpbsParams) : Prop :=
  3 * ep.fgSlots ≤ ep.timeout →
    DynastyRule.Correct (leaders ep.dynasty) (advert ep) (host ep.dynasty)

/-- **The payload claims survive dynasties.** Inclusion of honest proposals has a regime in its
premises, so it also needs the weighted fault bounds. The other three have none and are the stock
statements at the new rule. -/
def DynastyPayloadClaims (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] : Prop :=
  let e := ep.dynasty
  (∀ (hn : 1 ≤ Fintype.card V) (E : Env V) (rho : Model.Run (epbsFamily e) E),
    rho.ExecutionValid → ¬ rho.HashCollision →
    FaultsBelow (advert e) (host e (pubOf E) hn) rho →
    NoFaultyQuorum (advert e) (host e (pubOf E) hn) rho → ProposalReads e ⟨E, rho⟩) ∧
  ConfirmedFullAncestorsAvailable (V := V) e ∧ NextProposalFullAvailable (V := V) e ∧
  LaterProposalRejectsUnavailableFull (V := V) e ∧ PaymentNonInterference e

/-! ## Checks of the binding -/

/-- The node counts finality with the dynasty tables. -/
theorem host_quorum (ep : EpbsParams) (p : Public) (hn : 1 ≤ p.n) :
    (host ep.dynasty p hn).P.fg.quorum = DynastyRule.quorum (host ep.dynasty p hn).P.fg :=
  (DynastyRule.quorum_rule _ _).symm

/-- The leader patterns are those of the stock contract. -/
theorem advert_progress (ep : EpbsParams) (cap : Capability) (X : ℕ+) :
    (epbsContract ep).progress cap X = .recur ((advert ep).progress cap X) := rfl

/-- The watched committee is the family's participation role. -/
theorem leaders_committee (ep : EpbsParams) (p : Public) (t : Time) :
    (leaders ep).committee p t = (epbsFamily ep p).participationRole t := rfl

/-- The dynasty rule changes no number that the protocol advertises. -/
theorem advert_dynasty (ep : EpbsParams) : advert ep.dynasty = advert ep := rfl

end
end Consensus.EpbsGoldilocks
end

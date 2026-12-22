module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryRun

/-! # The voter's finalized tip after an event, from the locks before it

`voterFinalized_comparable_before`: `voterFinalized_comparable` at cut `j + 1` with the high-lock
lines only up to cut `j`. Shared by the one- and two-slot forms of the finalized tip below a
candidate (`finalized_anc_candidate_before`, `finalized_anc_candidate_before_two`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- `voterFinalized_comparable` at cut `j + 1` with the locks only up to cut `j`: the rows of the
store were released before event `j` (`ResetBound.certRows_before`). -/
theorem voterFinalized_comparable_before (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedFrom r g rh aR u z) {Q : Lock → Nat → Prop}
    (hA : AttSourcedByLock r (resetCut r g) Q rh) {P : Beacon (Fintype.card V)} {x : V}
    {i : Nat} (hi : i ≤ r.2.events.length) (hx : r.2.point.HonestAt x (r.2.cutTime i))
    (hPx : P ∈ (Reads.atCut r x i).node.fg.tree)
    (hPh : rh < ((Reads.atCut r x i).node.fg.σ P.root).h) {y : V} {j : Nat}
    (hj : j + 1 ≤ r.2.events.length) (hy : r.2.point.HonestAt y (r.2.cutTime (j + 1)))
    (hlines : ∀ l n, n ≤ j → Q l n → RootsComparable r l.target.root P.root) :
    Goldilocks.Anc (HonestBlocks r) P (Reads.atCut r y (j + 1)).node.fg.F ∨
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y (j + 1)).node.fg.F P :=
  have hR := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (j + 1))).1
  finalized_comparable_of_sources hv hnc hD.healthy.certsAgree hA hi hx hPx hPh ⟨hj, hy⟩ hR
    (fun _ h => h) (hD.bound.certRows_before hv hj hy hR fun _ h => h) hlines

end Consensus.EpbsGoldilocks

end

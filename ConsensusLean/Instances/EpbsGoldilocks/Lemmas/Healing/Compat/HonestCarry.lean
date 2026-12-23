module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined

/-! # The ballot carry of the proposer's anchor lock

The carry of the cast walk-through: every horizon-honest ballot of the cast's previous slot extends
the target of the proposer's anchor lock `L`. It splits into the beacon-level carry `BallotAbove r
L.target.root c` (from `highCarry_of_drained` for a high fast lock, D1's seed for a non-high fast
one, SC's `ballotAbove_of_slow` for a slow one) and, for a FULL or EMPTY target, the status carry
(Refined's `statusCarry_all` conclusion). A PENDING target needs only the beacon carry
(`runExtends_pending_of_anc`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The honest ballot carry of a lock**: every horizon-honest slot-`s` ballot emitted by `z` is
above `L`'s root (`hBA`), and, for a FULL or EMPTY target, the status carry of a family `Q` holding
`L` (`statusCarry_all`'s conclusion, `hCarryAll`) applies. Then every such ballot extends
`L.target`. -/
theorem honestCarry_of_lock (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {z : Time} {s : Nat} {L : Lock} (hLs : L.slot < s)
    (hBA : ∀ c j, EmittedAt r c j → c.slot = s →
      r.2.point.HonestAt (r.2.key c.signer) r.2.horizon → BallotAbove r L.target.root c)
    (hjz : ∀ c j, EmittedAt r c j → c.slot = s → r.2.cutTime (j + 1) ≤ z)
    (hRefined : L.target.status ≠ .pending → ∃ (Q : Lock → Nat → Prop) (n : Nat), Q L n ∧
      ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j →
        r.2.cutTime (j + 1) ≤ z → L.slot < c.slot →
        BallotAbove r L.target.root c → RunExtends r L.target c.target) :
    ∀ c j, EmittedAt r c j → c.slot = s →
      r.2.point.HonestAt (r.2.key c.signer) r.2.horizon → RunExtends r L.target c.target := by
  intro c j hc hcs hch
  have hab := hBA c j hc hcs hch
  refine runExtends_of_ballotAbove hv hnc hab fun hst => ?_
  obtain ⟨Q, n, hQ, hall⟩ := hRefined hst
  exact hall L n hQ hst c j hc (hjz c j hc hcs) (hcs ▸ hLs) hab

/-- **The honest ballot carry of a slow lock**, in the exact conclusion forms of SC's suppliers:
`hBA` is `ballotAbove_of_slow`'s conclusion (every later emitted ballot by `z` is above `L`'s
root) and `hExact`, needed only for a FULL or EMPTY target, is `slowStatus_of_not_high`'s (non-high
`L`) or Refined's `statusCarry_all` conclusion for a high family holding `L`. -/
theorem honestCarry_of_slow (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {z : Time} {s : Nat} {L : Lock} (hLs : L.slot < s)
    (hBA : ∀ b j, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z → L.slot < b.slot →
      BallotAbove r L.target.root b)
    (hExact : L.target.status ≠ .pending → ∀ b j, EmittedAt r b j →
      r.2.cutTime (j + 1) ≤ z → L.slot < b.slot → RunExtends r L.target b.target)
    (hjz : ∀ c j, EmittedAt r c j → c.slot = s → r.2.cutTime (j + 1) ≤ z) :
    ∀ c j, EmittedAt r c j → c.slot = s →
      r.2.point.HonestAt (r.2.key c.signer) r.2.horizon → RunExtends r L.target c.target :=
  fun c j hc hcs _ => runExtends_of_ballotAbove hv hnc (hBA c j hc (hjz c j hc hcs) (hcs ▸ hLs))
    (fun hst => hExact hst c j hc (hjz c j hc hcs) (hcs ▸ hLs))

end Consensus.EpbsGoldilocks

end

module
public import ConsensusLeanTest.Layers.Steps.Generic.Model
public import ConsensusLean.Spec.Dynamic.Set

@[expose] public section

/-! # A validator set that changes

For protocols whose set of validators changes. Nothing in `Problem`, `Correct` and `Model` changes
for them, and a reader of a fixed set need not read this file. The guarantees are the same. Two of
their arguments differ: when a run is healthy, and what convicts. Both measure validators by their
weight in the sets that the protocol really counts with, which it shows by a `SetView`. -/

namespace Consensus.Layers.Steps.Model

open Consensus.Model

variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V} {Idx : Type}

/-- How a protocol shows its validator sets. A `Step` is what it counts votes for, such as a
block. -/
structure SetView (F : ProtocolFamily O) (pub : Public) where
  Step : Type
  /-- The weights that decide a step. A quorum is needed in each of them. -/
  sets : Step → List (Weight (Fin pub.n))
  /-- The node has accepted the step. -/
  taken : (F pub).State → Step → Prop
  /-- The node's final ledger rests on a quorum in this step. -/
  final : (F pub).State → Step → Prop

variable (W : SetView F (pubOf E)) (rho : Run F E)

/-- The weight of the validators `A`. -/
def weigh (w : Weight (Fin (Fintype.card V))) (A : Finset V) : Nat :=
  mass (fun v => w (rho.key.symm v)) A

/-- `v` is the first honest node to take the step, at event `i`. -/
def First (v : V) (i : Nat) (s : W.Step) : Prop :=
  let took (u : V) (j : Nat) := j ≤ rho.events.length ∧ rho.point.HonestAt u (rho.cutTime j) ∧
    W.taken (rho.stateBefore j u).st s
  took v (i + 1) ∧ ∀ u, ∀ j ≤ i, ¬ took u j

/-- **Healthy from `g` on**: as for a fixed set, but the faulty have less than the given fraction
of the weight in each set, at the time when the first honest node takes a step that this set
decides. -/
def HealthyChanging (D : Draw F Idx) (n : HealthyNumbers) (g : Int) : Prop :=
  rho.log.PSync rho.point g ∧
    ((∀ v i s, First W rho v i s → ∀ w ∈ W.sets s, 0 < weigh rho w Finset.univ ∧
        (weigh rho w (rho.faultyAt (rho.cutTime (i + 1))) : ℚ) <
          n.faulty * weigh rho w Finset.univ) ∧
      ∀ v t, max g 0 ≤ t → t ≤ rho.horizon → rho.point.HonestAt v t → E.awake v t = true) ∧
    rho.log.SlowWithin rho.point (n.slow * E.ΔAC) g ∧ D.healthy g (drawn rho)

/-- **What convicts**: `α` of the weight of one set that helped to decide a step on each side of the
conflict. -/
def ConvictChanging (α : ℚ) (u : V) (i : Nat) (v : V) (j : Nat) : Prop :=
  (∃ s s' w, W.final (rho.stateBefore i u).st s ∧ W.final (rho.stateBefore j v).st s' ∧
    ¬ W.final (rho.stateBefore j v).st s ∧ ¬ W.final (rho.stateBefore i u).st s' ∧
    w ∈ W.sets s ∧ w ∈ W.sets s' ∧ 0 < weigh rho w Finset.univ ∧ ∃ A : Finset V,
      (∀ x ∈ A, rho.Slashable (rho.ViewIdx u i ∪ rho.ViewIdx v j) x) ∧
        α * weigh rho w Finset.univ ≤ (weigh rho w A : ℚ)) ∨ rho.HashCollision

/-- **The final ledger of a protocol with a changing set.** That requests to change the set take
effect is a guarantee of its own, not stated here (`RequestsRun` in `Spec/Dynamic`). -/
structure FinalChanging (D : Draw F Idx) (p : Pace Idx) (n : HealthyNumbers)
    (convicted : ℚ) (c : Nat) : Prop where
  neverBack : (system F E c).Always .final (NeverBack fun rho => ConvictChanging W rho convicted)
  live : (system F E c).Promises .final
    (LiveAgain (fun rho g => HealthyChanging W rho D n g) (lucky D c) p)

end Consensus.Layers.Steps.Model
end

module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.Events
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.Committee

@[expose] public section

/-! # Goldilocks AC: a slot committee over an AC trace

The committee facts that the committee-native AC steps take, for a slot dictionary
`K : CommitteeDict sp.n` of an AC trace with honest set `H`:

* **P**: the votes in the pools of honest nodes, and in the states at which an honest
  node runs the optimistic check, are signed by members of their slot's committee.
* **CS** (`FaultBoundK`): among the members of the slot-`s` committee, fewer are faulty than are
  honest, awake and joined at `t`.

Under growing faults (a time-indexed honest set `H`), `CommitteePAt` reads P for the nodes honest at
each time `t`, at the cuts through `t`: on the prefix of the run through `t`, with honest set `H t`,
it is P.

Thresholds stay in `sp.committeeSize`; a caller binds `K` to it by `(K.committee s).ncard =
sp.committeeSize`. At `K = CommitteeDict.full sp.n` with `sp.committeeSize = sp.n`, P holds for
every validator and CS is `FaultBound tr H t`. -/

namespace Consensus.Goldilocks.AC

variable {FGP : Type} {sp : ACParams}

/-- **CS** at the slot-`s` committee, with the faults charged at `t`. -/
def FaultBoundK (K : CommitteeDict sp.n) (s : Nat) (tr : GTrace sp FGP)
    (H : Set (Fin sp.n)) (t : Time) : Prop :=
  (K.committee s ∩ Hᶜ).ncard <
    (K.committee s ∩ {y | y ∈ H ∧ tr.awake y t ∧ JoinedAt tr y t}).ncard

/-- **P under growing faults**: a node honest at `t` holds only committee signatures in its pools
before every cut whose earlier cuts are at times `≤ t`, and at every optimistic check of a cut at
which it is honest. -/
def CommitteePAt (K : CommitteeDict sp.n) (tr : GTrace sp FGP) (H : Time → Set (Fin sp.n)) :
    Prop :=
  (∀ t, ∀ y ∈ H t, ∀ i, (∀ k < i, tr.time k ≤ t) → ∀ s : Nat, ∀ v ∈ (tr.state y i).pool s,
    v.val ∈ K.committee s) ∧
  (∀ y i ℓ A, y ∈ H (tr.time i) → OptimisticPoint tr y i ℓ A → ∀ s : Nat, ∀ v ∈ A.pool s,
    v.val ∈ K.committee s)

end Consensus.Goldilocks.AC

end

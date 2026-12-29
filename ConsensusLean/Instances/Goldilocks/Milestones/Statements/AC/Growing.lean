module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.AC.Base
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.CommitteeRun
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.GrowingPremises

@[expose] public section

/-! # Goldilocks milestones ACBase and ACSteps under growing faults (statements)

The statements about the available chain that bind the honest set, for a time-indexed
honest set `H` (antitone), over `Growing.ACLocalRun` / `AC.Growing.ACRun`:

* a node named at a cut is honest at that cut's time; a vote or a lock write is by a node honest
  at its own cut (an event fact, kept after a later compromise); A1.1 reads the proposer at the
  later of its proposal and the vote it is compared with;
* every count is charged at the cut that performs it: the committee bound `FaultBoundK` over the
  validators honest at a vote's cut, `2 f_t < n` at the voter's cut for the optimistic transfer,
  at the update's cut for the next update; the honest voters of the next transfer are those honest
  at the voter's cut that voted in the slot while honest (a vote emitted after its voter's
  compromise is not an honest vote, whatever the voter's honesty at another time);
* the network premise is `SyncACAt`.

The statements without an honest set (the pure AC facts of ACBase) are unchanged and are not
restated.

Statements only: no proofs here. -/

namespace Consensus.Goldilocks.AC.Growing

variable (sp : ACParams)

/-- **F.1 (c), a joined node**, for a node honest at its call. -/
def JoinedAwake : Prop :=
  ∀ (FGP : Type) (H : Time → Set (Fin sp.n)) (U : Set (Blk sp.n FGP))
    (tr : GTrace sp FGP),
    Consensus.Goldilocks.Growing.ACLocalRun (goldilocksAC sp FGP) H U tr →
    ∀ y i ℓ, y ∈ H (tr.time i) → tr.CallAt y i ℓ → joined sp (tr.post i) (tr.time i) →
      (∀ u : Time, max 0 (sp.ts ((sp.slot (tr.time i) : Int) - 1)) ≤ u → u ≤ tr.time i →
        tr.awake y u) ∧
      ∀ j ≤ i, tr.RestartAt y j → tr.time j ≤ sp.ts ((sp.slot (tr.time i) : Int) - 1)

/-- **A0.7, joining**, for a node honest at its call. -/
def JoinedKeepsVotes : Prop :=
  ∀ (FGP : Type) (H : Time → Set (Fin sp.n)) (U : Set (Blk sp.n FGP))
    (tr : GTrace sp FGP),
    Consensus.Goldilocks.Growing.ACLocalRun (goldilocksAC sp FGP) H U tr →
    ∀ y i ℓ, y ∈ H (tr.time i) → tr.CallAt y i ℓ → joined sp (tr.post i) (tr.time i) →
      ∀ j ≤ i, tr.RestartAt y j → ∀ σ, ∀ x ∈ (tr.state y j : ACState sp.n).pool σ,
        (x.slot : Int) < (sp.slot (tr.time i) : Int) - 1

/-- **A0.8, one vote per slot**, for a node honest at the later of its two votes. -/
def OneVotePerSlot : Prop :=
  ∀ (FGP : Type) (H : Time → Set (Fin sp.n)) (U : Set (Blk sp.n FGP))
    (tr : GTrace sp FGP),
    Consensus.Goldilocks.Growing.ACLocalRun (goldilocksAC sp FGP) H U tr →
    ∀ y i j e e', y ∈ H (max (tr.time i) (tr.time j)) →
      VoteAt tr y i e → VoteAt tr y j e' → e.msg.slot = e'.msg.slot → i = j ∧ e = e'

end Consensus.Goldilocks.AC.Growing

namespace Consensus.Goldilocks.Growing

/-- **The AC trace contract gives reachable states**, for a node honest at its call. -/
def LocalRunReachable : Prop :=
  ∀ (P : Params) (FGP : Type) (A : ACInterface P FGP) (H : Time → Set (Fin P.n)) (U : Set A.Blk)
    (tr : ACTrace A), Growing.ACLocalRun A H U tr →
      ∀ y i ℓ, y ∈ H (tr.time i) → tr.CallAt y i ℓ →
        A.ReachableAt y U (tr.post i) ℓ.frame (tr.time i)

end Consensus.Goldilocks.Growing

end

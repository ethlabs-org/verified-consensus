module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.Model
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Certificates

@[expose] public section

/-! # What the proofs use about the FG quorum rule on a run

The rule of `Params.quorum` reads the parent's chain. A run proof that needs more than the laws of
`QuorumRule` takes one of four facts, each about blocks that honest nodes accept or hold:

* `FaultyFail`: the validators faulty at the acceptance of a block are not a quorum for it;
* `HonestPass`: the validators honest until the horizon are a quorum for it;
* `CertsAgree`: the certificates of one height name one block;
* `SameEntry`: chains with one entry have one rule. -/

namespace Consensus.Goldilocks

variable {P : Params} {A : NodeAC P}

/-- `y`, honest at some `t ≤ b` that is not before the cuts below `i`, holds `X` before cut `i`. -/
def RunTrace.HoldsBy (tr : RunTrace A) (H : Time → Set (Fin P.n)) (b : Time)
    (y : Fin P.n) (i : Nat) (X : A.Blk) : Prop :=
  ∃ t, 0 ≤ t ∧ t ≤ b ∧ (∀ k < i, tr.time k ≤ t) ∧ y ∈ H t ∧ X ∈ (tr.state y i).fg.tree

open Classical in
/-- **Sleepy, outage, boot.** When an honest node accepts `X` on the parent `Y`, the validators that
are faulty at that cut are not a quorum for the test of `X`. -/
def FaultyFail (tr : RunTrace A) (H : Time → Set (Fin P.n)) (b : Time) : Prop :=
  ∀ y i X Y, y ∈ H (tr.time i) → tr.time i ≤ b → tr.AcceptAt y i X →
    Y ∈ (tr.state y i).fg.tree → X.parent = some Y.root →
    ¬ P.quorum.On ((tr.state y i).fg.σ Y.root).chain (Finset.univ.filter (· ∉ H (tr.time i)))

open Classical in
/-- **Healthy.** When an honest node accepts `X` on the parent `Y` by `b`, the validators that are
honest until `b` are a quorum for the test of `X`. -/
def HonestPass (tr : RunTrace A) (H : Time → Set (Fin P.n)) (b : Time) : Prop :=
  ∀ y i X Y, y ∈ H (tr.time i) → tr.time i ≤ b → tr.AcceptAt y i X →
    Y ∈ (tr.state y i).fg.tree → X.parent = some Y.root →
    P.quorum.On ((tr.state y i).fg.σ Y.root).chain (Finset.univ.filter (· ∈ H b))

/-- **Healthy and continuation.** On chains that honest nodes hold by `b`, the certificates for one
height name one block: a finality count agrees with a crossing, and two justifications agree. (Two
timeouts may name two blocks: that is not slashable.) -/
structure CertsAgree (tr : RunTrace A) (H : Time → Set (Fin P.n)) (b : Time) : Prop where
  final : ∀ {y i X z k W c B d D j x x' S T}, tr.HoldsBy H b y i X → tr.HoldsBy H b z k W →
    c ++ [B] <+: ((tr.state y i).fg.σ X.root).chain →
    d ++ [D] <+: ((tr.state z k).fg.σ W.root).chain →
    P.fg.FinalizesBy c B j x S → P.fg.LeavesBy d D j x' T → x = x'
  justified : ∀ {y i X z k W c B d D j x x' S T}, tr.HoldsBy H b y i X → tr.HoldsBy H b z k W →
    c ++ [B] <+: ((tr.state y i).fg.σ X.root).chain →
    d ++ [D] <+: ((tr.state z k).fg.σ W.root).chain →
    P.fg.JustifiesBy c B j x S → P.fg.JustifiesBy d D j x' T → x = x'

/-- **One entry, one rule.** Chains that honest nodes hold by `b`, at one height with one entry
block, test their next block by the same quorums. -/
def SameEntry (tr : RunTrace A) (H : Time → Set (Fin P.n)) (b : Time) : Prop :=
  ∀ {y i X z k W}, tr.HoldsBy H b y i X → tr.HoldsBy H b z k W →
    ((tr.state y i).fg.σ X.root).h = ((tr.state z k).fg.σ W.root).h →
    ((tr.state y i).fg.σ X.root).Th = ((tr.state z k).fg.σ W.root).Th →
    ∀ S, P.quorum.On ((tr.state y i).fg.σ X.root).chain S →
      P.quorum.On ((tr.state z k).fg.σ W.root).chain S

end Consensus.Goldilocks

end

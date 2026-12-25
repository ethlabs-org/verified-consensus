module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.Model
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Certificates

@[expose] public section

/-! # What the proofs use about the FG quorum rule on a run

The rule of `Params.quorum` reads the chain up to and including the tested block. A run proof that
needs more than the laws of `QuorumRule` takes one of four facts, each about blocks that honest
nodes accept, propose or hold.
None asks for honesty after a block came into use:

* `FaultyFail`: the validators faulty when an honest node first accepts a block are not a quorum for
  it;
* `HonestPass`: the validators honest when an honest node proposes a block are a quorum for it;
* `CertsAgree`: a finality count names the block of every certificate that leaves its height, and
  two justifications of one height name one block;
* `SameEntry`: chains with one entry have one rule.

`QuorumFacts` bundles the four. -/

namespace Consensus.Goldilocks

variable {P : Params} {A : NodeAC P}

/-- `y`, honest at some `t ≤ b` that is not before the cuts below `i`, holds `X` before cut `i`. -/
def RunTrace.HoldsBy (tr : RunTrace A) (H : Time → Set (Fin P.n)) (b : Time)
    (y : Fin P.n) (i : Nat) (X : A.Blk) : Prop :=
  ∃ t, 0 ≤ t ∧ t ≤ b ∧ (∀ k < i, tr.time k ≤ t) ∧ y ∈ H t ∧ X ∈ (tr.state y i).fg.tree

/-- `y`, honest at cut `k`, accepts `X` there, and no honest node accepted `X` at an earlier cut. -/
def RunTrace.FirstAcceptAt (tr : RunTrace A) (H : Time → Set (Fin P.n)) (y : Fin P.n) (k : Nat)
    (X : A.Blk) : Prop :=
  y ∈ H (tr.time k) ∧ tr.AcceptAt y k X ∧ ∀ m < k, ∀ z ∈ H (tr.time m), ¬ tr.AcceptAt z m X

open Classical in
/-- **Every regime.** When an honest node is the first to accept `X`, on the parent `Y`, the
validators that are faulty at that cut are not a quorum for the test of `X`. Later acceptances of
`X` assume nothing: a node that syncs late accepts old blocks when their signers may have turned
faulty. -/
def FaultyFail (tr : RunTrace A) (H : Time → Set (Fin P.n)) (b : Time) : Prop :=
  ∀ y k X Y, tr.FirstAcceptAt H y k X → tr.time k ≤ b →
    Y ∈ (tr.state y k).fg.tree → X.parent = some Y.root →
    ¬ P.quorum.On (((tr.state y k).fg.σ Y.root).chain ++ [X.fgView])
      (Finset.univ.filter (· ∉ H (tr.time k)))

open Classical in
/-- **Healthy.** When an honest node proposes `X` on the parent `Y` by `b`, the validators then
honest are a quorum for the test of `X`. -/
def HonestPass (tr : RunTrace A) (H : Time → Set (Fin P.n)) (b : Time) : Prop :=
  ∀ y k X Y, y ∈ H (tr.time k) → tr.time k ≤ b → tr.ProposesAt y k X →
    Y ∈ (tr.state y k).fg.tree → X.parent = some Y.root →
    P.quorum.On (((tr.state y k).fg.σ Y.root).chain ++ [X.fgView])
      (Finset.univ.filter (· ∈ H (tr.time k)))

/-- **Healthy; after a hand-over it follows from fewer than a third convicted**
(`ChainConvictedBelowUpTo.certsAgree`). On chains that honest nodes hold by `b`, a finality count
names the block of every certificate that leaves its height, and two justifications of one height
name one block. (A timeout may name another block than a justification or a second timeout: that is
not slashable.) -/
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
block, test their next blocks by the same quorums, whatever those blocks are. -/
def SameEntry (tr : RunTrace A) (H : Time → Set (Fin P.n)) (b : Time) : Prop :=
  ∀ {y i X z k W}, tr.HoldsBy H b y i X → tr.HoldsBy H b z k W →
    ((tr.state y i).fg.σ X.root).h = ((tr.state z k).fg.σ W.root).h →
    ((tr.state y i).fg.σ X.root).Th = ((tr.state z k).fg.σ W.root).Th →
    ∀ S D E, P.quorum.On (((tr.state y i).fg.σ X.root).chain ++ [D]) S →
      P.quorum.On (((tr.state z k).fg.σ W.root).chain ++ [E]) S

/-- **The quorum premise of a healthy run through `b`**: what its proofs use about the rule and the
faulty validators. It counts no validators. A protocol instance derives it from its own bound on the
faults. -/
structure QuorumFacts (tr : RunTrace A) (H : Time → Set (Fin P.n)) (b : Time) : Prop where
  faulty : FaultyFail tr H b
  pass : HonestPass tr H b
  agree : CertsAgree tr H b
  entry : SameEntry tr H b

end Consensus.Goldilocks

end

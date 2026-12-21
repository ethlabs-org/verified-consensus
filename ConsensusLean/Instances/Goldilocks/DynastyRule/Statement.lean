module
public import ConsensusLean.Spec.Correct
public import ConsensusLean.Instances.Goldilocks.DynastyRule.Spec
public import ConsensusLean.Instances.Goldilocks.Spec.Node.State

@[expose] public section

/-! # Correctness of Goldilocks finality with dynasties

The nine-row table of a run, with two changes for the validator set, and four facts about the set
itself. Everything is stated on the Goldilocks node that the protocol runs: its FG store, its
chains, and the tables of `DynastyRule` that its transition counts with. Nothing is reported by
the protocol, and nothing depends on the available chain except its head, so Goldilocks and ePBS
share this text.

What it does not cover:
* Requests change finality votes only. The committees of the available chain and the proposers
  stay as they are.
* Every key starts with weight one; a key has weight zero only after an exit. The healthy regime still counts
  heads over all validators: one that has exited still counts towards the bound on the faulty, and
  must be awake for as long as it is honest.
* Requests are not authenticated and deposits not funded. Anyone can submit a forged large deposit or
  forged exits, honest proposers include them, and honest validators can exit in mass. Once such a table is
  installed the weight bound can fail, and the healthy rows and `effective` then claim nothing.
* Which requests honest proposers include, and when, is the protocol's choice and can affect the
  weight bound.
* If every key exits, no quorum passes any more: finality stops for good, since a new deposit also
  needs a rotation. The healthy rows then claim nothing. The rows without a regime still hold, and
  so do the sleepy and outage rows. -/

namespace Consensus.Goldilocks.DynastyRule
noncomputable section
open Model FG

/-! ## The chains and tables of a node -/

section Node
variable {P : Params} {A : NodeAC P}

/-- The chain of the accepted block with root `r`, genesis excluded. -/
def chainOf (st : NodeState A) (r : Nat) : List (FGBlock P.n) := (st.fg.σ r).chain

/-- The finalized chain. -/
def finalChain (st : NodeState A) : List (FGBlock P.n) := chainOf st st.fg.F.root

/-- The chain of the head that the available chain gives the node at time `t`. -/
def headChain (st : NodeState A) (t : Time) : List (FGBlock P.n) :=
  chainOf st (A.head st.ac st.fg.toFrame t).root

/-- The store accepted a block whose chain is `c`. -/
def Accepted (st : NodeState A) (c : List (FGBlock P.n)) : Prop :=
  ∃ B, st.fg.blocks B.root = some B ∧ B.parent.isSome ∧ chainOf st B.root = c

variable (P) in
/-- The two tables that test the child of a chain: none if the chain is refused. -/
def tables (c : List (FGBlock P.n)) : List Capture :=
  ((run P.fg c).map fun s => s.2.installed).getD []

variable (P) in
/-- The child `b` of `c` contains a passing test: the signers that the transition counts for a
pending finality pair, for the target or for progress are a quorum. -/
def PassingTest (c : List (FGBlock P.n)) (b : FGBlock P.n) : Prop :=
  ∃ σ T, run P.fg c = some (σ, T) ∧
    let μ := b.atts.foldl ChainState.processAtt { σ with s := b.slot }
    ((∃ p ∈ μ.pending, T.Passes (μ.fin p.1)) ∨ T.Passes μ.target ∨ T.Passes μ.prog)

end Node

/-- Where the state of a protocol holds its Goldilocks node, and the node's clock. This is not a
report that a claim may choose: each protocol has one host, defined by naming the fields of its
state, and its headline is stated at that host. -/
structure Host {O : OutputSchema} (F : ProtocolFamily O) (pub : Public) where
  P : Params
  A : NodeAC P
  node : (F pub).State → NodeState A
  now : (F pub).State → Time

section Run
variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V} (L : Leaders F) (K : Advert) (N : Host F (pubOf E)) (rho : Run F E)

/-- The node of `v` before event `i`. -/
def nodeAt (v : V) (i : Nat) : NodeState N.A := N.node (rho.stateBefore i v).st

/-- `v` is honest at cut `i`. -/
def HonestCut (v : V) (i : Nat) : Prop :=
  i ≤ rho.events.length ∧ rho.point.HonestAt v (rho.cutTime i)

/-- The head chain of `v` at cut `i`. -/
def headAt (v : V) (i : Nat) : List (FGBlock N.P.n) :=
  headChain (nodeAt N rho v i) (N.now (rho.stateBefore i v).st)

/-- The weight of the validators `X` in a table. -/
def weightIn (C : Capture) (X : Finset V) : Nat :=
  mass (Valset.pull rho.key (C.weights (Fintype.card V))) X

/-! ## The regimes and accountability -/

/-- Healthy: in both tables of every chain that an honest node tested a block on, or has as its
head, the faulty (counted at the horizon) weigh less than `β`, and somebody has weight. -/
def FaultsBelow : Prop :=
  ∀ v i, HonestCut rho v i → ∀ c,
    (c = headAt N rho v i ∨ ∃ b, Accepted (nodeAt N rho v i) (c ++ [b])) →
    ∀ C ∈ tables N.P c, 0 < weightIn rho C Finset.univ ∧
      (weightIn rho C (rho.faultyAt rho.horizon) : ℚ) < K.params.β * weightIn rho C Finset.univ

/-- Sleepy and outage: whenever an honest node accepts a block, the faulty (counted with the
regime's look-ahead) are short of two thirds in one of the two tables that test it. A table
without weight passes nobody. -/
def NoFaultyQuorum : Prop :=
  ∀ v i, HonestCut rho v (i + 1) → ∀ c b, Accepted (nodeAt N rho v (i + 1)) (c ++ [b]) →
    ¬ Accepted (nodeAt N rho v i) (c ++ [b]) →
    ∃ C ∈ tables N.P c, weightIn rho C Finset.univ = 0 ∨
      3 * weightIn rho C (rho.faultyAt (rho.point.lookAhead (delays rho K.params.ahead)
        (rho.cutTime (i + 1)))) < 2 * weightIn rho C Finset.univ

/-- Two honest final reads agree, or one table tested a passing block on each chain past their
fork, and the evidence in the two readers' own views convicts `α` of that table's weight. A table
is the same if its number, capture block and requests are. -/
def WeightAccountable (g : O.Id) : Prop :=
  ∀ u i v j, HonestCut rho u i → HonestCut rho v j →
    Consensus.Compatible (rho.readIdx g u i) (rho.readIdx g v j) ∨
    let c := finalChain (nodeAt N rho u i)
    let d := finalChain (nodeAt N rho v j)
    ∃ C c₁ b c₂ d₁ e d₂, c = c₁ ++ b :: c₂ ∧ d = d₁ ++ e :: d₂ ∧
      ¬ c₁ ++ [b] <+: d ∧ ¬ d₁ ++ [e] <+: c ∧
      C ∈ tables N.P c₁ ∧ C ∈ tables N.P d₁ ∧ PassingTest N.P c₁ b ∧ PassingTest N.P d₁ e ∧
      0 < weightIn rho C Finset.univ ∧ K.params.α * (weightIn rho C Finset.univ : ℚ) ≤
        weightIn rho C (convicted rho.Slashable (rho.ViewIdx u i ∪ rho.ViewIdx v j))

/-! ## The validator set -/

/-- The deadline after `t`: three handoffs of four final latencies each, and catch-up. -/
def takesEffect (i : K.Idx) (t : Time) : Time :=
  t + delays rho (3 * (4 * (K.params.latency .final i + 1))) + delays rho K.params.catchUp

/-- What is true of a changing validator set on one run. -/
structure SetCorrect : Prop where
  /-- An honest proposer makes up no request: its block carries only what its own inbox gave it from
  time zero to the block's slot.
  The proposer is excused only if its key was already compromised when the block was held; from
  then on the key can sign blocks for past slots. -/
  included : (∀ v i, HonestCut rho v i → ∀ B, (nodeAt N rho v i).fg.blocks B.root = some B →
    B.parent.isSome → ∀ k, k.val = B.proposer.val → rho.point.HonestAt (rho.key k) (rho.cutTime i) →
      ∀ x ∈ Blocks.decodeTxs B.input, ∃ s, 0 ≤ s ∧ s ≤ N.P.slotTime B.slot ∧
        x ∈ rho.inbox (rho.key k) s) ∨
    rho.HashCollision
  /-- The final read contains every request of the finalized chain. -/
  read : ∀ g, O.output .final = some g → (∀ v i, HonestCut rho v i →
    ∀ x ∈ requests (finalChain (nodeAt N rho v i)), x ∈ rho.readIdx g v i) ∨ rho.HashCollision
  /-- Every request submitted to an honest awake node is on the finalized chain of every ready node
  by the final deadline. -/
  requested : ∀ i gst, Healthy L K rho gst → FaultsBelow K N rho →
    LedOn L K rho .final i (readyFrom K rho gst) rho.horizon →
    (∀ x t t', rho.point.SubmittedToSome x t →
      (Valset.Request.decode (Fintype.card V) x).isSome →
      max t (healFrom K rho .final i gst) + E.ΔAC + delays rho (K.params.latency .final i) ≤ t' →
      t' ≤ rho.horizon → ∀ v, rho.point.Ready (delays rho K.params.catchUp) v t' →
        x ∈ requests (finalChain (nodeAt N rho v ((reads rho).endCut t')))) ∨ rho.HashCollision
  /-- **Every request takes effect by its deadline.** Once an honest node has a chain finalized,
  both tables of every ready node's head apply all its requests, in the chain's order and before
  any other, from the deadline on. -/
  effective : ∀ i gst, Healthy L K rho gst → FaultsBelow K N rho →
    LedOn L K rho .final i (readyFrom K rho gst) rho.horizon →
    (∀ u k v j, HonestCut rho u k → j ≤ rho.events.length →
      rho.point.Ready (delays rho K.params.catchUp) v (rho.cutTime j) →
      takesEffect K rho i (max (rho.cutTime k) (healFrom K rho .final i gst)) ≤ rho.cutTime j →
      tables N.P (headAt N rho v j) ≠ [] ∧ ∀ C ∈ tables N.P (headAt N rho v j),
        requests (finalChain (nodeAt N rho u k)) <+: C.requests) ∨ rho.HashCollision

/-- A request of the kind `P` takes effect on this run: the run is healthy and within the weight
bound, `x` has a fresh number and is finalized after the requests `pre`, and at some cut past its
deadline both tables of a ready node apply `pre`, then `x`, and give its owner the weight that these
requests give. -/
def TakesEffect (P : Valset.RequestKind → Prop) : Prop :=
  ∃ i gst u k v j pre x post o, Healthy L K rho gst ∧ FaultsBelow K N rho ∧
    LedOn L K rho .final i (readyFrom K rho gst) rho.horizon ∧ HonestCut rho u k ∧
    requests (finalChain (nodeAt N rho u k)) = pre ++ x :: post ∧
    Valset.Request.decode (Fintype.card V) x = some o ∧ P o.kind ∧
    (∀ y ∈ pre, ∀ p, Valset.Request.decode (Fintype.card V) y = some p →
      (p.owner, p.nonce) ≠ (o.owner, o.nonce)) ∧
    0 < Valset.weightsOf (Fintype.card V) pre o.owner ∧
    j ≤ rho.events.length ∧ rho.point.Ready (delays rho K.params.catchUp) v (rho.cutTime j) ∧
    takesEffect K rho i (max (rho.cutTime k) (healFrom K rho .final i gst)) ≤ rho.cutTime j ∧
    tables N.P (headAt N rho v j) ≠ [] ∧ ∀ C ∈ tables N.P (headAt N rho v j),
      pre ++ [x] <+: C.requests ∧ C.weights (Fintype.card V) o.owner =
        Valset.weightsOf (Fintype.card V) (pre ++ [x]) o.owner

/-- Changed tables are used by time `t`: an honest node holds a block that was tested with tables
whose weights are not those of genesis. -/
def TablesUsed (t : Time) : Prop :=
  ∃ v i c b, HonestCut rho v i ∧ rho.cutTime i ≤ t ∧ Accepted (nodeAt N rho v i) (c ++ [b]) ∧ tables N.P c ≠ [] ∧
    ∀ C ∈ tables N.P c, C.weights (Fintype.card V) ≠ Valset.genesis (Fintype.card V)

/-- The final read is exactly the finalized chain's requests, each once. This is the Goldilocks
form of `SetCorrect.read`; an ePBS read also holds the transactions of released payloads. -/
def ExactRead (g : O.Id) : Prop :=
  ∀ v i, HonestCut rho v i →
    rho.readIdx g v i = (requests (finalChain (nodeAt N rho v i))).eraseDups

end Run

/-- The regimes of a fixed validator set, with the weight bounds. -/
def weighted {O : OutputSchema} {F : ProtocolFamily O} (L : Leaders F) (K : Advert)
    (N : ∀ pub : Public, 1 ≤ pub.n → Host F pub) : Regimes F where
  healthy {V} _ _ {E} rho g := Healthy L K rho g ∧
    ∀ hn : 1 ≤ Fintype.card V, FaultsBelow K (N (pubOf E) hn) rho
  sleepy {V} _ _ {E} rho := Sleepy L K rho ∧
    ∀ hn : 1 ≤ Fintype.card V, NoFaultyQuorum K (N (pubOf E) hn) rho
  outage {V} _ _ {E} rho T b₀ b₁ := Outage L K rho T b₀ b₁ ∧
    ∀ hn : 1 ≤ Fintype.card V, NoFaultyQuorum K (N (pubOf E) hn) rho

/-- Changes really happen, on clean runs: a fresh positive deposit and a fresh exit take effect, and
the sleepy and outage regimes occur on runs that use changed tables, in the outage before its
stable output is read. -/
structure ChangesOccur {O : OutputSchema} {F : ProtocolFamily O} (L : Leaders F) (K : Advert)
    (N : ∀ pub : Public, 1 ≤ pub.n → Host F pub) (V : Type) [Fintype V] [DecidableEq V]
    (hn : 1 ≤ Fintype.card V) : Prop where
  deposit : ∃ (E : Env V) (rho : Run F E), rho.ExecutionValid ∧ ¬ rho.HashCollision ∧
    TakesEffect L K (N (pubOf E) hn) rho fun k => ∃ a, 0 < a ∧ k = .deposit a
  exit : ∃ (E : Env V) (rho : Run F E), rho.ExecutionValid ∧ ¬ rho.HashCollision ∧
    TakesEffect L K (N (pubOf E) hn) rho (· = .exit)
  sleepy : ∃ (E : Env V) (rho : Run F E), rho.ExecutionValid ∧ ¬ rho.HashCollision ∧
    (weighted L K N).sleepy rho ∧ TablesUsed (N (pubOf E) hn) rho rho.horizon
  outage : ∃ (E : Env V) (rho : Run F E) (T b₀ b₁ : Time), rho.ExecutionValid ∧
    ¬ rho.HashCollision ∧ (weighted L K N).outage rho T b₀ b₁ ∧
      TablesUsed (N (pubOf E) hn) rho T

/-- **Correct with dynasties**, for a protocol that hosts a Goldilocks node at `N`: it counts
finality with `DynastyRule.quorum`; every valid run has the property table at the weighted regimes,
with weighted accountability, and a correct validator set; the weighted regimes occur, and changes
do too. -/
def Correct {O : OutputSchema} {F : ProtocolFamily O} (L : Leaders F) (K : Advert)
    (N : ∀ pub : Public, 1 ≤ pub.n → Host F pub) : Prop :=
  K.params.Admissible ∧ K.params.OptimalFaultTolerance ∧ (O.output .final).isSome ∧
  (∀ pub hn, (N pub hn).P.n = pub.n ∧ (N pub hn).P.fg.quorum = quorum (N pub hn).P.fg) ∧
  ∀ (V : Type) [Fintype V] [DecidableEq V] (hn : 1 ≤ Fintype.card V),
    (∀ (E : Env V) (rho : Run F E), rho.ExecutionValid →
      RunTable L K rho ((weighted L K N).healthy rho) ((weighted L K N).sleepy rho)
        ((weighted L K N).outage rho) (WeightAccountable K (N (pubOf E) hn) rho) ∧
      SetCorrect L K (N (pubOf E) hn) rho) ∧
    (K.params.Room (Fintype.card V) → Occurs L K (weighted L K N) V ∧ ChangesOccur L K N V hn)

end
end Consensus.Goldilocks.DynastyRule
end

module
public import ConsensusLean.Spec.Occurs
public import ConsensusLean.Instances.Goldilocks.TableRule.Spec
public import ConsensusLean.Instances.Goldilocks.Spec.Node.State

@[expose] public section

/-! # Correct while the validator set changes

The property table of a run, with weights in its regimes and in its accountability row, and four
facts about the set.
The text is one for every `Mechanism`: the outcome is that every request takes effect, in order, by
a public deadline; how and how fast is the mechanism's. Everything is stated on the
Goldilocks node that the protocol runs: its FG store, its chains, and the tables that its
transition counts with. Goldilocks and ePBS share it.

What it covers and what it does not:
* **Mechanisms.** Finality needs two thirds of every table, and a table applies the requests in
  chain order. One or several tables, at once or a few requests at a time, all fit. Splitting one
  large deposit over time, or letting exits overtake deposits, does not. (With a third of faults
  tolerated, no fraction other than two thirds is both live and safe.)
* **The faults of a table.** The healthy rows need less than `β` of faults in every table in use, so
  they depend on the mechanism: a table that applies only some requests exposes the weights after
  those requests. Of five equal deposits, one by a faulty key, a gradual mechanism passes through a
  table in which the faulty key alone has deposited. An additional table adds a requirement even if
  it changes no quorum. Forged or adversarially ordered requests can break the bound too; the
  healthy rows and `effective` then claim nothing.
* **The host.** `Correct` takes the place of the node in the protocol's state as an argument, and at
  an invented node it does not show that the protocol changes its validator set. Headlines are at
  `goldilocksHost` and `epbsHost`, with their named leaders, adverts and deadlines.
* Requests change finality votes only. The committees of the available chain and the proposers
  stay as they are.
* **When a table stops counting.** The faulty are charged to a table only at the moments when an
  honest node is the first to accept a block that the table tests. Once a node has finalized a block
  whose tables all apply an exit, it refuses every block that a table without that exit tests
  (`tables_after_final`). So once every honest node has finalized such a block, an exited
  validator that turns faulty costs nothing.
* **The limit that remains.** A node that was offline, and has itself finalized nothing later, can
  be shown an old fork that is signed by validators which have exited and turned faulty since. It
  accepts that fork and may finalize it, against what everyone else finalized. The same holds for a
  node that is only slower than the others, until it has finalized that block too. This is a
  property of the protocol. On such a run the old tables are charged again, and the healthy rows
  claim nothing; the conflict still convicts a third of the weight of a table. A harmless block
  has the same effect: any new block on an old chain charges the old tables, if a node that is
  behind is the first honest node to accept it. Starting from a recent finalized checkpoint avoids
  both (`TableRule/Checkpoint`). A fixed set does not have this limit: all its validators count
  until the end of the run.
* **Exited validators and the available chain.** They must stay awake while honest, and they count
  in any committee that selects them. A committee is charged with the faults at the end of the run.
  A setup that uses all validators as its committee so needs fewer than half of everyone faulty by
  then, exited ones included. The sleepy and outage cases count all validators, as for a fixed set.
* Every key starts with weight one; a key has weight zero only after an exit.
* Requests are not authenticated and deposits not funded. Anyone can submit a forged large deposit
  or forged exits, honest proposers include them, and honest validators can exit in mass. Forged
  requests also lengthen the queue, and so the deadline of a mechanism that has a queue.
* Which requests honest proposers include, and when, is the protocol's choice.
* If every key exits, a table without weight blocks every test that uses it. For dynasties, once it
  is installed it prevents every further rotation on that chain, so finality stops for good there.
  The rows without a regime still hold, and so do the sleepy and outage rows. -/

namespace Consensus.Goldilocks.TableRule
noncomputable section
open Model FG

/-! ## The chains of a node -/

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

/-- The child `b` of `c` contains a passing test: the signers that the transition counts for a
pending finality pair, for the target or for progress are a quorum. -/
def PassingTest (M : Mechanism) (P : Params) (c : List (FGBlock P.n)) (b : FGBlock P.n) : Prop :=
  ∃ s, M.run P.fg c = some s ∧
    let μ := b.atts.foldl ChainState.processAtt { s.1 with s := b.slot }
    ((∃ p ∈ μ.pending, Passes (M.tables P.fg c) (μ.fin p.1)) ∨ Passes (M.tables P.fg c) μ.target ∨
      Passes (M.tables P.fg c) μ.prog)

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
  {E : Env V} (L : Leaders F) (K : Advert) (M : Mechanism) (D : K.Idx → Nat → Nat)
  (N : Host F (pubOf E)) (rho : Run F E)

/-- The node of `v` before event `i`. -/
def nodeAt (v : V) (i : Nat) : NodeState N.A := N.node (rho.stateBefore i v).st

/-- `v` is honest at cut `i`. -/
def HonestCut (v : V) (i : Nat) : Prop :=
  i ≤ rho.events.length ∧ rho.point.HonestAt v (rho.cutTime i)

/-- The head chain of `v` at cut `i`. -/
def headAt (v : V) (i : Nat) : List (FGBlock N.P.n) :=
  headChain (nodeAt N rho v i) (N.now (rho.stateBefore i v).st)

/-- The tables that test the child of the chain `c`. -/
def tablesOf (c : List (FGBlock N.P.n)) : List (List Tx) := M.tables N.P.fg c

/-- The weight of the validators `X` in a table. -/
def weightIn (H : List Tx) (X : Finset V) : Nat :=
  mass (Valset.pull rho.key (Valset.weightsOf (Fintype.card V) H)) X

/-! ## The regimes and accountability -/

/-- Healthy from GST `g`, apart from finality: synchrony from `g`; every honest validator awake
from `g` on, one that has exited included; slow messages delivered within `slowDelay` message
delays; and fewer than `βK` of every nonempty committee compromised by the horizon. This is
`Healthy` without its bound on the number of faulty validators; `FaultsBelow` bounds the weight of
those that are faulty while their tables are in use. -/
def HealthyService (g : Time) : Prop :=
  rho.log.PSync rho.point g ∧
    (∀ v t, max g 0 ≤ t → t ≤ rho.horizon → rho.point.HonestAt v t → E.awake v t = true) ∧
    rho.log.SlowWithin rho.point (delays rho K.params.slowDelay) g ∧
    rho.point.CommitteeHealthyOn (committee L rho) K.params.βK (max g 0) rho.horizon

/-- At event `i` the honest node `v` accepts a block with the chain `c ++ [b]`, and no honest node
had accepted it before. -/
def FirstAccepts (v : V) (i : Nat) (c : List (FGBlock N.P.n)) (b : FGBlock N.P.n) : Prop :=
  HonestCut rho v (i + 1) ∧ Accepted (nodeAt N rho v (i + 1)) (c ++ [b]) ∧
    ∀ u k, k ≤ i → HonestCut rho u k → ¬ Accepted (nodeAt N rho u k) (c ++ [b])

/-- Healthy, for finality: whenever a block is first accepted by an honest node, the validators
faulty at that moment weigh less than `β` in every table that tests it, and somebody has weight. A
table is charged at no other moment: not when a node that was offline accepts the same block later,
and not after the last block that it tests. -/
def FaultsBelow : Prop :=
  ∀ v i c b, FirstAccepts N rho v i c b → ∀ H ∈ tablesOf M N c, 0 < weightIn rho H Finset.univ ∧
    (weightIn rho H (rho.faultyAt (rho.cutTime (i + 1))) : ℚ) <
      K.params.β * weightIn rho H Finset.univ

/-- Sleepy and outage: whenever a block is first accepted by an honest node, the validators faulty
at that moment are short of two thirds in one of the tables that test it. A table without weight
passes nobody. -/
def NoFaultyQuorum : Prop :=
  ∀ v i c b, FirstAccepts N rho v i c b →
    tablesOf M N c = [] ∨ ∃ H ∈ tablesOf M N c, weightIn rho H Finset.univ = 0 ∨
      3 * weightIn rho H (rho.faultyAt (rho.cutTime (i + 1))) < 2 * weightIn rho H Finset.univ

/-- Two honest final reads agree, or each chain has, past their fork, a block with a passing test
and a table of that test, the two related by `R`, and the evidence in the two readers' own views
convicts `α` of the weight of both. The evidence depends on the pair of readers, and who is
convicted need not have signed in the two tests. -/
def AccountableIn (R : List Tx → List Tx → Prop) (g : O.Id) : Prop :=
  ∀ u i v j, HonestCut rho u i → HonestCut rho v j →
    Consensus.Compatible (rho.readIdx g u i) (rho.readIdx g v j) ∨
    let c := finalChain (nodeAt N rho u i)
    let d := finalChain (nodeAt N rho v j)
    let X := convicted rho.Slashable (rho.ViewIdx u i ∪ rho.ViewIdx v j)
    ∃ H H' c₁ b c₂ d₁ e d₂, R H H' ∧ c = c₁ ++ b :: c₂ ∧ d = d₁ ++ e :: d₂ ∧
      ¬ c₁ ++ [b] <+: d ∧ ¬ d₁ ++ [e] <+: c ∧ PassingTest M N.P c₁ b ∧ PassingTest M N.P d₁ e ∧
      H ∈ tablesOf M N c₁ ∧ H' ∈ tablesOf M N d₁ ∧
      0 < weightIn rho H Finset.univ ∧ 0 < weightIn rho H' Finset.univ ∧
      K.params.α * (weightIn rho H Finset.univ : ℚ) ≤ weightIn rho H X ∧
      K.params.α * (weightIn rho H' Finset.univ : ℚ) ≤ weightIn rho H' X

/-- Conflicting final reads convict `α` of the weight of a table on each side. -/
def WeightAccountable (g : O.Id) : Prop := AccountableIn K M N rho (fun _ _ => True) g

/-- The same with one table for both sides. Not every mechanism has this. -/
def SharedAccountable (g : O.Id) : Prop := AccountableIn K M N rho Eq g

/-! ## The validator set -/

/-- How many requests of its finalized chain the slowest table of `u`'s head still leaves out. -/
def waiting (u : V) (k : Nat) : Nat :=
  ((tablesOf M N (headAt N rho u k)).map fun H =>
    (requests (finalChain (nodeAt N rho u k))).length - H.length).foldr max 0

/-- The deadline for what `u` has finalized at cut `k`: `D i m` delays if `m` requests wait, counted
from the heal point at the earliest, and catch-up. -/
def takesEffect (i : K.Idx) (gst : Time) (u : V) (k : Nat) : Time :=
  max (rho.cutTime k) (healFrom K rho .final i gst) + delays rho (D i (waiting M N rho u k)) +
    delays rho K.params.catchUp

/-- What is true of the requests on every run. -/
structure RequestsKept : Prop where
  /-- An honest proposer makes up no request: its block carries only what its own inbox gave it from
  time zero to the block's slot.
  The proposer is excused only if its key was already compromised when the block was held; from
  then on the key can sign blocks for past slots. -/
  included : (∀ v i, HonestCut rho v i → ∀ B, (nodeAt N rho v i).fg.blocks B.root = some B →
    B.parent.isSome → ∀ k, k.val = B.proposer.val → rho.point.HonestAt (rho.key k) (rho.cutTime i) →
      ∀ x ∈ Blocks.decodeTxs B.input, ∃ s, 0 ≤ s ∧ s ≤ N.P.slotTime B.slot ∧
        x ∈ rho.inbox (rho.key k) s) ∨
    rho.Forgery ∨ rho.HashCollision
  /-- The final read contains every transaction of the finalized chain's inputs. -/
  read : ∀ g, O.output .final = some g → (∀ v i, HonestCut rho v i →
    ∀ x ∈ txs (finalChain (nodeAt N rho v i)), x ∈ rho.readIdx g v i) ∨ rho.HashCollision

/-- What is true of a changing validator set on a healthy run. -/
structure SetCorrect : Prop where
  /-- Every request submitted to an honest awake node is on the finalized chain of every ready node
  by the final deadline. -/
  requested : ∀ i gst, HealthyService L K rho gst → FaultsBelow K M N rho →
    LedOn L K rho .final i (readyFrom K rho gst) rho.horizon →
    ∀ x t t', rho.point.SubmittedToSome x t →
      (Valset.Request.decode (Fintype.card V) x).isSome →
      max t (healFrom K rho .final i gst) + E.ΔAC + delays rho (K.params.latency .final i) ≤ t' →
      t' ≤ rho.horizon → ∀ v, rho.point.Ready (delays rho K.params.catchUp) v t' →
        x ∈ requests (finalChain (nodeAt N rho v ((reads rho).endCut t')))
  /-- **Every request takes effect by its deadline.** Once an honest node has a chain finalized,
  every table of every ready node's head applies all its requests, in the chain's order and before
  any other, from the deadline on. -/
  effective : ∀ i gst, HealthyService L K rho gst → FaultsBelow K M N rho →
    LedOn L K rho .final i (readyFrom K rho gst) rho.horizon →
    ∀ u k v j, HonestCut rho u k → j ≤ rho.events.length →
      rho.point.Ready (delays rho K.params.catchUp) v (rho.cutTime j) →
      takesEffect K M D N rho i gst u k ≤ rho.cutTime j →
      tablesOf M N (headAt N rho v j) ≠ [] ∧ ∀ H ∈ tablesOf M N (headAt N rho v j),
        requests (finalChain (nodeAt N rho u k)) <+: H

/-- A request of the kind `P` takes effect on this run: the run is healthy and within the weight
bound, `x` has a fresh number and is finalized after the requests `pre`, and at some cut past its
deadline all tables of a ready node apply `pre`, then `x`, and give its owner the weight that these
requests give. -/
def TakesEffect (P : Valset.RequestKind → Prop) : Prop :=
  ∃ i gst u k v j pre x post o, HealthyService L K rho gst ∧ FaultsBelow K M N rho ∧
    LedOn L K rho .final i (readyFrom K rho gst) rho.horizon ∧ HonestCut rho u k ∧
    requests (finalChain (nodeAt N rho u k)) = pre ++ x :: post ∧
    Valset.Request.decode (Fintype.card V) x = some o ∧ P o.kind ∧
    (∀ y ∈ pre, ∀ p, Valset.Request.decode (Fintype.card V) y = some p →
      (p.owner, p.nonce) ≠ (o.owner, o.nonce)) ∧
    0 < Valset.weightsOf (Fintype.card V) pre o.owner ∧
    j ≤ rho.events.length ∧ rho.point.Ready (delays rho K.params.catchUp) v (rho.cutTime j) ∧
    takesEffect K M D N rho i gst u k ≤ rho.cutTime j ∧
    tablesOf M N (headAt N rho v j) ≠ [] ∧ ∀ H ∈ tablesOf M N (headAt N rho v j),
      pre ++ [x] <+: H ∧ Valset.weightsOf (Fintype.card V) H o.owner =
        Valset.weightsOf (Fintype.card V) (pre ++ [x]) o.owner

/-- Changed tables are used by time `t`: an honest node holds a block that was tested with tables
whose weights are not those of genesis. -/
def TablesUsed (t : Time) : Prop :=
  ∃ v i c b, HonestCut rho v i ∧ rho.cutTime i ≤ t ∧
    Accepted (nodeAt N rho v i) (c ++ [b]) ∧ tablesOf M N c ≠ [] ∧
    ∀ H ∈ tablesOf M N c, Valset.weightsOf (Fintype.card V) H ≠ Valset.genesis (Fintype.card V)

/-- The final read is exactly the finalized chain's transactions, each once. This is the Goldilocks
form of `RequestsKept.read`; an ePBS read also holds the transactions of released payloads. -/
def ExactRead (g : O.Id) : Prop :=
  ∀ v i, HonestCut rho v i →
    rho.readIdx g v i = (txs (finalChain (nodeAt N rho v i))).eraseDups

end Run

/-- The regimes of a fixed validator set, with the weight bounds. -/
def weighted {O : OutputSchema} {F : ProtocolFamily O} (L : Leaders F) (K : Advert)
    (M : Mechanism) (N : ∀ pub : Public, 1 ≤ pub.n → Host F pub) : Regimes F where
  healthy {V} _ _ {E} rho g := HealthyService L K rho g ∧
    ∀ hn : 1 ≤ Fintype.card V, FaultsBelow K M (N (pubOf E) hn) rho
  sleepy {V} _ _ {E} rho := Sleepy L K rho ∧
    ∀ hn : 1 ≤ Fintype.card V, NoFaultyQuorum M (N (pubOf E) hn) rho
  outage {V} _ _ {E} rho T b₀ b₁ := Outage L K rho T b₀ b₁ ∧
    ∀ hn : 1 ≤ Fintype.card V, NoFaultyQuorum M (N (pubOf E) hn) rho

/-- The rules of a run, and cryptography did not fail. -/
def Clean {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
    {E : Env V} (rho : Run F E) : Prop :=
  rho.StructuralValid ∧ ¬ rho.Forgery ∧ ¬ rho.HashCollision

/-- Changes really happen, on clean runs: a fresh positive deposit and a fresh exit take effect, and
the sleepy and outage regimes occur on runs that use changed tables, in the outage before its
stable output is read. In `beyond`, a healthy run goes on while the faulty are `β` or more of all
validators by number: after some have exited, the bound is on those that remain. -/
structure ChangesOccur {O : OutputSchema} {F : ProtocolFamily O} (L : Leaders F) (K : Advert)
    (M : Mechanism) (D : K.Idx → Nat → Nat) (N : ∀ pub : Public, 1 ≤ pub.n → Host F pub)
    (V : Type) [Fintype V] [DecidableEq V] (hn : 1 ≤ Fintype.card V) : Prop where
  deposit : ∃ (E : Env V) (rho : Run F E), Clean rho ∧
    TakesEffect L K M D (N (pubOf E) hn) rho fun k => ∃ a, 0 < a ∧ k = .deposit a
  exit : ∃ (E : Env V) (rho : Run F E), Clean rho ∧
    TakesEffect L K M D (N (pubOf E) hn) rho (· = .exit)
  sleepy : ∃ (E : Env V) (rho : Run F E), Clean rho ∧
    (weighted L K M N).sleepy rho ∧ TablesUsed M (N (pubOf E) hn) rho rho.horizon
  outage : ∃ (E : Env V) (rho : Run F E) (T b₀ b₁ : Time), Clean rho ∧
      (weighted L K M N).outage rho T b₀ b₁ ∧ TablesUsed M (N (pubOf E) hn) rho T
  beyond : ∃ (E : Env V) (rho : Run F E) (i : K.Idx) (g : Time) (v : V) (j : Nat),
    Clean rho ∧ (weighted L K M N).healthy rho g ∧
      LedOn L K rho .final i (readyFrom K rho g) rho.horizon ∧
      (∃ c b, FirstAccepts (N (pubOf E) hn) rho v j c b) ∧
      healFrom K rho .final i g ≤ rho.cutTime (j + 1) ∧
      K.params.β * Fintype.card V ≤ ((rho.faultyAt (rho.cutTime (j + 1))).card : ℚ)

/-- **Correct while the validator set changes by `M`**, for a protocol that hosts a Goldilocks node
at `N`: it tolerates a third of faults; it counts finality with the rule of `M`, which never takes a
change back; every valid run has the property table at the weighted regimes, with weighted
accountability, and a correct validator set by the deadline `D`; the weighted regimes occur, and
changes do too. -/
def Correct {O : OutputSchema} {F : ProtocolFamily O} (L : Leaders F) (K : Advert)
    (M : Mechanism) (D : K.Idx → Nat → Nat) (N : ∀ pub : Public, 1 ≤ pub.n → Host F pub) : Prop :=
  K.params.Admissible ∧ K.params.OptimalFaultTolerance ∧ (O.output .final).isSome ∧ M.Forward ∧
  (∀ pub hn, (N pub hn).P.n = pub.n ∧ (N pub hn).P.fg.quorum = M.quorum (N pub hn).P.fg) ∧
  ∀ (V : Type) [Fintype V] [DecidableEq V] (hn : 1 ≤ Fintype.card V),
    (∀ (E : Env V) (rho : Run F E), rho.StructuralValid →
      AlwaysRun rho (WeightAccountable K M (N (pubOf E) hn) rho) ∧
      RequestsKept (N (pubOf E) hn) rho ∧
      (SleepyRun L K rho ((weighted L K M N).sleepy rho) ((weighted L K M N).outage rho) ∧
        HealthyRun L K rho ((weighted L K M N).healthy rho) ∧
        SetCorrect L K M D (N (pubOf E) hn) rho ∨ rho.Forgery ∨ rho.HashCollision)) ∧
    (K.params.Room (Fintype.card V) →
      Occurs L K (weighted L K M N) V ∧ ChangesOccur L K M D N V hn)

end
end Consensus.Goldilocks.TableRule
end

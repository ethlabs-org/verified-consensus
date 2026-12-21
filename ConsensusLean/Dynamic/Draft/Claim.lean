module
public import ConsensusLean.Dynamic.Draft.Core
public import ConsensusLean.Dynamic.Spec.Membership

@[expose] public section

/-! # DRAFT: correctness when the validator set changes

The property table is that of a fixed validator set, at regimes that also bound the faulty weight.
`Changes` adds what only makes sense when tables change.

The current tables are a function of a *chain* (its blocks, votes and requests), not of the
transaction ledger. A user who wants the table for the next block evaluates `tables` on the chain
that the block extends. -/

namespace Consensus.OneLayer
noncomputable section
open Model Valset

/-- The validator-set part of a protocol. Every field reads a node's state or a chain alone, so it
is fixed before any run. The finality rule must count with `tables` and the threshold `q`. -/
structure Mechanism {O : OutputSchema} (F : ProtocolFamily O) (pub : Public) where
  Blk : Type
  /-- The requests that a block carries. -/
  carries : Blk → List Tx
  proposer : Blk → Key pub
  /-- Every chain in the node's store. -/
  held : (F pub).State → Set (List Blk)
  adopted : (F pub).State → List Blk
  final : (F pub).State → List Blk
  /-- The requests applied by each table that tests the next block of a chain. -/
  tables : List Blk → List (List Tx)
  /-- The part of each table that a quorum needs. -/
  q : ℚ

variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V} (L : Leaders F) (K : Advert) (M : ∀ pub, Mechanism F pub) (rho : Run F E)

/-- The weights after applying the requests `H` in order to genesis. -/
def weigh (H : List Tx) : Weight V := pull rho.key (members (H.map (Entry.request · 0)))

/-- An honest node holds the chain `c` at cut `i`. -/
def Holds (v : V) (i : Nat) (c : List (M (pubOf E)).Blk) : Prop :=
  i ≤ rho.events.length ∧ rho.point.HonestAt v (rho.cutTime i) ∧
    c ∈ (M (pubOf E)).held (rho.stateBefore i v).st

/-- Healthy: in every table of every chain an honest node holds, the faulty (counted at the
horizon) weigh less than `β`, and somebody has weight. -/
def Budget : Prop :=
  ∀ v i c, Holds M rho v i c → ∀ H ∈ (M (pubOf E)).tables c, 0 < total (weigh rho H) ∧
    (mass (weigh rho H) (rho.faultyAt rho.horizon) : ℚ) < K.params.β * total (weigh rho H)

/-- Sleepy and outage: when a node accepts a child of `c`, some table of `c` has the faulty short
of a quorum, counted with the regime's look-ahead. An empty table has no quorum. -/
def NoFaultyQuorum : Prop :=
  ∀ v i c b, Holds M rho v (i + 1) (c ++ [b]) →
    c ++ [b] ∉ (M (pubOf E)).held (rho.stateBefore i v).st →
    ∃ H ∈ (M (pubOf E)).tables c, total (weigh rho H) = 0 ∨
      (mass (weigh rho H) (rho.faultyAt (rho.point.lookAhead (delays rho K.params.ahead)
        (rho.cutTime (i + 1)))) : ℚ) < (M (pubOf E)).q * total (weigh rho H)

/-- The regimes of a changing validator set: those of a fixed one, and the weight bound. -/
def changingSet : Regimes F where
  healthy rho g := Healthy K rho g ∧ Budget K M rho
  sleepy rho := Sleepy K rho ∧ NoFaultyQuorum K M rho
  outage rho T b₀ b₁ := Outage K rho T b₀ b₁ ∧ NoFaultyQuorum K M rho

/-- Two honest final reads agree, or both are certified past their fork with one common table of
positive weight, and the two readers' own views convict `α` of that weight. -/
def weightAccountable (g : O.Id) : Prop :=
  ∀ u i v j, i ≤ rho.events.length → j ≤ rho.events.length →
    rho.point.HonestAt u (rho.cutTime i) → rho.point.HonestAt v (rho.cutTime j) →
    Compatible (rho.readIdx g u i) (rho.readIdx g v j) ∨
    let c := (M (pubOf E)).final (rho.stateBefore i u).st
    let d := (M (pubOf E)).final (rho.stateBefore j v).st
    ∃ H k l, H ∈ (M (pubOf E)).tables (c.take k) ∧ H ∈ (M (pubOf E)).tables (d.take l) ∧
      k < c.length ∧ ¬ c.take (k + 1) <+: d ∧ l < d.length ∧ ¬ d.take (l + 1) <+: c ∧
      0 < total (weigh rho H) ∧ K.params.α * (total (weigh rho H) : ℚ) ≤
        mass (weigh rho H) (convicted rho.Slashable (rho.ViewIdx u i ∪ rho.ViewIdx v j))

/-- `x` was submitted to some node by `t`, or a faulty proposer put it on a chain held by `t`. -/
def FromOutside (x : Tx) (t : Time) : Prop :=
  (∃ v s, s ≤ t ∧ x ∈ rho.submit v s) ∨ ∃ v i c b, Holds M rho v i c ∧ rho.cutTime i ≤ t ∧
    b ∈ c ∧ x ∈ (M (pubOf E)).carries b ∧
    rho.key ((M (pubOf E)).proposer b) ∈ rho.faultyAt rho.horizon

/-- The weight bound on the outside world alone: it holds at every time `t` for every list of
requests from outside that misses none submitted `D` before `t` (after `start`). No table is read. -/
def OutsideBudget (start D : Time) : Prop :=
  ∀ t H, 0 ≤ t → t ≤ rho.horizon → H.Nodup → (∀ x ∈ H, FromOutside M rho x t) →
    (∀ x s, rho.point.SubmittedToSome x s → max s start + D ≤ t → x ∈ H) →
    0 < total (weigh rho H) ∧
      (mass (weigh rho H) (rho.faultyAt rho.horizon) : ℚ) < K.params.β * total (weigh rho H)

/-- What a changing validator set adds to the table, for one run. `effect` is the public number of
delays in which a finalized request takes effect; `settle` is the one of `robust`. -/
structure Changes (effect settle : K.Idx → Nat) : Prop where
  /-- Nobody honest makes up a request. -/
  requested : (∀ v i c b, Holds M rho v i c → b ∈ c → ∀ x ∈ (M (pubOf E)).carries b,
    FromOutside M rho x (rho.cutTime i)) ∨ rho.HashCollision
  /-- The final read contains every request of its chain. -/
  read : ∀ g, O.output .final = some g → (∀ v i, i ≤ rho.events.length →
    ∀ b ∈ (M (pubOf E)).final (rho.stateBefore i v).st, ∀ x ∈ (M (pubOf E)).carries b,
      x ∈ rho.readIdx g v i) ∨ rho.HashCollision
  /-- **Every request takes effect by its deadline**: once an honest node has it final, every
  table of every ready node applies it from the deadline on. -/
  effective : ∀ i gst, (changingSet K M).healthy rho gst →
    Progress L K rho .final i (ready K rho gst) rho.horizon →
    (∀ u k x, k ≤ rho.events.length → rho.point.HonestAt u (rho.cutTime k) →
      (∃ b ∈ (M (pubOf E)).final (rho.stateBefore k u).st, x ∈ (M (pubOf E)).carries b) →
      ∀ v j, j ≤ rho.events.length →
        max (rho.cutTime k) (heal K rho .final i gst) + delays rho (effect i) +
          delays rho K.params.catchUp ≤ rho.cutTime j →
        rho.point.Ready (delays rho K.params.catchUp) v (rho.cutTime j) →
        (M (pubOf E)).tables ((M (pubOf E)).adopted (rho.stateBefore j v).st) ≠ [] ∧
        ∀ H ∈ (M (pubOf E)).tables ((M (pubOf E)).adopted (rho.stateBefore j v).st), x ∈ H) ∨
      rho.HashCollision
  /-- **The protocol cannot break its own weight bound**: if the outside world respects it, so
  does every table that an honest node holds. -/
  robust : ∀ i gst, Healthy K rho gst → Progress L K rho .final i (ready K rho gst) rho.horizon →
    OutsideBudget K M rho (heal K rho .final i gst)
      (delays rho (settle i) + delays rho K.params.catchUp) →
    Budget K M rho ∨ rho.HashCollision

/-- One healthy run on which a finalized deposit has changed every table of a ready node after its
deadline. -/
def ChangeOccurs (effect : K.Idx → Nat) (V : Type) [Fintype V] [DecidableEq V] : Prop :=
  ∃ (E : Env V) (rho : Run F E) (i : K.Idx) (gst : Time) (u v : V) (k j : Nat) (x : Tx)
    (o : Request (Fintype.card V)) (a : Nat),
    rho.ExecutionValid ∧ ¬ rho.HashCollision ∧ (changingSet K M).healthy rho gst ∧
    Progress L K rho .final i (ready K rho gst) rho.horizon ∧
    Request.decode (Fintype.card V) x = some o ∧ o.kind = .deposit a ∧
    rho.point.HonestAt u (rho.cutTime k) ∧ k ≤ rho.events.length ∧ j ≤ rho.events.length ∧
    (∃ b ∈ (M (pubOf E)).final (rho.stateBefore k u).st, x ∈ (M (pubOf E)).carries b) ∧
    max (rho.cutTime k) (heal K rho .final i gst) + delays rho (effect i) +
      delays rho K.params.catchUp ≤ rho.cutTime j ∧
    rho.point.Ready (delays rho K.params.catchUp) v (rho.cutTime j) ∧
    (M (pubOf E)).tables ((M (pubOf E)).adopted (rho.stateBefore j v).st) ≠ [] ∧
    ∀ H ∈ (M (pubOf E)).tables ((M (pubOf E)).adopted (rho.stateBefore j v).st),
      1 < weigh rho H (rho.key o.owner)

/-- **Correctness with a changing validator set.** -/
def CorrectChanging (effect settle : K.Idx → Nat) : Prop :=
  K.params.Admissible ∧ (O.output .final).isSome ∧
  (∀ pub c, ∀ H ∈ (M pub).tables c, H.Sublist (c.flatMap (M pub).carries)) ∧
  ∀ (V : Type) [Fintype V] [DecidableEq V],
    (∀ (E : Env V) (rho : Run F E), rho.ExecutionValid →
      RunTable L K rho ((changingSet K M).healthy rho) ((changingSet K M).sleepy rho)
        ((changingSet K M).outage rho) (weightAccountable K M rho) ∧
        Changes L K M rho effect settle) ∧
    (K.params.Room (Fintype.card V) →
      Occurs L K (changingSet K M) V ∧ ChangeOccurs L K M effect V)

end
end Consensus.OneLayer
end

module
public import ConsensusLean.Spec.Occurs
public import ConsensusLean.Spec.Dynamic.Set

@[expose] public section

/-! # What a correct protocol guarantees while its validator set changes

The guarantees are those of a fixed set (`Spec/Correct`), with two changes: faults and
accountability are measured by weight in the validator sets that the protocol counts votes with, and
every request to change the set takes effect by a public deadline.

The definition knows nothing of how a protocol reaches finality. A protocol shows its validator sets
by a `SetView` of its state. Its *steps* are whatever it counts finality votes for; for a block
chain, blocks. The faulty are charged to a set at the moment when an honest node first takes a step
that this set decides, and at no other. So a validator that has exited costs nothing any more once
no honest node takes a new step with a set that still has it.

**What a reader checks of a `SetView`.** It is not a report that a claim may choose. Each protocol
has one, defined by naming fields of its state, and its headline is stated at it.
* `sets` are the sets that the protocol really counts with.
* `taken` holds for exactly the steps that the node has accepted, from the moment it accepts them.
* `final` holds for exactly the steps that its final output rests on and in which a quorum signed.
* `requests` are the requests in everything that the node has finalized, in order: for a chain, in
  all blocks of the finalized chain, not only in those for which `final` holds.
* `next` holds for exactly the steps that directly continue the node's current head, whether or not
  the node would accept them.

**Limits.**
* A node that is behind can be the first honest node to accept a block of an old fork. The old sets
  are then charged with the validators that are faulty now, exited ones included. If these are too
  many, the healthy guarantees claim nothing on that run.
* Only finality votes are weighed. The regimes still count all validators in the available chain
  and in committees, and an exited one must stay awake while it is honest.
* Requests are not authenticated and deposits are not funded: a forged exit is a request.
* If everybody exits, no set has weight, and the healthy guarantees claim nothing.
* A set is the genesis set with a list of requests applied in order, and a quorum is two thirds of
  the weight. A protocol that splits a request over time, or uses another threshold, does not fit.
* At genesis every possible validator has weight one (`Valset.genesis`). A deposit therefore adds to
  the weight of somebody who starts in the set, or brings back somebody who has exited; nobody joins
  from outside.
* A third of the weight can be a single validator.
* Accountability names one set that helped to decide a step on each side of a conflict. A protocol
  in which the two sides can have no such set in common does not fit.
* The deadline does not depend on how many requests wait, so a queue with a limited rate does not
  fit. -/

namespace Consensus.Dynamic
noncomputable section
open Model Blocks

/-- How a protocol shows its validator sets. A set is the list of requests that it applies. -/
structure SetView {O : OutputSchema} (F : ProtocolFamily O) (pub : Public) where
  /-- What a node accepts, or not, by counting finality votes: for a block chain, a block. -/
  Step : Type
  /-- The sets that decide a step: a quorum holds two thirds of the weight in every one. -/
  sets : Step → List (List Tx)
  /-- The node has accepted the step. -/
  taken : (F pub).State → Step → Prop
  /-- A quorum signed in the step, and the node's final output rests on it. -/
  final : (F pub).State → Step → Prop
  /-- The requests that the node has finalized, in order. -/
  requests : (F pub).State → List Tx
  /-- The step directly continues what the node now takes for the head. -/
  next : (F pub).State → Step → Prop

/-- In the state `st` a next step exists, and every next step has sets, all with the property
`P`. -/
def NextSets {O : OutputSchema} {F : ProtocolFamily O} {pub : Public} (W : SetView F pub)
    (st : (F pub).State) (P : List Tx → Prop) : Prop :=
  (∃ s, W.next st s) ∧ ∀ s, W.next st s → W.sets s ≠ [] ∧ ∀ H ∈ W.sets s, P H

section Run
variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V} (L : Leaders F) (K : Advert) (W : SetView F (pubOf E))
  (rho : Run F E)

/-- The protocol state of `v` before event `i`. -/
def stateAt (v : V) (i : Nat) : (protoOf F E).State := (rho.stateBefore i v).st

/-- `v` is honest at cut `i`. -/
def HonestCut (v : V) (i : Nat) : Prop :=
  i ≤ rho.events.length ∧ rho.point.HonestAt v (rho.cutTime i)

/-- The weight of the validators `X` in the set `H`. -/
def weightIn (H : List Tx) (X : Finset V) : Nat :=
  mass (Valset.pull rho.key (Valset.weightsOf (Fintype.card V) H)) X

/-! ## Faults and accountability by weight -/

/-- At event `i` the honest node `v` takes the step `s`, which no honest node had taken before. -/
def FirstTaken (v : V) (i : Nat) (s : W.Step) : Prop :=
  HonestCut rho v (i + 1) ∧ W.taken (stateAt rho v (i + 1)) s ∧
    ∀ u k, k ≤ i → HonestCut rho u k → ¬ W.taken (stateAt rho u k) s

/-- Whenever an honest node is the first to take a step, the validators faulty at that moment weigh
less than `β` in every set that decides it, and in each somebody has weight. -/
def FaultsBelow : Prop :=
  ∀ v i s, FirstTaken W rho v i s → ∀ H ∈ W.sets s, 0 < weightIn rho H Finset.univ ∧
    (weightIn rho H (rho.faultyAt (rho.cutTime (i + 1))) : ℚ) <
      K.params.β * weightIn rho H Finset.univ

/-- Whenever an honest node is the first to take a step, the validators faulty at that moment cannot
decide it alone: they are short of two thirds in one of its sets. A step without sets, or with a set
without weight, is exempt: the protocol must let no quorum decide such a step, which a reader checks
of `sets`. -/
def NoFaultyQuorum : Prop :=
  ∀ v i s, FirstTaken W rho v i s →
    W.sets s = [] ∨ ∃ H ∈ W.sets s, weightIn rho H Finset.univ = 0 ∨
      3 * weightIn rho H (rho.faultyAt (rho.cutTime (i + 1))) < 2 * weightIn rho H Finset.univ

/-- Two honest final reads agree, or some set `H` helped to decide a step that only the first reader
finalized and one that only the second did, and what the two readers saw convicts `α` of the weight
of `H`. -/
def WeightAccountable (α : ℚ) (g : O.Id) : Prop :=
  ∀ u i v j, HonestCut rho u i → HonestCut rho v j →
    Compatible (rho.readIdx g u i) (rho.readIdx g v j) ∨
    ∃ s s' H, W.final (stateAt rho u i) s ∧ ¬ W.final (stateAt rho v j) s ∧
      W.final (stateAt rho v j) s' ∧ ¬ W.final (stateAt rho u i) s' ∧
      H ∈ W.sets s ∧ H ∈ W.sets s' ∧ 0 < weightIn rho H Finset.univ ∧
      α * (weightIn rho H Finset.univ : ℚ) ≤
        weightIn rho H (convicted rho.Slashable (rho.ViewIdx u i ∪ rho.ViewIdx v j))

/-- Healthy from GST `g`, apart from the bound on faulty validators, which `FaultsBelow` replaces:
synchrony from `g`; every honest validator awake from `g` on, one that has exited included; slow
messages delivered within `slowDelay` message delays; and fewer than `βK` of every nonempty
committee compromised by the horizon. -/
def HealthyService (g : Time) : Prop :=
  rho.log.PSync rho.point g ∧
    (∀ v t, max g 0 ≤ t → t ≤ rho.horizon → rho.point.HonestAt v t → E.awake v t = true) ∧
    rho.log.SlowWithin rho.point (delays rho K.params.slowDelay) g ∧
    rho.point.CommitteeHealthyOn (committee rho) K.params.βK (max g 0) rho.horizon

end Run

/-- The regimes of a fixed validator set, with faults bounded by weight. Sleepy and outage still
count all validators, those that exited included. -/
def regimes {O : OutputSchema} {F : ProtocolFamily O} (K : Advert)
    (W : ∀ pub, SetView F pub) : Regimes F where
  healthy {_} _ _ {E} rho g := HealthyService K rho g ∧ FaultsBelow K (W (pubOf E)) rho
  sleepy {_} _ _ {E} rho := Sleepy K rho ∧ NoFaultyQuorum (W (pubOf E)) rho
  outage {_} _ _ {E} rho T b₀ b₁ := Outage K rho T b₀ b₁ ∧ NoFaultyQuorum (W (pubOf E)) rho

section Run
variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V} (L : Leaders F) (K : Advert) (W : ∀ pub, SetView F pub) (D : K.Idx → Nat)
  (rho : Run F E)

/-! ## Requests -/

/-- Every finalized request is a transaction of the final output. -/
def RequestsRead : Prop :=
  ∀ g, O.output .final = some g → (∀ v i, HonestCut rho v i →
    ∀ x ∈ (W (pubOf E)).requests (stateAt rho v i), x ∈ rho.readIdx g v i) ∨ rho.HashCollision

/-- **Requests on a healthy run**, if the leaders are honest often enough. -/
structure RequestsRun : Prop where
  /-- Every request submitted to an honest awake node is finalized by every ready node by the
  deadline of the final output. -/
  finalized : ∀ i gst, (regimes K W).healthy rho gst →
    LedOn L K rho .final i (readyFrom K rho gst) rho.horizon →
    ∀ x t t', rho.point.SubmittedToSome x t →
      (Valset.Request.decode (Fintype.card V) x).isSome →
      max t (healFrom K rho .final i gst) + E.ΔAC + delays rho (K.params.latency .final i) ≤ t' →
      t' ≤ rho.horizon → ∀ v, rho.point.Ready (delays rho K.params.catchUp) v t' →
        x ∈ (W (pubOf E)).requests (stateAt rho v ((reads rho).endCut t'))
  /-- Every finalized request takes effect: `D i` delays and a catch-up after an honest node has
  finalized some requests, or after the heal point, every set that decides a next step of a ready
  node applies them all, in order and before any other. There is a next step, and it has a set. -/
  effective : ∀ i gst, (regimes K W).healthy rho gst →
    LedOn L K rho .final i (readyFrom K rho gst) rho.horizon →
    ∀ u k v j, HonestCut rho u k → j ≤ rho.events.length →
      rho.point.Ready (delays rho K.params.catchUp) v (rho.cutTime j) →
      max (rho.cutTime k) (healFrom K rho .final i gst) + delays rho (D i) +
        delays rho K.params.catchUp ≤ rho.cutTime j →
      NextSets (W (pubOf E)) (stateAt rho v j) fun H =>
        (W (pubOf E)).requests (stateAt rho u k) <+: H

end Run

/-! ## Correctness -/

section Correct
variable {O : OutputSchema} {F : ProtocolFamily O}

/-- **Always correct**, with accountable weight `α`, for a protocol whose objects contain the
transactions `txs`. -/
def AlwaysCorrect (W : ∀ pub, SetView F pub) (txs : ∀ pub, (F pub).Object → List Tx) (α : ℚ) :
    Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Env V) (rho : Run F E), rho.StructuralValid →
    AlwaysRun rho (txs (pubOf E)) (WeightAccountable (W (pubOf E)) rho α) ∧ RequestsRead W rho

/-- **Correct when sleepy**, or cryptography failed. -/
def SleepyCorrect (L : Leaders F) (K : Advert) (W : ∀ pub, SetView F pub) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Env V) (rho : Run F E), rho.StructuralValid →
    SleepyRun L K rho ((regimes K W).sleepy rho) ((regimes K W).outage rho) ∨
      rho.Forgery ∨ rho.HashCollision

/-- **Correct when healthy**, with requests in effect after `D` delays, or cryptography failed. -/
def HealthyCorrect (L : Leaders F) (K : Advert) (W : ∀ pub, SetView F pub) (D : K.Idx → Nat) :
    Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Env V) (rho : Run F E), rho.StructuralValid →
    HealthyRun L K rho ((regimes K W).healthy rho) ∧ RequestsRun L K W D rho ∨
      rho.Forgery ∨ rho.HashCollision

end Correct

/-! ## Changes occur -/

section Occurs
variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V} (L : Leaders F) (K : Advert) (W : ∀ pub, SetView F pub) (D : K.Idx → Nat)

/-- The rules of a run, and cryptography did not fail. -/
def Clean (rho : Run F E) : Prop := rho.StructuralValid ∧ ¬ rho.Forgery ∧ ¬ rho.HashCollision

/-- A request of the kind `P` takes effect on this healthy run: `x` has a fresh number and is
finalized after the requests `pre`, and at some cut past its deadline all sets that decide a next
step of a ready node apply `pre`, then `x`, and give its owner the weight that these requests
give. -/
def TakesEffect (rho : Run F E) (P : Valset.RequestKind → Prop) : Prop :=
  ∃ i gst u k v j pre x post o, (regimes K W).healthy rho gst ∧
    LedOn L K rho .final i (readyFrom K rho gst) rho.horizon ∧ HonestCut rho u k ∧
    (W (pubOf E)).requests (stateAt rho u k) = pre ++ x :: post ∧
    Valset.Request.decode (Fintype.card V) x = some o ∧ P o.kind ∧
    (∀ y ∈ pre, ∀ p, Valset.Request.decode (Fintype.card V) y = some p →
      (p.owner, p.nonce) ≠ (o.owner, o.nonce)) ∧
    0 < Valset.weightsOf (Fintype.card V) pre o.owner ∧
    j ≤ rho.events.length ∧ rho.point.Ready (delays rho K.params.catchUp) v (rho.cutTime j) ∧
    max (rho.cutTime k) (healFrom K rho .final i gst) + delays rho (D i) +
      delays rho K.params.catchUp ≤ rho.cutTime j ∧
    NextSets (W (pubOf E)) (stateAt rho v j) fun H => pre ++ [x] <+: H ∧
      Valset.weightsOf (Fintype.card V) H o.owner =
        Valset.weightsOf (Fintype.card V) (pre ++ [x]) o.owner

/-- By time `t` an honest node took a step decided by sets that all differ from genesis. -/
def ChangedSetsUsed (rho : Run F E) (t : Time) : Prop :=
  ∃ v i s, HonestCut rho v i ∧ rho.cutTime i ≤ t ∧ (W (pubOf E)).taken (stateAt rho v i) s ∧
    (W (pubOf E)).sets s ≠ [] ∧ ∀ H ∈ (W (pubOf E)).sets s,
      Valset.weightsOf (Fintype.card V) H ≠ Valset.genesis (Fintype.card V)

/-- Changes really happen, on clean runs: a fresh positive deposit and a fresh exit take effect, and
the sleepy and outage regimes occur on runs that use changed sets, in the outage before its stable
output is read. In `beyond`, a healthy run goes on while the faulty are `β` or more of all
validators by number: after some have exited, the bound is on those that remain. -/
structure ChangesOccur (V : Type) [Fintype V] [DecidableEq V] : Prop where
  deposit : ∃ (E : Env V) (rho : Run F E), Clean rho ∧
    TakesEffect L K W D rho fun k => ∃ a, 0 < a ∧ k = .deposit a
  exit : ∃ (E : Env V) (rho : Run F E), Clean rho ∧ TakesEffect L K W D rho (· = .exit)
  sleepy : ∃ (E : Env V) (rho : Run F E), Clean rho ∧
    (regimes K W).sleepy rho ∧ ChangedSetsUsed W rho rho.horizon
  outage : ∃ (E : Env V) (rho : Run F E) (T b₀ b₁ : Time), Clean rho ∧
    (regimes K W).outage rho T b₀ b₁ ∧ ChangedSetsUsed W rho T
  beyond : ∃ (E : Env V) (rho : Run F E) (i : K.Idx) (g : Time) (v : V) (j : Nat),
    Clean rho ∧ (regimes K W).healthy rho g ∧
      LedOn L K rho .final i (readyFrom K rho g) rho.horizon ∧
      (∃ s, FirstTaken (W (pubOf E)) rho v j s) ∧
      healFrom K rho .final i g ≤ rho.cutTime (j + 1) ∧
      K.params.β * Fintype.card V ≤ ((rho.faultyAt (rho.cutTime (j + 1))).card : ℚ)

end Occurs

end
end Consensus.Dynamic
end

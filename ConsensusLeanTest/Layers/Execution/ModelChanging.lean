module
public import ConsensusLeanTest.Layers.Execution.Model
public import ConsensusLean.Spec.Dynamic.Correct

@[expose] public section

/-! # A validator set that changes

For protocols whose set of validators changes by requests in the final ledger. Nothing in `Problem`,
`Correct` and `Model` changes for them, and a reader of a fixed set need not read this file.

The guarantees are those of `Keeps`, in other situations (`changing`): faults are measured by weight
in the sets that the protocol really counts with, and what convicts is a share of the weight of one
such set. Two guarantees are added: requests become final, and they take effect by a deadline.

A protocol shows its sets by a `SetView` of its state. That and the vocabulary around it are
today's (`Spec/Dynamic/Correct`, whose header says what a reader checks of a `SetView`, and what
does not fit): `stateAt`, `HonestCut`, `weightIn`, `FirstTaken`, `NoFaultyQuorum`, `NextSets` and
`RequestsRead`, `Clean` and `ChangedSetsUsed`. `ModelChangingSame` proves that `CorrectChanging`
and `ChangesOccur` are today's statements. -/

namespace Consensus.Layers.Model

open Consensus.Model Consensus.Dynamic

variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V} {Idx : Type}

/-! ## The situations -/

section Run

variable (W : SetView F (pubOf E)) (rho : Run F E)

/-- Whenever an honest node is the first to take a step, the validators that are faulty then weigh
less than `β` in every set that decides it, and in each somebody has weight. -/
def FaultsWeighLess (β : ℚ) : Prop :=
  ∀ v i s, FirstTaken W rho v i s → ∀ H ∈ W.sets s, 0 < weightIn rho H Finset.univ ∧
    (weightIn rho H (rho.faultyAt (rho.cutTime (i + 1))) : ℚ) < β * weightIn rho H Finset.univ

/-- **Healthy from `g` on**: as for a fixed set, but with the faulty measured by weight. -/
def HealthyChanging (D : Draw F Idx) (n : HealthyNumbers) (g : Int) : Prop :=
  (rho.log.PSync rho.point g ∧
    (∀ v t, max g 0 ≤ t → t ≤ rho.horizon → rho.point.HonestAt v t → E.awake v t = true) ∧
    rho.log.SlowWithin rho.point (n.slow * E.ΔAC) g ∧ D.healthy g (drawn rho)) ∧
  FaultsWeighLess W rho n.faulty

/-- **What convicts**: some set helped to decide a step that only the first reader finalized and
one that only the second did, and what the two readers have seen convicts `α` of its weight. Or two
items were seen with one hash. -/
def ConvictChanging (α : ℚ) (u : V) (i : Nat) (v : V) (j : Nat) : Prop :=
  (∃ s s' H, W.final (stateAt rho u i) s ∧ ¬ W.final (stateAt rho v j) s ∧
    W.final (stateAt rho v j) s' ∧ ¬ W.final (stateAt rho u i) s' ∧
    H ∈ W.sets s ∧ H ∈ W.sets s' ∧ 0 < weightIn rho H Finset.univ ∧
    α * (weightIn rho H Finset.univ : ℚ) ≤
      weightIn rho H (convicted rho.Slashable (rho.ViewIdx u i ∪ rho.ViewIdx v j))) ∨
  rho.HashCollision

end Run

/-- **The situations of a protocol with a changing set.** Sleepy runs and outages still count all
validators, those that exited included; and the faulty must be unable to decide a step alone. -/
def changing (W : SetView F (pubOf E)) (D : Service → Draw F Idx) (n : Numbers) :
    Situations F E :=
  ⟨fun s rho => Sleepy (D s) n.sleepy rho ∧ NoFaultyQuorum W rho,
    fun s g rho => HealthyChanging W rho (D s) n.healthy g,
    fun T b₀ b₁ rho => Outage (D .stable) n.sleepy n.outage rho T b₀ b₁ ∧ NoFaultyQuorum W rho,
    fun rho => ConvictChanging W rho n.convicted⟩

/-! ## Requests -/

/-- A transaction that asks to change the set. -/
def IsRequest (V : Type) [Fintype V] (x : Tx) : Prop :=
  (Valset.Request.decode (Fintype.card V) x).isSome

/-- **The requests as a ledger**: what a node reads is the requests that it has finalized, and only
requests are owed. -/
def requests (W : SetView F (pubOf E)) (c : Nat) : System V Ledger Tx :=
  { system F E c with
    shown := fun rho : Run F E => { (system F E c).shown rho with
      offered := fun x t => rho.point.SubmittedToSome x t ∧ IsRequest V x }
    read := fun
      | .final => some fun (rho : Run F E) v i => W.requests (stateAt rho v i)
      | _ => none }

/-- **Requests take effect.** `lag i` message delays and a catch-up after an honest node has
finalized some requests, or after the run has recovered, every set that decides a next step of a
ready node applies them all, in order and before any other. There is a next step, and it has a
set. As for liveness, the run has to be healthy and the draw lucky until this moment and no
longer. -/
def RequestsApply (W : SetView F (pubOf E)) (D : Draw F Idx) (p : Pace Idx) (n : HealthyNumbers)
    (c : Nat) (lag : Idx → Nat) (rho : Run F E) : Prop :=
  ∀ i g t, (system F E c).Until (Upto fun rho => HealthyChanging W rho D n g) rho t →
    ∀ u k v j, HonestCut rho u k → j ≤ rho.events.length → rho.cutTime j ≤ t →
      D.lucky i (p.started (system F E c) rho g) (rho.cutTime j) (drawn rho) →
      rho.point.Ready (c * E.ΔAC) v (rho.cutTime j) →
      max (rho.cutTime k) (p.healed (system F E c) rho i g) + lag i * E.ΔAC + c * E.ΔAC ≤
        rho.cutTime j →
      NextSets W (stateAt rho v j) fun H => W.requests (stateAt rho u k) <+: H

/-- **A protocol with a changing validator set is correct.** -/
structure CorrectChanging (F : ProtocolFamily O) (W : ∀ pub, SetView F pub)
    (D : Service → Draw F Idx) (p : Service → Pace Idx) (n : Numbers) (lag : Idx → Nat)
    (list : ∀ pub, (F pub).Object → List Tx) (E : Env V) : Prop where
  /-- The guarantees of a fixed set, in the situations of a changing one. -/
  keeps : Keeps (changing (W (pubOf E)) D n) D p n.sleepy.catchUp n.recovery (list (pubOf E))
  /-- Every finalized request is a transaction of the final ledger. -/
  read : ∀ rho : Run F E, rho.StructuralValid → RequestsRead W rho
  /-- **Requests become final**, as fast as the final ledger is live. -/
  final : (requests (W (pubOf E)) n.sleepy.catchUp).Always .final
    (LiveAgain (fun rho g => Upto (fun rho => HealthyChanging (W (pubOf E)) rho (D .final) n.healthy
      g) rho)
      (lucky (D .final)) (p .final))
  /-- **Requests take effect.** -/
  apply : ∀ rho : Run F E, rho.StructuralValid →
    RequestsApply (W (pubOf E)) (D .final) (p .final) n.healthy n.sleepy.catchUp lag rho

/-! ## Changes occur

The situations of a changing set depend on the `SetView`, which the protocol gives. So that they
are not empty: on runs in which cryptography holds (`Clean`), a deposit and an exit take effect, and
the sleepy and the outage situation occur on runs that count with changed sets. -/

/-- **A request of the kind `P` takes effect** on this healthy and lucky run: `x` has a fresh number
and is finalized after the requests `pre`, and at some moment past its deadline all sets that decide
a next step of a ready node apply `pre`, then `x`, and give its owner the weight that these requests
give. -/
def TakesEffect (W : ∀ pub, SetView F pub) (D : Draw F Idx) (p : Pace Idx) (n : HealthyNumbers)
    (c : Nat) (lag : Idx → Nat) (rho : Run F E) (P : Valset.RequestKind → Prop) : Prop :=
  ∃ i g u k v j pre x post o, HealthyChanging (W (pubOf E)) rho D n g ∧
    D.lucky i (p.started (system F E c) rho g) rho.horizon (drawn rho) ∧ HonestCut rho u k ∧
    (W (pubOf E)).requests (stateAt rho u k) = pre ++ x :: post ∧
    Valset.Request.decode (Fintype.card V) x = some o ∧ P o.kind ∧
    (∀ y ∈ pre, ∀ q, Valset.Request.decode (Fintype.card V) y = some q →
      (q.owner, q.nonce) ≠ (o.owner, o.nonce)) ∧
    0 < Valset.weightsOf (Fintype.card V) pre o.owner ∧
    j ≤ rho.events.length ∧ rho.point.Ready (c * E.ΔAC) v (rho.cutTime j) ∧
    max (rho.cutTime k) (p.healed (system F E c) rho i g) + lag i * E.ΔAC + c * E.ΔAC ≤
      rho.cutTime j ∧
    NextSets (W (pubOf E)) (stateAt rho v j) fun H => pre ++ [x] <+: H ∧
      Valset.weightsOf (Fintype.card V) H o.owner =
        Valset.weightsOf (Fintype.card V) (pre ++ [x]) o.owner

/-- **Changes occur** among the validators `V`. In `beyond`, a healthy run goes on while the faulty
are the fraction `n.healthy.faulty` or more of all validators by number: after some have exited,
the bound is on those that remain. -/
structure ChangesOccur (F : ProtocolFamily O) (W : ∀ pub, SetView F pub)
    (D : Service → Draw F Idx) (p : Service → Pace Idx) (n : Numbers) (lag : Idx → Nat)
    (V : Type) [Fintype V] [DecidableEq V] : Prop where
  deposit : ∃ (E : Env V) (rho : Run F E), Clean rho ∧
    TakesEffect W (D .final) (p .final) n.healthy n.sleepy.catchUp lag rho
      fun k => ∃ a, 0 < a ∧ k = .deposit a
  exit : ∃ (E : Env V) (rho : Run F E), Clean rho ∧
    TakesEffect W (D .final) (p .final) n.healthy n.sleepy.catchUp lag rho (· = .exit)
  sleepy : ∀ s, ∃ (E : Env V) (rho : Run F E), Clean rho ∧
    (changing (W (pubOf E)) D n).sleepy s rho ∧ ChangedSetsUsed W rho rho.horizon
  outage : ∃ (E : Env V) (rho : Run F E) (T b₀ b₁ : Int), Clean rho ∧
    (changing (W (pubOf E)) D n).outage T b₀ b₁ rho ∧ ChangedSetsUsed W rho T
  beyond : ∃ (E : Env V) (rho : Run F E) (i : Idx) (g : Int) (v : V) (j : Nat),
    let S := system F E n.sleepy.catchUp
    Clean rho ∧ HealthyChanging (W (pubOf E)) rho (D .final) n.healthy g ∧
      (D .final).lucky i ((p .final).started S rho g) rho.horizon (drawn rho) ∧
      (∃ s, FirstTaken (W (pubOf E)) rho v j s) ∧
      (p .final).healed S rho i g ≤ rho.cutTime (j + 1) ∧
      n.healthy.faulty * Fintype.card V ≤ ((rho.faultyAt (rho.cutTime (j + 1))).card : ℚ)

end Consensus.Layers.Model
end

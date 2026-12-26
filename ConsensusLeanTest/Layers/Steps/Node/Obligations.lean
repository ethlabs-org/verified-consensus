module
public import ConsensusLeanTest.Layers.Steps.Chain.Outcomes
public import ConsensusLeanTest.Layers.Steps.Chain.Contracts
public import ConsensusLeanTest.Layers.Steps.Node.Network
public import ConsensusLeanTest.Layers.Steps.Node.SlowLocks
public import ConsensusLeanTest.Layers.Steps.Paper.SlowLocks

@[expose] public section

/-! # The step from nodes to the paper level, and what it owes

`Run.paper` reads a run of the chain off a run of the nodes. Two things have to be shown once, for
any way of counting, locking and proposing. The third is about one lock keeper alone, without a
network: it knows the same locks as the rule of the paper level. -/

namespace Consensus.Layers.Steps.Node

open Chain

section Step

variable {V B : Type} [PartialOrder B] [OrderBot B] {P : Parts V B}

open Classical in
/-- **The run of the chain in a run of the nodes.** What a node has seen are the messages that
arrived while it was up, forgotten or not. -/
noncomputable def Run.paper (r : Run P) : Chain.Run V B where
  voters := r.voters
  others := r.others
  awake := r.awake
  vote := r.vote
  seen v s d := {x | ∃ t, 4 * s ≤ t ∧ t ≤ 4 * s + d ∧ r.up v t ∧ .vote s x.1 x.2 ∈ r.arrives v t}
  result v s := if v ∈ r.awake s then (r.state v (4 * s + 6)).result else none
  received s v := (r.state v (4 * s + 1)).proposals
  leaders := r.leaders

/-- The state of a keeper after the slots before `i`. It takes a step only in the slots `on`. -/
def Keeper.after (K : Keeper V B) (n : Nat → Note V B) (on : Nat → Bool) : Nat → K.State
  | 0 => K.init
  | i + 1 => if on i then K.step (K.after n on i) i (n i) else K.after n on i

/-- **A keeper keeps the locks of a rule**: for the vote in slot `s` it has taken the steps of the
slots before `s - 1`, and then knows exactly the locks that the rule gives. One more step, which it
has taken when it confirms, does not change them. -/
def Keeper.Keeps (K : Keeper V B) (locks : (Nat → Note V B) → Nat → Set B) : Prop :=
  ∀ n on, (∀ i, on i = false → (n i).result = none) →
    ∀ s i, s - 1 ≤ i → i ≤ s → K.binds (K.after n on i) s = locks n s

end Step

/-! ## Still to be proved -/

/-- **A run of the nodes is a run of the chain**, whatever the parts are. -/
def NodesFollow : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (P : Parts V B)
  (locks : (Nat → Note V B) → Nat → Set B) (r : Run P), Counts P.size → P.keeper.Keeps locks →
    (∀ X : B, ({Y | Y ≤ X} : Set B).Finite) → r.Follows → r.paper.Follows ⟨P.size, locks, P.ballot⟩

/-- **The outcome is the same**, and a good slot of the network is a good slot of the chain. -/
def OutcomesAgree : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B] (P : Parts V B)
  (locks : (Nat → Note V B) → Nat → Set B) (r : Run P), P.keeper.Keeps locks → r.Follows →
    r.outcome.Refines (r.paper.outcome ⟨P.size, locks, P.ballot⟩)

/-- The keeper of slow locks keeps slow locks. -/
def SlowKept : Prop := ∀ (V B : Type) [SemilatticeInf B] [OrderBot B] (k : Nat),
  (slowKeeper (V := V) (B := B) k).Keeps (slowLocks k)

end Consensus.Layers.Steps.Node
end

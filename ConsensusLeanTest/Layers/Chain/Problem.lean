module
public import ConsensusLeanTest.Layers.Chain.Claims
public import ConsensusLeanTest.Layers.Generic.Correct

@[expose] public section

/-! # The chain as an answer to the generic problem

A ledger is the set of blocks that a node confirms. A slot lasts 4 message delays, and slot `s` is
confirmed at time `4 * s + 6`. The chain serves one ledger, both as the available and as the
stable one.

What the chain is asked to order is given from outside (`Intake`): items, which blocks hold them,
and what each node was given. An item is owed once a node that is awake was given it. That
proposers include what was given is a rule (`Includes`), so a protocol whose proposers include
nothing breaks a rule; it does not just owe nothing. -/

namespace Consensus.Layers.Chain

variable {V B Runs Item : Type} [PartialOrder B]

/-- **What the chain is asked to order.** None of it says what the protocol did. -/
structure Intake (V B Runs Item : Type) where
  /-- The block, or a block below it, holds the item. -/
  holds : B → Item → Prop
  /-- The items that a node has been given by the start of a slot. -/
  asked : Runs → V → Nat → Set Item

/-- **The rule of inclusion.** After a good slot, a sole proposer that is honest and awake builds a
block that holds every item that a node, awake in some slot up to then, was given by then: in a
good slot what one awake node has reaches the others. -/
def Includes (o : Runs → Outcome V B) (I : Intake V B Runs Item) (r : Runs) : Prop :=
  ∀ s p Q, (o r).onlyLeader s p Q → (o r).good s → ∀ s₀ ≤ s, ∀ v ∈ (o r).awake s₀,
    ∀ x ∈ I.asked r v s₀, I.holds Q.block x

/-- The chain of the levels with these runs, rules and outcomes, as a system. -/
def system (Rules : Runs → Prop) (o : Runs → Outcome V B) (I : Intake V B Runs Item) :
    System V (Set B) Item where
  Run := Runs
  Rules r := Rules r ∧ Includes o I r
  broken _ := False
  shown r :=
    { ledgers := ⟨(· ⊆ ·), fun l x => ∃ C ∈ l, I.holds C x, fun _ => True⟩
      occurs := fun _ => True
      time := fun s => 4 * s + 6
      lasts := fun _ => True
      last := fun t => ((t - 6) / 4).toNat
      delay := 1
      honest := fun v t => 6 ≤ t ∧ v ∈ (o r).awake ((t - 6) / 4).toNat
      ready := fun v t => 6 ≤ t ∧ v ∈ (o r).awake ((t - 6) / 4).toNat
      offered := fun x t => ∃ (s : Nat) (v : V), (4 * s : Int) ≤ t ∧ v ∈ (o r).awake s ∧
        x ∈ I.asked r v s }
  read := fun
    | .final => none
    | _ => some fun r v s => {C | (o r).confirms v s C}
  Draw := Nat → Prop
  draw r := fun s => ∃ p Q, (o r).onlyLeader s p Q

variable {Rules : Runs → Prop} {o : Runs → Outcome V B} {I : Intake V B Runs Item}

/-- All slots are good. -/
def Sleepy (o : Runs → Outcome V B) (r : Runs) : Prop := ∀ s, (o r).good s

/-- All slots from time `g` on are good. -/
def Healthy (o : Runs → Outcome V B) (r : Runs) (g : Int) : Prop :=
  ∀ s : Nat, g ≤ 4 * s → (o r).good s

/-- Of any `i + 1` slots in a row, one has a sole proposer that is honest and awake. The draw of a
run says which slots have one. -/
def Lucky : Luck (system Rules o I) Nat := fun led i _ _ => ∀ s, ∃ j ≤ i, led (s + j)

/-- An outage after slot `m` and before slot `e`, with good slots after it. The time `T` is at least
`k + 1` slots earlier. -/
def Out (o : Runs → Outcome V B) (k life : Nat) (r : Runs) (T b₀ b₁ : Int) : Prop :=
  ∃ m e : Nat, (o r).Outage k life m e ∧ (∀ i ≥ e, (o r).good i) ∧
    T + 4 * (k + 1) ≤ 4 * m + 6 ∧ b₀ = 4 * m + 6 ∧ b₁ = 4 * e + 6

/-- How fast the chain is. -/
def pace (life : Nat) : Pace Nat := ⟨fun i => 4 * i + 12, fun _ => 8 * life + 8, 0⟩

/-- **The answer to the generic problem**: the chain serves an available ledger, and a stable one
that lasts through an outage. If the level `recovers`, the available ledger is safe and live again
after any disturbance. -/
structure Solves (Rules : Runs → Prop) (o : Runs → Outcome V B) (I : Intake V B Runs Item)
    (k life : Nat) (recovers : Prop := True) : Prop where
  goesOn : (system Rules o I).Promises .available (GoesOn (Sleepy o) Lucky (pace life))
  lasts : (system Rules o I).Promises .stable (Lasts (Out o k life) 0)
  safeAgain : recovers →
    (system Rules o I).Promises .available (SafeAgain (Healthy o) Lucky (pace life))
  liveAgain : recovers →
    (system Rules o I).Promises .available (LiveAgain (Healthy o) Lucky (pace life))

/-- **The situations of the chain occur**, each on a run that follows the rules and in which an
item is owed to a reader. Without this `Solves` may be empty. A level shows it by a run
(`ProblemGlue`, `Witness`). -/
structure Occurs (Rules : Runs → Prop) (o : Runs → Outcome V B) (I : Intake V B Runs Item)
    (k life : Nat) (recovers : Prop := True) : Prop where
  goesOn : ∀ i, GoesOn.Occurs (system Rules o I) (Sleepy o) Lucky (pace life) i
  lasts : Lasts.Occurs (system Rules o I) (Out o k life) 0
  liveAgain : recovers → ∀ i g, 0 ≤ g →
    LiveAgain.Occurs (system Rules o I) (Healthy o) Lucky (pace life) i g

end Consensus.Layers.Chain
end

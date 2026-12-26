module
public import ConsensusLeanTest.Layers.Chain.Claims
public import ConsensusLeanTest.Layers.Generic.Correct

@[expose] public section

/-! # The chain as an answer to the generic problem

A ledger is the set of blocks that a node confirms. A slot lasts 4 message delays, and slot `s` is
confirmed at time `4 * s + 6`. An item is something that blocks contain, given by the set of these
blocks; it is on offer from time `t` on if each later sole honest proposer includes it. The chain
serves one ledger, both as the available and as the stable one. -/

namespace Consensus.Layers.Chain

variable {V B Runs : Type} [PartialOrder B]

/-- The chain of the levels with these runs, rules and outcomes, as a system. -/
def system (Rules : Runs → Prop) (o : Runs → Outcome V B) : System V (Set B) (Set B) where
  Run := Runs
  Rules := Rules
  broken _ := False
  shown r :=
    { ledgers := ⟨(· ⊆ ·), fun l x => ∃ C ∈ l, C ∈ x, fun _ => True⟩
      occurs := fun _ => True
      time := fun s => 4 * s + 6
      lasts := fun _ => True
      last := fun t => ((t - 6) / 4).toNat
      delay := 1
      honest := fun v t => 6 ≤ t ∧ v ∈ (o r).awake ((t - 6) / 4).toNat
      ready := fun v t => 6 ≤ t ∧ v ∈ (o r).awake ((t - 6) / 4).toNat
      offered := fun x t => ∀ s p Q, (o r).onlyLeader s p Q → t ≤ 4 * (s + 1) → Q.block ∈ x }
  read := fun
    | .final => none
    | _ => some fun r v s => {C | (o r).confirms v s C}
  Draw := Nat → Prop
  draw r := fun s => ∃ p Q, (o r).onlyLeader s p Q

variable {Rules : Runs → Prop} {o : Runs → Outcome V B}

/-- All slots are good. -/
def Sleepy (o : Runs → Outcome V B) (r : Runs) : Prop := ∀ s, (o r).good s

/-- All slots from time `g` on are good. -/
def Healthy (o : Runs → Outcome V B) (r : Runs) (g : Int) : Prop :=
  ∀ s : Nat, g ≤ 4 * s → (o r).good s

/-- Of any `i + 1` slots in a row, one has a sole proposer that is honest and awake. The draw of a
run says which slots have one. -/
def Lucky : Luck (system Rules o) Nat := fun led i _ _ => ∀ s, ∃ j ≤ i, led (s + j)

/-- An outage after slot `m` and before slot `e`, with good slots after it. The time `T` is at least
`k + 1` slots earlier. -/
def Out (o : Runs → Outcome V B) (k life : Nat) (r : Runs) (T b₀ b₁ : Int) : Prop :=
  ∃ m e : Nat, (o r).Outage k life m e ∧ (∀ i ≥ e, (o r).good i) ∧
    T + 4 * (k + 1) ≤ 4 * m + 6 ∧ b₀ = 4 * m + 6 ∧ b₁ = 4 * e + 6

/-- How fast the chain is. -/
def pace (life : Nat) : Pace Nat := ⟨fun i => 4 * i + 12, fun _ => 8 * life + 8, 0⟩

/-- **The answer to the generic problem**: the chain serves an available ledger that recovers from
any disturbance, and a stable one that lasts through an outage. -/
def Solves (Rules : Runs → Prop) (o : Runs → Outcome V B) (k life : Nat) : Prop :=
  (system Rules o).Promises .available (GoesOn (Sleepy o) Lucky (pace life)) ∧
    (system Rules o).Promises .available (SafeAgain (Healthy o) Lucky (pace life)) ∧
    (system Rules o).Promises .available (LiveAgain (Healthy o) Lucky (pace life)) ∧
    (system Rules o).Promises .stable (Lasts (Out o k life) 0)

end Consensus.Layers.Chain
end

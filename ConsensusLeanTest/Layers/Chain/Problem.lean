module
public import ConsensusLeanTest.Layers.Chain.Claims
public import ConsensusLeanTest.Layers.Generic.Correct

@[expose] public section

/-! # The chain as an answer to the generic problem

A ledger is the set of blocks that a node confirms. A slot lasts 4 message delays, and slot `s` is
confirmed at time `4 * s + 6`. The chain serves one ledger, both as the available and as the
stable one.

What the chain is asked to order is given from outside (`Intake`): items, which blocks add them,
what users gave each node, and what each node has. An item is owed once users gave it to a node
that was honest and awake. Two things get it into a block, and they are kept apart. That a proposer
includes what it has, and nothing else, is a rule of the chain (`Includes`): a protocol whose
proposers include nothing breaks it. That an item reaches the proposer is a fact about the network
in a good slot (`Reaches`), which the chain assumes with the rest of a good slot and does not make
happen. -/

namespace Consensus.Layers.Chain

variable {V B Runs Item : Type} [PartialOrder B]

/-- **What the chain is asked to order.** None of it says what the protocol did. -/
structure Intake (V B Runs Item : Type) where
  /-- The items that a block adds. -/
  txs : B → Set Item
  /-- The items that users gave a node during a slot, while it was honest and awake. -/
  asked : Runs → V → Nat → Set Item
  /-- The items that a node has at the start of a slot, from users or from other nodes. -/
  has : Runs → V → Nat → Set Item

/-- **The rule of inclusion**, for the proposals that honest and awake nodes made for each slot
(`made`). The new block, or a block below it, holds every item that the proposer has at the start of
the slot. The block adds no other, and the proposer has only what users gave some node before. An
item that a faulty node made up counts as one from a user. Genesis has none. -/
structure Includes (made : Runs → Nat → Set (V × Proposal V B)) (I : Intake V B Runs Item)
    (r : Runs) : Prop where
  given : ∀ s p Q, (p, Q) ∈ made r (s + 1) → ∀ x ∈ I.has r p (s + 1), ∃ s₀ ≤ s, ∃ v,
    x ∈ I.asked r v s₀
  all : ∀ s p Q, (p, Q) ∈ made r (s + 1) → ∀ x ∈ I.has r p (s + 1), ∃ C ≤ Q.block, x ∈ I.txs C
  only : ∀ s p Q, (p, Q) ∈ made r (s + 1) → I.txs Q.block ⊆ I.has r p (s + 1)
  genesis : ∀ C, (∀ D, C ≤ D) → I.txs C = ∅

/-- **Items reach everybody in slot `s`.** What users gave some node in an earlier slot, every node
that is awake in slot `s` has at the start of the next, and so does the next slot's proposer, who
may then fall asleep. A fact about the network, not a rule: it belongs to a good slot. -/
def Reaches (o : Runs → Outcome V B) (I : Intake V B Runs Item) (r : Runs) (s : Nat) : Prop :=
  ∀ s₀ < s, ∀ v, ∀ x ∈ I.asked r v s₀, ∀ u, u ∈ (o r).awake s ∨ (∃ Q, (o r).onlyLeader s u Q) →
    x ∈ I.has r u (s + 1)

/-- The chain of the levels with these runs, rules and outcomes, as a system. A run ends at the time
`r.2`, and slot `s` belongs to it if it is confirmed by then. The rules go on, but nothing is asked
of later slots, and nobody reads. The draw says for each slot `s` whether slot `s + 1` has a sole
proposer that is honest and awake. Slot 0 has none. -/
def system (Rules : Runs → Prop) (o : Runs → Outcome V B)
    (made : Runs → Nat → Set (V × Proposal V B)) (I : Intake V B Runs Item) :
    System V (Set B) Item where
  Run := Runs × Nat
  Rules r := Rules r.1 ∧ Includes made I r.1
  broken _ := False
  shown r :=
    { ledgers := ⟨(· ⊆ ·), fun l x => ∃ C ∈ l, x ∈ I.txs C, fun l => ∀ C ∈ l, ∀ D ∈ l, OneChain C D⟩
      occurs := fun s => 4 * s + 6 ≤ r.2
      time := fun s => 4 * s + 6
      lasts := fun t => t ≤ r.2
      last := fun t => ((t - 6) / 4).toNat
      delay := 1
      honest := fun v t => 6 ≤ t ∧ v ∈ (o r.1).awake ((t - 6) / 4).toNat
      ready := fun v t => 6 ≤ t ∧ v ∈ (o r.1).awake ((t - 6) / 4).toNat
      offered := fun x t => ∃ (s : Nat) (v : V), (4 * (s + 1) : Int) ≤ t ∧ x ∈ I.asked r.1 v s }
  read := fun
    | .final => none
    | _ => some fun r v s => {C | (o r.1).confirms v s C}
  Draw := Nat → Prop
  draw r := fun s => ∃ p Q, (o r.1).onlyLeader s p Q
  reached _ t := t

/-- An item that a faulty node put into a block that the node reads: no honest node proposed this
block by then. -/
def Planted (o : Runs → Outcome V B) (made : Runs → Nat → Set (V × Proposal V B))
    (I : Intake V B Runs Item) (r : Runs) (v : V) (s : Nat) (x : Item) : Prop :=
  ∃ C, (o r).confirms v s C ∧ x ∈ I.txs C ∧ ∀ s' < s, ∀ p Q, (p, Q) ∈ made r (s' + 1) → Q.block ≠ C

/-- All slots are good, also for items. -/
def Sleepy (o : Runs → Outcome V B) (I : Intake V B Runs Item) (r : Runs × Nat) : Prop :=
  ∀ s, 4 * s + 6 ≤ r.2 → (o r.1).good s ∧ Reaches o I r.1 s

/-- All slots from time `g` on are good, also for items. -/
def Healthy (o : Runs → Outcome V B) (I : Intake V B Runs Item) (r : Runs × Nat) (g : Int) : Prop :=
  ∀ s, 4 * s + 6 ≤ r.2 → g ≤ 4 * s → (o r.1).good s ∧ Reaches o I r.1 s

/-- Of any `i + 1` slots in a row that start between time `a` and time `b`, one has a sole proposer
that is honest and awake. Slot `s + 1` starts at time `4 * (s + 1)`. -/
def Lucky : Luck (Nat → Prop) Nat :=
  ⟨fun led i a b => ∀ s : Nat, a ≤ 4 * (s + 1) → (4 * (s + i + 1) : Int) ≤ b → ∃ j ≤ i, led (s + j),
    fun h ha hb s h1 h2 => h s (ha.trans h1) (h2.trans hb)⟩

/-- The slots without a sole proposer that is honest and awake, by the time at which they start. -/
def Missed (led : Nat → Prop) (duty : Int) : Prop := ∃ s : Nat, duty = 4 * (s + 1) ∧ ¬ led s

/-- An outage from slot `m` to slot `e`, with good slots after it. The network may fail from the
moment when the votes of slot `m` have arrived until those of slot `e` are cast. The time `T` is at
least `k + 1` slots before slot `m` is confirmed. -/
def Out (o : Runs → Outcome V B) (k life : Nat) (r : Runs × Nat) (T b₀ b₁ : Int) : Prop :=
  ∃ m e : Nat, (o r.1).Outage k life m e ∧ (∀ i ≥ e, 4 * i + 6 ≤ r.2 → (o r.1).good i) ∧
    T + 4 * (k + 1) ≤ 4 * m + 6 ∧ b₀ = 4 * m + 2 ∧ b₁ = 4 * e + 1

/-- **Every outage of at most `4 * life - 5` delays is covered**, whenever it starts, also between
two delays: it lies in one of the outages above. These are today's numbers. What was read `4 * k +
6` delays before the outage is early enough, and the first good slot is confirmed at most 9 delays
after it. `Δ` is a delay in units of time. -/
def Covers (k life : Nat) : Prop := ∀ Δ T b₀ b₁ : Int, 0 < Δ → 2 * Δ ≤ b₀ → b₀ ≤ b₁ →
  T + (4 * k + 6) * Δ ≤ b₀ → b₁ ≤ b₀ + (4 * life - 5) * Δ →
    ∃ m e : Nat, (4 * m + 2) * Δ ≤ b₀ ∧ b₁ ≤ (4 * e + 1) * Δ ∧ m < e ∧ e ≤ m + life ∧
      T + 4 * (k + 1) * Δ ≤ (4 * m + 6) * Δ ∧ (4 * e + 6) * Δ ≤ b₁ + 9 * Δ

/-- How fast the chain is. After an outage, the first good slot is confirmed 5 delays after its
votes are cast. -/
def pace (life : Nat) : Pace Nat := ⟨fun i => 4 * i + 12, fun _ _ => 8 * life + 8, 5⟩

/-- **The answer to the generic problem**: the chain serves an available ledger, and a stable one
that lasts through an outage. If the level `recovers`, the available ledger is safe and live again
after any disturbance. What a node reads users gave to a node before, or a faulty node put it in. -/
structure Solves (Rules : Runs → Prop) (o : Runs → Outcome V B)
    (made : Runs → Nat → Set (V × Proposal V B)) (I : Intake V B Runs Item) (k life : Nat)
    (recovers : Prop := True) : Prop where
  serves : (system Rules o made I).Serves .available ∧ (system Rules o made I).Serves .stable
  cutShort : (system Rules o made I).CutShort
  sound : ∀ r, (system Rules o made I).Rules r → ((system Rules o made I).shown r).Sound
  noneInvented : ∀ s, (system Rules o made I).Always s
    fun r f => ((system Rules o made I).shown r).NoneInvented (Planted o made I r.1) f
  goesOn : (system Rules o made I).Promises .available (GoesOn (Sleepy o I) Lucky (pace life))
  lasts : (system Rules o made I).Promises .stable (Lasts .available (Out o k life) 5)
  safeAgain : recovers →
    (system Rules o made I).Promises .available (SafeAgain (Healthy o I) Lucky (pace life))
  liveAgain : recovers →
    (system Rules o made I).Promises .available (LiveAgain (Healthy o I) Lucky (pace life))

/-- **The situations of the chain occur**, each on a run that follows the rules and in which a new
item is owed to a reader. Without this `Solves` may be empty. At pace 0 every slot has to be led, so
only at higher paces the runs also go past a slot that is not. `Check/Occurs` shows it by runs of
the paper level. -/
structure Occurs (Rules : Runs → Prop) (o : Runs → Outcome V B)
    (made : Runs → Nat → Set (V × Proposal V B)) (I : Intake V B Runs Item) (k life : Nat)
    (recovers : Prop := True) : Prop where
  goesOn : ∀ i, GoesOn.Occurs (system Rules o made I) (Sleepy o I) Lucky (pace life) .available i
  goesOnPast : ∀ i, 1 ≤ i →
    GoesOn.OccursPast (system Rules o made I) (Sleepy o I) Lucky (pace life) Missed .available i
  lasts : Lasts.Occurs (system Rules o made I) (Out o k life) 5 .stable
  liveAgain : recovers → ∀ i g, 0 ≤ g →
    LiveAgain.Occurs (system Rules o made I) (Healthy o I) Lucky (pace life) .available i g
  liveAgainPast : recovers → ∀ i g, 1 ≤ i → 0 ≤ g →
    LiveAgain.OccursPast (system Rules o made I) (Healthy o I) Lucky (pace life) Missed .available
      i g

end Consensus.Layers.Chain
end

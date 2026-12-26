module
public import ConsensusLeanTest.Layers.Chain.Claims
public import ConsensusLeanTest.Layers.Generic.Correct

@[expose] public section

/-! # The chain as an answer to the generic problem

A ledger is the set of blocks that a node confirms. A slot lasts 4 message delays, and slot `s` is
confirmed at time `4 * s + 6`. The chain serves one ledger, both as the available and as the
stable one.

Some things come from outside (`Outside`): who is elected to propose in each slot, and what the
chain is asked to order, which is items, the blocks that add them, what users gave each node, and
what each node has. An item is owed once users gave it to a node that was honest and awake.

Two things get an item into a block, and they are kept apart. That who is elected proposes, and that
a proposer includes what it has and nothing else, are rules (`Proposes`, `Includes`): a protocol
whose proposers stay silent or include nothing breaks them. That an item reaches the proposer is a
fact about the network in a good slot (`Reaches`), which the chain assumes with the rest of a good
slot and does not make happen. -/

namespace Consensus.Layers.Chain

variable {V B Runs Item : Type} [PartialOrder B]

/-- **What comes from outside.** None of it says what the protocol did. -/
structure Outside (V B Runs Item : Type) where
  /-- The nodes, honest or not, that are elected to propose in a slot. -/
  elected : Runs → Nat → Set V
  /-- The items that a block adds. -/
  txs : B → Set Item
  /-- The items that users gave a node during a slot, while it was honest and awake. -/
  asked : Runs → V → Nat → Set Item
  /-- The items that a node has at the start of a slot, from users or from other nodes. -/
  has : Runs → V → Nat → Set Item

/-- **The rule of proposing.** `made` are the proposals that honest and awake nodes made for each
slot. Who is elected for slot `s + 1`, honest and awake, makes one, and no other honest node does.
If nobody else is elected, it is the only proposer (`onlyLeader`): nodes take proposals only from
who is elected, and an honest proposer sends all the same.

So `onlyLeader` has to say no more than this. A level whose `onlyLeader` also asks something of the
network or of the faults cannot be used here as it is: runs in which that fails would break the
rules, and nothing would be claimed about them. It belongs to a good slot. -/
structure Proposes (o : Runs → Outcome V B) (made : Runs → Nat → Set (V × Proposal V B))
    (I : Outside V B Runs Item) (r : Runs) : Prop where
  proposes : ∀ s, ∀ p ∈ I.elected r (s + 1), p ∈ (o r).awake s → ∃ Q, (p, Q) ∈ made r (s + 1)
  elected : ∀ s p Q, (p, Q) ∈ made r (s + 1) → p ∈ I.elected r (s + 1)
  only : ∀ s p Q, I.elected r (s + 1) = {p} → p ∈ (o r).awake s → (p, Q) ∈ made r (s + 1) →
    (o r).onlyLeader s p Q

/-- **The rule of inclusion**, for the proposals that honest and awake nodes made for each slot
(`made`). The new block, or a block below it, holds every item that the proposer has at the start of
the slot. The block adds no other, and the proposer has only what users gave some node before. An
item that a faulty node made up counts as one from a user. Genesis has none. -/
structure Includes (made : Runs → Nat → Set (V × Proposal V B)) (I : Outside V B Runs Item)
    (r : Runs) : Prop where
  given : ∀ s p Q, (p, Q) ∈ made r (s + 1) → ∀ x ∈ I.has r p (s + 1), ∃ s₀ ≤ s, ∃ v,
    x ∈ I.asked r v s₀
  all : ∀ s p Q, (p, Q) ∈ made r (s + 1) → ∀ x ∈ I.has r p (s + 1), ∃ C ≤ Q.block, x ∈ I.txs C
  only : ∀ s p Q, (p, Q) ∈ made r (s + 1) → I.txs Q.block ⊆ I.has r p (s + 1)
  genesis : ∀ C, (∀ D, C ≤ D) → I.txs C = ∅

/-- **Items reach everybody in slot `s`.** What users gave some node in an earlier slot, every node
that is awake in slot `s` has at the start of the next, and so does the next slot's proposer if it
is one of them. A fact about the network, not a rule: it belongs to a good slot. -/
def Reaches (o : Runs → Outcome V B) (I : Outside V B Runs Item) (r : Runs) (s : Nat) : Prop :=
  ∀ s₀ < s, ∀ v, ∀ x ∈ I.asked r v s₀, ∀ u ∈ (o r).awake s, x ∈ I.has r u (s + 1)

/-- Slot `s + 1` has a sole proposer, and it is honest and awake. A draw says for each slot `s` who
is elected for slot `s + 1`, and which honest nodes are awake. -/
def Led (d : Nat → Set V × Set V) (s : Nat) : Prop := ∃ p ∈ (d s).2, (d s).1 = {p}

/-- The chain of the levels with these runs, rules and outcomes, as a system. -/
def system (Rules : Runs → Prop) (o : Runs → Outcome V B)
    (made : Runs → Nat → Set (V × Proposal V B)) (I : Outside V B Runs Item) :
    System V (Set B) Item where
  Run := Runs
  Rules r := Rules r ∧ Proposes o made I r ∧ Includes made I r
  broken _ _ := False
  shown r :=
    { ledgers := ⟨(· ⊆ ·), fun l x => ∃ C ∈ l, x ∈ I.txs C, fun l => ∀ C ∈ l, ∀ D ∈ l, OneChain C D⟩
      occurs := fun _ => True
      time := fun s => 4 * s + 6
      last := fun t => ((t - 6) / 4).toNat
      delay := 1
      honest := fun v t => 6 ≤ t ∧ v ∈ (o r).awake ((t - 6) / 4).toNat
      ready := fun v t => 6 ≤ t ∧ v ∈ (o r).awake ((t - 6) / 4).toNat
      offered := fun x t => ∃ (s : Nat) (v : V), (4 * (s + 1) : Int) ≤ t ∧ x ∈ I.asked r v s }
  read := fun
    | .final => none
    | _ => some fun r v s => {C | (o r).confirms v s C}
  Draw := Nat → Set V × Set V
  draw r := fun s => (I.elected r (s + 1), (o r).awake s)
  reached _ t := t

/-- An item that a faulty node put into a block that the node reads: no honest node proposed this
block by then. -/
def Planted (o : Runs → Outcome V B) (made : Runs → Nat → Set (V × Proposal V B))
    (I : Outside V B Runs Item) (r : Runs) (v : V) (s : Nat) (x : Item) : Prop :=
  ∃ C, (o r).confirms v s C ∧ x ∈ I.txs C ∧ ∀ s' < s, ∀ p Q, (p, Q) ∈ made r (s' + 1) → Q.block ≠ C

/-- All slots that are confirmed by time `t` are good, also for items. -/
def Sleepy (o : Runs → Outcome V B) (I : Outside V B Runs Item) (r : Runs) (t : Int) : Prop :=
  ∀ s : Nat, 4 * s + 6 ≤ t → (o r).good s ∧ Reaches o I r s

/-- Those that start at time `g` or later are good, also for items. -/
def Healthy (o : Runs → Outcome V B) (I : Outside V B Runs Item) (r : Runs) (g t : Int) : Prop :=
  ∀ s : Nat, 4 * s + 6 ≤ t → g ≤ 4 * s → (o r).good s ∧ Reaches o I r s

/-- Of any `i + 1` slots in a row that start between time `a` and time `b`, one has a sole proposer
that is honest and awake. Slot `s + 1` starts at time `4 * (s + 1)`. -/
def Lucky : Luck (Nat → Set V × Set V) Nat :=
  ⟨fun d i a b => ∀ s : Nat, a ≤ 4 * (s + 1) → (4 * (s + i + 1) : Int) ≤ b → ∃ j ≤ i, Led d (s + j),
    fun h ha hb s h1 h2 => h s (ha.trans h1) (h2.trans hb)⟩

/-- The slots for which nobody is elected who is honest and awake, by the time at which they
start. -/
def Missed (d : Nat → Set V × Set V) (duty : Int) : Prop :=
  ∃ s : Nat, duty = 4 * (s + 1) ∧ ∀ p ∈ (d s).1, p ∉ (d s).2

/-- An outage from slot `m` to slot `e`, with good slots after it, as far as they are confirmed by
time `t`. The network may fail from the moment when the votes of slot `m` have arrived until those
of slot `e` are cast. The time `T` is at least `k + 1` slots before slot `m` is confirmed. -/
def Out (o : Runs → Outcome V B) (k life : Nat) (r : Runs) (T b₀ b₁ t : Int) : Prop :=
  ∃ m e : Nat, (o r).Outage k life m e ∧ (∀ i : Nat, e ≤ i → 4 * i + 6 ≤ t → (o r).good i) ∧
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
after any disturbance. What a node reads users gave to a node before, or a faulty node put it in.
The situations may end earlier, and a healthy run may start later. -/
structure Solves (Rules : Runs → Prop) (o : Runs → Outcome V B)
    (made : Runs → Nat → Set (V × Proposal V B)) (I : Outside V B Runs Item) (k life : Nat)
    (recovers : Prop := True) : Prop where
  serves : (system Rules o made I).Serves .available ∧ (system Rules o made I).Serves .stable
  sound : ∀ r, (system Rules o made I).Rules r → ((system Rules o made I).shown r).Sound
  noneInvented : ∀ s, (system Rules o made I).Always s
    fun r f => ((system Rules o made I).shown r).NoneInvented (Planted o made I r) f
  sleepyEnds : (system Rules o made I).EndsEarlier (Sleepy o I)
  healthyStarts : (system Rules o made I).StartsLater (Healthy o I)
  healthyEnds : ∀ g, (system Rules o made I).EndsEarlier (Healthy o I · g ·)
  outageEnds : ∀ T b₀ b₁, (system Rules o made I).EndsEarlier (Out o k life · T b₀ b₁ ·)
  goesOn : (system Rules o made I).Always .available (GoesOn (Sleepy o I) Lucky (pace life))
  lasts : (system Rules o made I).Always .stable (Lasts .available (Out o k life) 5)
  safeAgain : recovers →
    (system Rules o made I).Always .available (SafeAgain (Healthy o I) Lucky (pace life))
  liveAgain : recovers →
    (system Rules o made I).Always .available (LiveAgain (Healthy o I) Lucky (pace life))

/-- **The situations of the chain occur**, each on a run that follows the rules and in which a new
item is owed to a reader. Without this `Solves` may be empty. At pace 0 every slot has to be led, so
only at higher paces the runs also go past a slot for which a faulty node is elected. `Check/Occurs`
shows it by runs of the paper level. -/
structure Occurs (Rules : Runs → Prop) (o : Runs → Outcome V B)
    (made : Runs → Nat → Set (V × Proposal V B)) (I : Outside V B Runs Item) (k life : Nat)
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

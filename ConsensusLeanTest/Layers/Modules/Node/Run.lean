module
public import ConsensusLeanTest.Layers.Modules.Node.Program

@[expose] public section

/-! # Runs of nodes on a network

The network decides which messages reach which node and when. Honest nodes run the program. -/

namespace Consensus.Layers.Modules.Node

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-- What the program does not decide. -/
structure Net (V B : Type) where
  /-- The honest nodes that are awake at a time. -/
  up : Nat → Set V
  /-- The honest committee members that vote in a slot, and the other members that may vote. -/
  voters : Nat → Set V
  others : Nat → Set V
  /-- The slot's proposer, if it is honest and awake, and the new block that it makes. -/
  proposer : Nat → Option V
  fresh : Nat → B
  /-- The messages that reach a node at a time. -/
  inbox : V → Nat → Set (Msg V B)

noncomputable section

namespace Net

variable (r : Net V B) (c : Code V B)

open Classical in
/-- The state of node `v` after time `n`. A sleeping node does nothing and keeps its state. -/
def state (v : V) : Nat → State V B
  | 0 => if v ∈ r.up 0 then start.step c 0 (r.inbox v 0) else start
  | n + 1 => if v ∈ r.up (n + 1) then (state v n).step c (n + 1) (r.inbox v (n + 1)) else state v n

/-- Awake from the start of the slot until it is confirmed. -/
def awake (s : Nat) : Set V := {v | ∀ n, 4 * s ≤ n → n ≤ 4 * s + 6 → v ∈ r.up n}

/-- The vote of a voter, cast 1 delay into the slot. -/
def vote : Nat → V → B
  | 0, _ => ⊥
  | s + 1, v => (r.state c v (4 * (s + 1) + 1)).ballot c s

/-- The proposal that an honest proposer sends at the start of slot `s + 1`. -/
def proposal (s : Nat) (p : V) : Proposal V B :=
  (r.state c p (4 * (s + 1))).propose c s (r.fresh (s + 1))

/-- **The rules of a run.** They hold whatever the network does. -/
structure Valid : Prop where
  /-- Blocks form a tree, and a block has finitely many ancestors. -/
  tree : ∀ a b c : B, a ≤ c → b ≤ c → OneChain a b
  finite : ∀ X : B, {Y | Y ≤ X}.Finite
  /-- Who votes or proposes in a slot was awake in the one before. -/
  joined : ∀ s, r.voters (s + 1) ⊆ r.awake s
  leads : ∀ s p, r.proposer (s + 1) = some p → p ∈ r.awake s
  /-- Only members vote, not before it is time, and nobody can forge the vote of a voter. -/
  votes : ∀ v n x s X, .vote x s X ∈ r.inbox v n → 4 * s + 1 ≤ n ∧
    (x ∈ r.voters s ∨ x ∈ r.others s) ∧ (x ∈ r.voters s → X = r.vote c s x)
  /-- Proposals are new blocks on their parent. -/
  proposals : ∀ v n s P, .propose s P ∈ r.inbox v n → P.parent < P.block
  fresh : ∀ s p, r.proposer (s + 1) = some p → (r.proposal c s p).parent < r.fresh (s + 1)

/-- **A good slot**: every message arrives within one delay, until the slot is confirmed, and the
voters outnumber the others. -/
structure Good (s : Nat) : Prop where
  /-- The votes, which are cast 1 delay into the slot. -/
  votes : ∀ x ∈ r.voters s, ∀ v ∈ r.awake s, ∃ n ≤ 4 * s + 2, .vote x s (r.vote c s x) ∈ r.inbox v n
  /-- What reached one awake node reaches all others a delay later, because nodes pass it on. -/
  relay : ∀ v ∈ r.awake s, ∀ w ∈ r.awake s, ∀ d, 2 ≤ d → d ≤ 5 → ∀ x X,
    (∃ n, 4 * s ≤ n ∧ n ≤ 4 * s + d ∧ .vote x s X ∈ r.inbox v n) →
      ∃ n, 4 * s ≤ n ∧ n ≤ 4 * s + d + 1 ∧ .vote x s X ∈ r.inbox w n
  /-- The next slot's honest proposal, and no other. -/
  proposal : ∀ p, r.proposer (s + 1) = some p → ∀ v ∈ r.awake s, ∀ P,
    (∃ n, 4 * (s + 1) ≤ n ∧ n ≤ 4 * (s + 1) + 1 ∧ .propose (s + 1) P ∈ r.inbox v n) ↔
      P = r.proposal c s p
  majority : c.size s (r.others s) < c.size s (r.voters s)

/-- **An outage** in the slots strictly between `m` and `e`. Whoever counts as a voter from slot
`m + 1` to slot `e` was awake in the slots `m - keep` to `m`. -/
structure Outage (m e : Nat) : Prop where
  before : ∀ i ≤ m, r.Good c i
  after : ∀ i, e ≤ i → r.Good c i
  short : m < e ∧ e ≤ m + c.life
  stayed : ∀ s, m < s → s ≤ e → ∀ v ∈ r.voters s, ∀ i, m ≤ i + c.keep → i ≤ m → v ∈ r.awake i

/-- Slot `s` is in a calm period that began in slot `g`: all slots are good from `g` on, and if not
all slots were good, `s` is late enough for old locks to have expired. -/
def Calm (g s : Nat) : Prop :=
  (∀ i, g ≤ i → r.Good c i) ∧ (g = 0 ∨ g + (c.keep + c.life - 2) ≤ s)

end Net

/-- What users see: what a node confirms after a slot. -/
def system (c : Code V B) : System V Nat B B where
  Run := {r : Net V B // r.Valid c}
  out
    | .final => none
    | _ => some fun r v s => (r.1.state c v (4 * s + 6)).Confirms c s
  has C X := X ≤ C

/-- **The terms**: those of the paper level, in terms of messages. The readers are nodes that were
awake from the start of the slot until it is confirmed. -/
def terms (c : Code V B) : Terms (system c) where
  honest r v s := v ∈ r.1.awake s
  agree _ r v s w s' := v ∈ r.1.awake s ∧ w ∈ r.1.awake s' ∧
    ((∃ g, r.1.Calm c g s ∧ r.1.Calm c g s') ∨
      ∃ m e, r.1.Outage c m e ∧ s + c.keep + 1 ≤ m ∧ m < s' ∧ s' < e ∧
        ∀ i, m ≤ i + c.keep → i ≤ m → w ∈ r.1.awake i)
  keep _ r v s w s' := v ∈ r.1.awake s ∧ w ∈ r.1.awake s' ∧ s < s' ∧ ∃ g, r.1.Calm c g s
  survive r v s w s' := v ∈ r.1.awake s ∧ w ∈ r.1.awake s' ∧
    ∃ m e, r.1.Outage c m e ∧ s + c.keep + 1 ≤ m ∧ e ≤ s'
  due _ r X v t := v ∈ r.1.awake t ∧ ∃ g s, t = s + 1 ∧ r.1.Calm c g s ∧
    (∃ p, r.1.proposer (s + 1) = some p) ∧ X = r.1.fresh (s + 1)

end

end Consensus.Layers.Modules.Node
end

module
public import ConsensusLeanTest.Layers.Chain.Claims
public import ConsensusLeanTest.Layers.Combined.TodayLocks
public import ConsensusLeanTest.Layers.Framed.Level
public import ConsensusLeanTest.Layers.Node.KeeperWith
public import ConsensusLeanTest.Layers.Node.Machine
public import ConsensusLeanTest.Layers.TwoProposers.Ballot

@[expose] public section

/-! # Today's Goldilocks, as nodes run it

Nodes with messages and blocks, today's locks, limits from finality, and today's walk. A node is
given no limits. It reads them off the blocks that it has, each time that it proposes, votes or
counts. Votes are counted by number.

Left out: optimistic locks, weights, and that a node may vote early for a proposal. -/

namespace Consensus.Layers.TodayNode

open Chain Finality Framed Node

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-! ## What blocks say -/

/-- What anybody can read off a chain, which is named by its last block. -/
structure Text (V B : Type) where
  record : Record V B
  /-- The pair that the chain has justified last. -/
  justified : B → Option (Nat × B)
  /-- Decides between blocks that count the same. -/
  rank : B → Nat

/-- **Every chain is valid.** The blocks of `B` are the valid ones: nodes refuse all others. -/
structure Text.Valid (x : Text V B) : Prop where
  rules : x.record.Rules (twoThirds V B)
  grows : ∀ a b, a ≤ b → x.record.height a ≤ x.record.height b
  justifies : ∀ b h J, x.justified b = some (h, J) → J ≤ b ∧ x.record.height J = h ∧
    Record.Passed (twoThirds V B) (x.record.leaving b) (h, J)
  ranks : x.rank.Injective
  finite : ∀ b : B, {a | a ≤ b}.Finite

open Classical in
/-- **A node gets a block.** It refuses a block if it lacks one below it, or if the block does not
extend its root. Else it takes the pair that the block justified, if this extends the root and is
newer. Then it moves its root to the block that the new one finalized, if this extends the root, is
part of the justified block, and leaves a place where the head may stop. -/
noncomputable def learn (x : Text V B) (K : Known B) (b : B) : Known B :=
  if b ∈ K.chains ∨ ¬ (∀ a < b, a ∈ K.chains) ∨ ¬ K.root ≤ b then K else
    let K := { K with chains := insert b K.chains }
    let K := { K with justified :=
      if ∃ p, x.justified b = some p ∧ K.root ≤ p.2 ∧ ∀ q, K.justified = some q →
        q.1 < p.1 ∨ q.1 = p.1 ∧ x.rank q.2 < x.rank p.2 then x.justified b else K.justified }
    match x.record.final b with
    | none => K
    | some p => if K.root < p.2 ∧ (∃ q, K.justified = some q ∧ p.2 ≤ q.2) ∧
        ∃ W ∈ (K.limits x.record).stop, p.2 ≤ W then { K with root := p.2 } else K

/-! ## A node -/

inductive Msg (V B : Type) where
  | vote (s : Nat) (x : V) (X : B)
  | offer (s : Nat) (Q : Proposal V B)

/-- The parts of the level. -/
structure Parts (V B : Type) where
  text : Text V B
  keeper : KeeperWith (Limits B) V B

/-- **What a node holds.** -/
structure State (P : Parts V B) where
  /-- The votes of the current slot and of the last, each with its delay after the slot's start. -/
  current : Set ((V × B) × Nat)
  last : Set ((V × B) × Nat)
  offers : Set (Proposal V B)
  /-- The node has been awake since this time. -/
  since : Nat
  result : Option B
  /-- The votes of the last slot that it uses in the current one. -/
  used : Look V B
  locks : P.keeper.State
  /-- Its blocks, and what it knows of finality from them. -/
  known : Known B
  /-- When it got each block. -/
  came : B → Nat

namespace State

variable {P : Parts V B} (n : State P)

/-- **The limits of the node**, read off its blocks. -/
def limits : Limits B := n.known.limits P.text.record

/-- The votes of the last slot, `s`, that the node had after `d` delays, and those of them whose
block it had by then too. -/
def had (s d : Nat) : Look V B where
  all := by' n.last d
  resolved := {x ∈ by' n.last d | x.2 ∈ n.known.chains ∧ n.came x.2 ≤ 4 * s + d}
  time := 4 * s + d

def turn : State P := { n with last := n.current, current := ∅, offers := ∅ }

open Classical in
/-- The node gets blocks at time `t`, one after the other. -/
noncomputable def getBlocks (t : Nat) (bs : List B) : State P :=
  bs.foldl (fun n b => let K := learn P.text n.known b
    { n with known := K, came := if b ∈ K.chains ∧ b ∉ n.known.chains then
        Function.update n.came b t else n.came }) n

def hear (s d : Nat) (M : Set (Msg V B)) : State P :=
  { n with
    current := n.current ∪ {y | .vote s y.1.1 y.1.2 ∈ M ∧ y.2 = d}
    last := n.last ∪ {y | ∃ s', s = s' + 1 ∧ .vote s' y.1.1 y.1.2 ∈ M ∧ y.2 = d + 4}
    offers := n.offers ∪ {Q | .offer s Q ∈ M} }

/-- The proposals that count: the node has their block. -/
def open' : Set (Proposal V B) := {Q ∈ n.offers | Q.block ∈ n.known.chains}

/-- **The votes of slot `s` that the node uses in slot `s + 1`**: those that it had after 3 delays,
and those that the only proposal lists, if it has the vote or has seen two others of its sender. A
listed vote supports a block only if the proposer had the block and the node has it too. -/
def view (s : Nat) : Look V B :=
  let taken := {x | ∃ Q, n.open' = {Q} ∧ x ∈ Q.votes.all ∧
    (x ∈ by' n.last 5 ∨ x.1 ∈ votedTwice (by' n.last 5))}
  { all := (n.had s 3).all ∪ taken
    resolved := (n.had s 3).resolved ∪
      {x ∈ taken | ∃ Q, n.open' = {Q} ∧ x ∈ Q.votes.resolved ∧ x.2 ∈ n.known.chains}
    time := 4 * s + 5 }

/-- **The vote domain** in slot `s + 1`: the blocks that the node had after 3 delays of slot `s`,
and those up to a proposal. -/
def domain (s : Nat) : Set B := {C ∈ n.known.chains | n.came C ≤ 4 * s + 3 ∨
  ∃ Q ∈ n.open', C ≤ Q.block}

/-- **The head** for these votes, from the highest of these locks: today's walk inside the limits
`l`. Who voted twice counts for every block. -/
def IsHead (P : Parts V B) (l : Limits B) (s : Nat) (locks : Set B) (S : Look V B) (H : B) : Prop :=
  (byScore (fun _ A => A.ncard) P.text.rank l.cross l.stop s S).IsEnd (insert l.root locks) H

/-- Before it votes in slot `s + 1`, the node settles its votes and moves its locks, for good. -/
def settle (s : Nat) : State P :=
  { n with used := n.view s, locks := P.keeper.move n.locks n.limits s (n.view s) }

open Classical in
/-- **The count of slot `j`**: the highest block at or above the root with a majority, or the root.
Support must have come within 2 delays, with its block, and all votes heard within 6 count. -/
noncomputable def count (j : Nat) : State P :=
  let early := (n.had j 2).resolved
  let all := (n.had j 6).all
  let found := {C | C ≤ n.limits.root ∨ ∃ D, C ≤ D ∧ n.limits.root ≤ D ∧
    Majority (fun _ A => A.ncard) j early all D}
  let R := if h : ∃ R, IsGreatest found R then some h.choose else none
  { n with
    result := R
    locks := P.keeper.write n.locks n.limits j ⟨early, all, R⟩ }

/-- **A restart** loses the votes and the results. It keeps the blocks and the locks. -/
def wake (t : Nat) : State P :=
  ⟨∅, ∅, ∅, t, none, full ∅ t, P.keeper.restart n.locks, n.known, n.came⟩

open Classical in
/-- **What a node does at time `t`.** One delay into a slot it settles, and another delay later it
counts the slot before, if it was awake since that slot began. -/
noncomputable def act (t : Nat) (bs : List B) (M : Set (Msg V B)) : State P :=
  let n := if t % 4 = 0 then n.turn else n
  let n := (n.getBlocks t bs).hear (t / 4) (t % 4) M
  if 1 ≤ t / 4 ∧ n.since ≤ 4 * (t / 4 - 1) then
    if t % 4 = 1 then n.settle (t / 4 - 1)
    else if t % 4 = 2 then n.count (t / 4 - 1) else n
  else n

/-- A head to vote for in slot `s + 1`: the node looks only in its vote domain. -/
def IsVoteHead (s : Nat) (H : B) : Prop :=
  IsHead P (n.limits.inside (n.domain s)) s (P.keeper.binds n.locks s) n.used H

/-- **Voting** in slot `s + 1`, once it has settled: for a proposal that sits on the head, and for
the head if there is none. -/
def MayVote (v : V) (s : Nat) (X : B) : Prop :=
  ∃ H, n.IsVoteHead s H ∧ twoProposals.picks (s + 1) v (n.open') H X

/-- **Proposing** in slot `s + 1`, with all votes that it has. Its locks move only for this. -/
def MayPropose (s : Nat) (Q : Proposal V B) : Prop :=
  Q.votes = n.had s 4 ∧ Q.parent < Q.block ∧ let locks := P.keeper.move n.locks n.limits s Q.votes
    IsHead P n.limits s (P.keeper.binds locks s) Q.votes Q.parent

/-- **Confirming**, after the count of slot `s`: what the result extends and no lock is against. -/
def Confirms (s : Nat) (C : B) : Prop :=
  (∃ R, n.result = some R ∧ C ≤ R) ∧ ∀ X ∈ P.keeper.binds n.locks s, OneChain C X

/-- **Voting for finality** in slot `s`: to leave the height `h` of a block `C` of its chain, with
the block `T` with which that chain entered the height. `C` lies below a lock that the node holds,
also one that binds no vote yet, or is its root. -/
def MaySign (s h : Nat) (T : B) : Prop := ∃ C ∈ n.limits.cross,
  ((∃ L ∈ P.keeper.holds n.locks s, C ≤ L.block) ∨ C = n.known.root) ∧
    P.text.record.height C = h ∧ IsLeast {A | A ≤ C ∧ P.text.record.height A = h} T

end State

/-! ## A run -/

/-- What happens. -/
structure Run (P : Parts V B) where
  /-- The validators that are honest throughout. Their nodes may sleep. -/
  honest : Set V
  /-- The node is honest and awake at the time. -/
  up : V → Nat → Prop
  voters : Nat → Set V
  others : Nat → Set V
  vote : Nat → V → B
  leaders : Nat → Set (V × Proposal V B)
  /-- The votes for finality that a node signs at a time. -/
  signs : V → Nat → Set (Nat × B)
  /-- **The network**: the blocks, in their order, and the messages that reach a node at a time. -/
  blocks : V → Nat → List B
  arrives : V → Nat → Set (Msg V B)
  state : V → Nat → State P

namespace Run

variable {P : Parts V B} (r : Run P)

/-- The nodes that are up from the start of the slot until it is counted. -/
def awake (s : Nat) : Set V := {v | ∀ t, 4 * s ≤ t → t ≤ 4 * s + 6 → r.up v t}

/-- A node that has nothing but genesis. -/
def fresh : State P := ⟨∅, ∅, ∅, 0, none, full ∅ 0, P.keeper.init, ⟨{⊥}, ⊥, none⟩, fun _ => 0⟩

/-- **The rules**, first those that each node follows itself. -/
structure Follows : Prop where
  first : ∀ v, r.state v 0 = fresh.act 0 (r.blocks v 0) (r.arrives v 0)
  next : ∀ v t, r.up v t → r.up v (t + 1) →
    r.state v (t + 1) = (r.state v t).act (t + 1) (r.blocks v (t + 1)) (r.arrives v (t + 1))
  wakes : ∀ v t, ¬ r.up v t → r.up v (t + 1) → r.state v (t + 1) =
    ((r.state v t).wake (t + 1)).act (t + 1) (r.blocks v (t + 1)) (r.arrives v (t + 1))
  sleeps : ∀ v t, ¬ r.up v (t + 1) → r.state v (t + 1) = r.state v t
  start : ∀ v ∈ r.voters 0, r.vote 0 v = ⊥
  votes : ∀ s, ∀ v ∈ r.voters (s + 1), v ∈ r.awake s ∧
    (r.state v (4 * (s + 1) + 1)).MayVote v s (r.vote (s + 1) v)
  proposes : ∀ s p Q, (p, Q) ∈ r.leaders (s + 1) → p ∈ r.awake s ∧
    (r.state p (4 * (s + 1))).MayPropose s Q
  signed : ∀ u ∈ r.honest, ∀ t, ∀ p ∈ r.signs u t, r.up u t ∧
    (r.state u t).MaySign (t / 4) p.1 p.2
  /-- **What is assumed of messages**: only members vote, and signatures are not forged. -/
  genuine : ∀ v t s x X, .vote s x X ∈ r.arrives v t →
    (x ∈ r.voters s ∨ x ∈ r.others s) ∧ (x ∈ r.voters s → X = r.vote s x)
  /-- A block brings a vote for finality of an honest validator only after it was signed. -/
  unforged : ∀ v t, ∀ b ∈ r.blocks v t, ∀ u ∈ r.honest, ∀ p, (u, p) ∈ P.text.record.leaving b →
    ∃ t' < t, p ∈ r.signs u t'
  /-- A proposal is a new block on its parent, and comes with this block. -/
  offers : ∀ v t s Q, .offer s Q ∈ r.arrives v t → Q.parent < Q.block ∧ Q.block ∈ r.blocks v t

/-- The votes of slot `s` that node `v` had after `d` delays, for `d` up to 6: they are read off
its state at the end of these delays. -/
def got (v : V) (s d : Nat) : Look V B :=
  let n := r.state v (4 * s + d)
  if d < 4 then ⟨by' n.current d, {x ∈ by' n.current d | x.2 ∈ n.known.chains}, 4 * s + d⟩
  else n.had s d

/-- **A slot on time.** -/
structure OnTime (s : Nat) : Prop where
  /-- The votes arrive. -/
  votes : ∀ x ∈ r.voters s, ∀ v ∈ r.awake s, (x, r.vote s x) ∈ (r.got v s 2).all
  /-- And so do their blocks, unless the node's root is against them. -/
  blocks : ∀ x ∈ r.voters s, ∀ v ∈ r.awake s, let K := (r.state v (4 * s + 2)).known
    K.root ≤ r.vote s x → r.vote s x ∈ K.chains
  majority : (r.others s).ncard < (r.voters s).ncard

/-- **A good slot**, from its votes to its count. No node need get a block that its root is
against, so a slot can be good although a node lacks an old side branch, or has a root that
conflicts with that of another node. -/
structure Good (s : Nat) : Prop extends r.OnTime s where
  /-- The blocks that one awake node has, all have a delay later, unless their root is against
  it. -/
  relayed : ∀ v ∈ r.awake s, ∀ w ∈ r.awake s, ∀ d, 2 ≤ d → d ≤ 5 →
    ∀ b ∈ (r.state v (4 * s + d)).known.chains, let K := (r.state w (4 * s + d + 1)).known
      K.root ≤ b → b ∈ K.chains
  /-- And votes, or two others of the same sender. -/
  relay : ∀ v ∈ r.awake s, ∀ w ∈ r.awake s, ∀ d, 2 ≤ d → d ≤ 5 →
    Backed (r.got v s d).all (r.got w s (d + 1)).all
  /-- The blocks for which voters of earlier slots voted are there after 3 delays, unless the node's
  root is against them. -/
  earlier : ∀ i < s, ∀ x ∈ r.voters i, ∀ v ∈ r.awake s, let K := (r.state v (4 * s + 3)).known
    K.root ≤ r.vote i x → r.vote i x ∈ K.chains
  /-- The next slot's honest proposals are there within a delay, unless the node's root is against
  their block. -/
  proposals : ∀ x ∈ r.leaders (s + 1), ∀ v ∈ r.awake s, let n := r.state v (4 * (s + 1) + 1)
    n.known.root ≤ x.2.block → x.2 ∈ n.open'

/-- The outcome. -/
def outcome : Outcome V B where
  good := r.Good
  onTime := r.OnTime
  awake := r.awake
  voters := r.voters
  vote := r.vote
  confirms v s C := v ∈ r.awake s ∧ (r.state v (4 * s + 6)).Confirms s C
  onlyLeader s p Q := r.leaders (s + 1) = {(p, Q)} ∧
    ∀ v ∈ r.awake s, (r.state v (4 * (s + 1) + 1)).open' ⊆ {Q}
  hasHead v s := v ∈ r.awake s → ∃ H, (r.state v (4 * (s + 1) + 1)).IsVoteHead s H

/-- **Finality never leaves the confirmed chain**, on any chain that a node has, also through an
outage, and after it as long as the slots are good. -/
def FinalStays (k : Nat) : Prop := ∀ m e v s C, r.outcome.Outage k k m e → s + k + 1 ≤ m →
  r.outcome.confirms v s C → ∀ n, r.outcome.GoodFrom e n → ∀ u, ∀ t ≤ 4 * n + 6,
    ∀ b ∈ (r.state u t).known.chains, ∀ p, P.text.record.final b = some p → OneChain C p.2

end Run

/-! ## The level -/

/-- **The protocol.** -/
noncomputable def goldilocks (k c : Nat) (committee : Nat → Set V) (x : Text V B) : Parts V B where
  text := x
  keeper := let size := fun _ A => A.ncard
    keeperIn k (Today.locks size committee k c).writes size committee

/-- **What is claimed**: the same as on paper (`Today.Claims`), if more than a third of the
validators are honest and every committee has a member. The output survives an outage if the others
are fewer than half of each committee. Heads and progress need fewer than a third of offenders. -/
def Claims (V B : Type) [PartialOrder B] [OrderBot B] (k c : Nat) : Prop :=
  ∀ (committee : Nat → Set V) (x : Text V B) (r : Run (goldilocks k c committee x)),
    x.Valid → r.Follows → 3 * r.honestᶜ.ncard < 2 * Nat.card V →
      (∀ s, 0 < (committee s).ncard) →
      let few := ∀ s, 2 * (r.others s).ncard < (committee s).ncard
      r.outcome.Safe k 0 ∧ (few → r.outcome.Survives k k ∧ r.FinalStays k) ∧
        (3 * {v | x.record.Offends v}.ncard < Nat.card V →
          r.outcome.Guarantees k k (recovers := False) (outages := few))

end Consensus.Layers.TodayNode
end

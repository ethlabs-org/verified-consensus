module
public import ConsensusLeanLayers.Chain.Claims
public import ConsensusLeanLayers.Combined.Today
public import ConsensusLeanLayers.Node.KeeperWith
public import ConsensusLeanLayers.Node.Machine

@[expose] public section

/-! # Today's Goldilocks, as nodes run it

A node gets blocks and votes one after the other, and each call changes its state. On top of that
it acts once per message delay, if it is awake: it votes, counts, proposes, or signs for finality.
One call here is one call of a handler of today's node.

Time is counted in message delays from 0, and a slot lasts 4. *Step* `t` is what happens after time
`t - 1` and up to time `t`: first the node processes the block that it proposed at time `t - 1`, if
any. Then come the calls, in their order, and last the node acts, at time `t`.

A node is given no limits. It reads them off the blocks that it has. Votes are counted by number.

Left out: weights. Optimistic confirmation is a switch, and it is off here (`Parts.early`). -/

namespace Consensus.Layers.TodayCalls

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
  /-- The slot for which a block was proposed. -/
  slot : B → Nat
  /-- The block as a proposal: on its parent, with the votes of the slot before that it lists. -/
  proposal : B → Proposal V B

/-- **Every chain is valid.** The blocks of `B` are the valid ones: nodes refuse all others.
`enough` says when votes are enough for a block. If nothing is said, it is two thirds of all. -/
structure Text.Valid (x : Text V B) (enough : B → Set V → Prop := twoThirds V B) : Prop where
  rules : x.record.Rules enough
  grows : ∀ a b, a ≤ b → x.record.height a ≤ x.record.height b
  justifies : ∀ b h J, x.justified b = some (h, J) → J ≤ b ∧ x.record.height J = h ∧
    Record.Passed enough (x.record.leaving b) (h, J)
  ranks : x.rank.Injective
  finite : ∀ b : B, {a | a ≤ b}.Finite
  genesis : x.record.leaving ⊥ = ∅ ∧ x.slot ⊥ = 0
  proposes : ∀ b ≠ ⊥, (x.proposal b).block = b ∧ (x.proposal b).parent < b

/-- **A node refuses a block** in slot `s` if it has it already or lacks one below it, or if the
block does not extend its root or is of a later slot. -/
def Refuses (x : Text V B) (K : Known B) (s : Nat) (b : B) : Prop :=
  b ∈ K.chains ∨ ¬ (∀ a < b, a ∈ K.chains) ∨ ¬ K.root ≤ b ∨ s < x.slot b

open Classical in
/-- **A node takes a block.** It goes by the pair that the block justified, if this extends the root
and is newer. Then it moves its root to the block that the new one finalized, if this extends the
root, is part of the justified block, and leaves a place where the head may stop. -/
noncomputable def learn (x : Text V B) (K : Known B) (b : B) : Known B :=
  let K := { K with chains := insert b K.chains }
  let K := { K with justified :=
    if ∃ p, x.justified b = some p ∧ K.root ≤ p.2 ∧ ∀ q, K.justified = some q →
      q.1 < p.1 ∨ q.1 = p.1 ∧ x.rank q.2 < x.rank p.2 then x.justified b else K.justified }
  match x.record.final b with
  | none => K
  | some p => if K.root < p.2 ∧ (∃ q, K.justified = some q ∧ p.2 ≤ q.2) ∧
      ∃ W ∈ (K.limits x.record).stop, p.2 ≤ W then { K with root := p.2 } else K

/-! ## A node -/

/-- The parts of the level. -/
structure Parts (V B : Type) where
  text : Text V B
  keeper : KeeperWith (Limits B) V B
  /-- What a node makes of its locks after each message, from the votes of the slot that it has, if
  it may confirm early (`Optimistic/Nodes`). -/
  early : Option (keeper.State → Limits B → (slot : Nat) → Look V B → keeper.State) := none

/-- **What a node holds.** -/
structure State (P : Parts V B) where
  /-- The votes of each slot, each with the step at which it came. -/
  votes : Nat → Set ((V × B) × Nat)
  /-- Its blocks, and what it knows of finality from them. -/
  known : Known B
  /-- The step at which it got each block. -/
  came : B → Nat
  locks : P.keeper.State
  /-- The step of its last restart. -/
  since : Nat
  /-- The last slot in which it voted, or would have as a member of the committee. -/
  voted : Nat
  /-- What it found in the last slot that it counted. -/
  result : Option B

/-- What reaches a node: a block, a vote of slot `s`, or that it wakes up. Its own votes count
too. -/
inductive Call (V B : Type) where
  | restart
  | block (b : B)
  | vote (s : Nat) (x : V) (X : B)

namespace State

variable {P : Parts V B} (n : State P)

/-- A node that has nothing but genesis. -/
def fresh : State P := ⟨fun _ => ∅, ⟨{⊥}, ⊥, none⟩, fun _ => 0, P.keeper.init, 0, 0, none⟩

/-! ### What it reads -/

/-- **The limits of the node**, read off its blocks. -/
def limits : Limits B := n.known.limits P.text.record

/-- **What the node reads now**, at this time, in the votes of slot `s` that it had after `d`
delays. A vote is resolved if the node had its block by then too, and this block extends its root
now. -/
def had (s d time : Nat) : Look V B where
  all := by' (n.votes s) (4 * s + d)
  resolved := {x ∈ by' (n.votes s) (4 * s + d) |
    (x.2 ∈ n.known.chains ∧ n.came x.2 ≤ 4 * s + d) ∧ n.known.root ≤ x.2}
  time := time

/-- **The proposals that count** in a slot: blocks of the slot that the node has, above its
root. -/
def offers (s : Nat) : Set (Proposal V B) :=
  P.text.proposal '' {b ∈ n.known.chains | n.known.root ≤ b ∧ P.text.slot b = s}

/-- **The votes of slot `s` that the node uses in slot `s + 1`**: those that it had after 3 delays,
and those that the only proposal lists, if it has the vote or has seen two others of its sender. A
listed vote supports a block only if the proposal says so and the node has the block too, above its
root. -/
def view (s : Nat) : Look V B :=
  let seen := by' (n.votes s) (4 * s + 5)
  let taken := {x | ∃ Q, n.offers (s + 1) = {Q} ∧ x ∈ Q.votes.all ∧
    (x ∈ seen ∨ x.1 ∈ votedTwice seen)}
  { all := (n.had s 3 (4 * s + 5)).all ∪ taken
    resolved := (n.had s 3 (4 * s + 5)).resolved ∪
      {x ∈ taken | ∃ Q, n.offers (s + 1) = {Q} ∧ x ∈ Q.votes.resolved ∧ x.2 ∈ n.known.chains ∧
        n.known.root ≤ x.2}
    time := 4 * s + 5 }

/-- **The vote domain** in slot `s + 1`: the blocks that the node had after 3 delays of slot `s`,
and those up to a proposal. -/
def domain (s : Nat) : Set B := {C ∈ n.known.chains | n.came C ≤ 4 * s + 3 ∨
  ∃ Q ∈ n.offers (s + 1), C ≤ Q.block}

/-- **The proposals that it may vote for** in slot `s + 1`: those that its limits do not rule out.
It takes votes from the others too. -/
def open' (s : Nat) : Set (Proposal V B) :=
  {Q ∈ n.offers (s + 1) | Q.block ∈ (n.limits.inside (n.domain s)).cross}

/-- **The head** for these votes, from the highest of these locks: today's walk inside the limits
`l`. Who voted twice counts for every block. -/
def IsHead (P : Parts V B) (l : Limits B) (s : Nat) (locks : Set B) (S : Look V B) (H : B) :
    Prop :=
  (byScore (fun _ A => A.ncard) P.text.rank l.cross l.stop s S).IsEnd (insert l.root locks) H

/-- A head to vote for in slot `s + 1`, once the node has settled its locks: it looks only in its
vote domain. -/
def IsVoteHead (s : Nat) (H : B) : Prop :=
  IsHead P (n.limits.inside (n.domain s)) s (P.keeper.binds n.locks s) (n.view s) H

/-- The node takes part: it is awake since the slot before the one of time `t` began. -/
def Joined (t : Nat) : Prop := 1 ≤ t / 4 ∧ n.since ≤ 4 * (t / 4 - 1)

/-! ### What it does -/

/-- **It settles its vote** in slot `s + 1`: it moves its locks, for good. -/
def settle (s : Nat) : State P :=
  { n with voted := s + 1, locks := P.keeper.move n.locks n.limits s (n.view s) }

open Classical in
/-- **It confirms early**, if the level has a rule for this, until 2 delays into a slot. -/
noncomputable def confirm (t : Nat) : State P :=
  match P.early with
  | none => n
  | some rule => if (t % 4 = 1 ∨ t % 4 = 2) ∧ n.Joined t then
      { n with locks := rule n.locks n.limits (t / 4) (n.had (t / 4) (t % 4) t) } else n

open Classical in
/-- **It votes early** if this is a vote for a proposal: within a delay after slot `s + 1` began,
and as soon as a call makes it possible. If it may confirm early, it tries that first. -/
noncomputable def tryEarly (t : Nat) : State P :=
  let n := n.confirm t
  let s := t / 4 - 1
  let forProposal := ∃ Q ∈ n.open' s, ∃ H, (n.settle s).IsVoteHead s H ∧
    (Q.parent = H ∨ Q.block = H)
  if t % 4 = 1 ∧ n.Joined t ∧ n.voted ≠ s + 1 ∧ forProposal then n.settle s else n

open Classical in
/-- **A call** in step `t`, at a time of slot `(t - 1) / 4`.
* A restart loses the votes and the results. The node keeps its blocks and its locks.
* The node takes a block unless it refuses it.
* It notes a vote of this slot or the last, unless it has it already or has two others of its
sender. -/
noncomputable def take (t : Nat) (n : State P) : Call V B → State P
  | .restart => { (fresh : State P) with
      known := n.known, came := n.came, locks := P.keeper.restart n.locks, since := t }
  | .block b => if Refuses P.text n.known ((t - 1) / 4) b then n else
      { n with known := learn P.text n.known b, came := Function.update n.came b t }.tryEarly t
  | .vote s x X =>
      let seen := by' (n.votes s) t
      if (s = (t - 1) / 4 ∨ s + 1 = (t - 1) / 4) ∧ (x, X) ∉ seen ∧ x ∉ votedTwice seen then
        { n with votes := Function.update n.votes s (insert ((x, X), t) (n.votes s)) }.tryEarly t
      else n.tryEarly t

open Classical in
/-- **The count of slot `j`**: the highest block at or above the root with a majority. If there is
none, the node has no result and writes no lock. Support must have come within 2 delays, with its
block, and all votes heard within 6 count. -/
noncomputable def count (j : Nat) : State P :=
  let early := (n.had j 2 (4 * j + 6)).resolved
  let all := by' (n.votes j) (4 * j + 6)
  let found := {D | n.known.root ≤ D ∧ Majority (fun _ A => A.ncard) j early all D}
  let R := if h : ∃ R, IsGreatest found R then some h.choose else none
  { n with
    result := R
    locks := P.keeper.write n.locks n.limits j ⟨early, all, R⟩ }

open Classical in
/-- **What a node does at time `t`**, if it takes part. One delay after a slot began it votes, if it
has not voted early. Another delay later it counts the slot before. -/
noncomputable def act (t : Nat) : State P :=
  if n.Joined t then
    if t % 4 = 1 ∧ n.voted ≠ t / 4 then n.settle (t / 4 - 1)
    else if t % 4 = 2 then n.count (t / 4 - 1) else n
  else n

/-! ### What it says -/

/-- **Voting** in slot `s + 1`, once it has settled: for a proposal that sits on the head, and for
the head if there is none. -/
def MayVote (v : V) (s : Nat) (X : B) : Prop :=
  ∃ H, n.IsVoteHead s H ∧ twoProposals.picks (s + 1) v (n.open' s) H X

/-- **Proposing** a new block at the start of slot `s + 1`, with all votes that it has. Its locks
move only for this. -/
def MayPropose (s : Nat) (Q : Proposal V B) : Prop :=
  Q = P.text.proposal Q.block ∧ P.text.slot Q.block = s + 1 ∧ Q.parent < Q.block ∧
    Q.votes = n.had s 4 (4 * s + 4) ∧
      let locks := P.keeper.move n.locks n.limits s Q.votes
      IsHead P n.limits s (P.keeper.binds locks s) Q.votes Q.parent

/-- **Confirming**, after the count of slot `s`: what the result extends and no lock is against. A
node without a result confirms its root. -/
def Confirms (s : Nat) (C : B) : Prop :=
  (∃ R, n.result = some R ∧ C ≤ R ∧ ∀ X ∈ P.keeper.binds n.locks s, OneChain C X) ∨
    n.result = none ∧ C ≤ n.known.root

/-- **Voting for finality** in slot `s`: to leave the height `h` of a block `C`, with the block `T`
with which the chain of `C` entered the height. `C` lies below a lock that the node holds, also one
that binds no vote yet, or is its root. -/
def MaySign (s h : Nat) (T : B) : Prop := ∃ C,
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
  /-- The block that a node proposes at a time, if any. -/
  own : V → Nat → Option B
  /-- The votes for finality that a node signs at a time. -/
  signs : V → Nat → Set (Nat × B)
  /-- **The network**: what reaches a node in a step, in its order. -/
  calls : V → Nat → List (Call V B)

namespace Run

variable {P : Parts V B} (r : Run P)

/-- All calls of step `t + 1`: first comes the block that the node itself proposed at time `t`. -/
def step (v : V) (t : Nat) : List (Call V B) :=
  (r.own v t).toList.map (.block ·) ++ r.calls v (t + 1)

open Classical in
/-- **The state of a node** at time `t`, after it has acted. -/
noncomputable def state (r : Run P) (v : V) : Nat → State P
  | 0 => .fresh
  | t + 1 =>
      let n := (r.step v t).foldl (State.take (t + 1)) (state r v t)
      if r.up v (t + 1) then n.act (t + 1) else n

/-- The state within step `t + 1`, after the first `i` calls. -/
noncomputable def within (v : V) (t i : Nat) : State P :=
  ((r.step v t).take i).foldl (State.take (t + 1)) (r.state v t)

/-- The first `i` calls of step `t + 1` are what node `v` has just sent itself: the block that it
proposed at time `t`, or its vote. -/
def OwnFirst (v : V) (t i : Nat) : Prop := ∀ a ∈ (r.step v t).take i,
  (∃ b, r.own v t = some b ∧ a = .block b) ∨ ∃ X, a = .vote (t / 4) v X

open Classical in
/-- **The state in which a node votes** in slot `s + 1`: when it goes early, or else a delay after
the slot began. -/
noncomputable def voting (v : V) (s : Nat) : State P :=
  if h : ∃ i, (r.within v (4 * s + 4) i).voted = s + 1 then r.within v (4 * s + 4) (Nat.find h)
  else r.state v (4 * s + 5)

/-! ### What the chain sees -/

/-- The voters of a slot that go early. -/
def early : Nat → Set V
  | 0 => ∅
  | s + 1 => {v | ∃ i, (r.within v (4 * s + 4) i).voted = s + 1}

/-- The nodes that are up from the start of slot `s` until `d` delays later, without a restart. -/
def upTo (s d : Nat) : Set V := {v | (∀ t, 4 * s ≤ t → t ≤ 4 * s + d → r.up v t) ∧
  ∀ t, 4 * s < t → t ≤ 4 * s + d → .restart ∉ r.calls v t}

/-- The state in which the chain reads node `v` at time `t`: in the delay in which it votes, when it
votes. -/
noncomputable def «at» (v : V) (t : Nat) : State P :=
  if t % 4 = 1 ∧ 5 ≤ t then r.voting v (t / 4 - 1) else r.state v t

open Classical in
/-- **The run of the chain in a run of the nodes.** Who votes early may fall asleep after it. -/
noncomputable def paper : Chain.Run V B where
  voters := r.voters
  others := r.others
  up s d := {v | v ∈ r.upTo s d ∨ d = 5 ∧ v ∈ r.early (s + 1)}
  vote := r.vote
  seen v s d := by' ((r.at v (4 * s + d)).votes s) (4 * s + 6)
  has v t := (r.at v t).known.chains
  root v t := (r.at v t).known.root
  early := r.early
  result v s := if v ∈ r.upTo s 6 then (r.state v (4 * s + 6)).result else none
  received
    | 0, _ => ∅
    | s + 1, v => (r.voting v s).offers (s + 1)
  leaders := r.leaders

/-- What nodes know of finality. -/
noncomputable def knows (v : V) (t : Nat) : Known B := (r.at v t).known

/-! ### The rules -/

/-- **The rules.** The states follow from the calls, so these are about what nodes say, and what
is assumed of the calls. -/
structure Follows : Prop where
  start : ∀ v ∈ r.voters 0, r.vote 0 v = ⊥
  votes : ∀ s, ∀ v ∈ r.voters (s + 1), v ∈ r.paper.up s 5 ∧
    (r.voting v s).MayVote v s (r.vote (s + 1) v)
  proposes : ∀ s p Q, (p, Q) ∈ r.leaders (s + 1) → p ∈ r.upTo s 4 ∧
    (r.state p (4 * s + 4)).MayPropose s Q ∧ r.own p (4 * s + 4) = some Q.block
  /-- A node may sign when it has taken its own block and its own vote of this time. Today it takes
  them at once, before it signs. The vote matters if nodes confirm early: it can complete the three
  quarters, and the node then signs with the new lock. -/
  signed : ∀ u ∈ r.honest, ∀ t, ∀ p ∈ r.signs u t, r.up u t ∧
    ∃ i, r.OwnFirst u t i ∧ (r.within u t i).MaySign (t / 4) p.1 p.2
  /-- After a time at which a node is not up, nothing reaches it before it restarts. -/
  sleeps : ∀ v t, ¬ r.up v t → r.own v t = none ∧
    (r.calls v (t + 1) = [] ∧ ¬ r.up v (t + 1) ∨ ∃ l, r.calls v (t + 1) = .restart :: l)
  /-- **What is assumed of messages**: only members vote, and signatures are not forged. This is
  about votes that come after their slot began. A node ignores earlier ones. -/
  genuine : ∀ v t s x X, 4 * s < t → t ≤ 4 * s + 6 → .vote s x X ∈ r.calls v t →
    (x ∈ r.voters s ∨ x ∈ r.others s) ∧ (x ∈ r.voters s → X = r.vote s x)
  /-- A block brings a vote for finality of an honest validator only after it was signed. This
  holds also for a node's own block. -/
  unforged : ∀ v t b, r.own v t = some b ∨ .block b ∈ r.calls v t → ∀ u ∈ r.honest, ∀ p,
    (u, p) ∈ P.text.record.leaving b → ∃ t' < t, p ∈ r.signs u t'

/-- How nodes count, in the words of the chain. -/
noncomputable def counting : Count V B :=
  byWalkIn (fun _ A => A.ncard) P.text.rank (fun v t => (r.knows v t).limits P.text.record)
    r.paper.domain

/-- **The outcome.** A slot is good if it is a good slot of the chain. What nodes confirm, and
whether they have a head, is read off their states. -/
noncomputable def outcome : Outcome V B where
  good := r.paper.Good r.counting
  onTime := r.paper.OnTime r.counting
  awake s := r.upTo s 6
  voters := r.voters
  vote := r.vote
  confirms v s C := v ∈ r.upTo s 6 ∧ (r.state v (4 * s + 6)).Confirms s C
  onlyLeader := r.paper.OnlyLeader
  hasHead v s := v ∈ r.paper.up s 5 → ∃ H, (r.voting v s).IsVoteHead s H

/-- **Finality never leaves the confirmed chain**, on any chain that a node has, also through an
outage, and after it as long as the slots are good. -/
def FinalStays (k : Nat) : Prop := ∀ m e v s C, r.outcome.Outage k k m e → s + k + 1 ≤ m →
  r.outcome.confirms v s C → ∀ n, r.outcome.GoodFrom e n → ∀ u, ∀ t ≤ 4 * n + 10,
    ∀ b ∈ (r.state u t).known.chains, ∀ p, P.text.record.final b = some p → OneChain C p.2

end Run

/-! ## The level -/

/-- **The protocol.** -/
noncomputable def goldilocks (k c : Nat) (committee : Nat → Set V) (x : Text V B) : Parts V B where
  text := x
  keeper := let size := fun _ A => A.ncard
    keeperIn k (Today.locks size committee k c).writes size committee

/-- **What is claimed**: the same as on paper (`Today.Claims`), if more than a third of the
validators are honest. The output survives an outage if the others are fewer than half of each
committee. That there is a head needs fewer than a third of offenders. As today, `k` and `c` are at
least 2. -/
def Claims (V B : Type) [PartialOrder B] [OrderBot B] (k c : Nat) : Prop :=
  ∀ (committee : Nat → Set V) (x : Text V B) (r : Run (goldilocks k c committee x)),
    2 ≤ k → 2 ≤ c → x.Valid → r.Follows → 3 * r.honestᶜ.ncard < 2 * Nat.card V →
      let few := Chain.FewOthers (fun _ A => A.ncard) committee r.others
      r.outcome.Safe k 0 ∧ r.outcome.Live k 0 ∧
        (few → r.outcome.Survives k k ∧ r.FinalStays k) ∧
          (3 * {v | x.record.Offends v}.ncard < Nat.card V →
            (∀ X : B, ({Y | Y ≤ X} : Set B).Finite) → ∀ v s, r.outcome.hasHead v s)

end Consensus.Layers.TodayCalls
end

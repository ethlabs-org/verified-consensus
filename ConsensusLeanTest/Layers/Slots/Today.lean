module
public import ConsensusLean.Instances.Goldilocks.Milestones.AsChainShape
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Shape
public import ConsensusLean.Spec.Correct
public import ConsensusLeanTest.Layers.Slots.Map

@[expose] public section

/-! # Today's Goldilocks as a world with slots: the statements

A run of today's engine gives a `World`: its environment and its log as they are, and what `World`
leaves open read off the engine. The engine is `compiled (goldilocks S)`, the form in which today's
proofs speak of it. It is equal to `goldilocksFamily S`, the text that today's statements are about
(`goldilocksFamily_eq`).

| `World` | Today |
| --- | --- |
| a block | its root |
| `vote s x` | the head of the vote object of slot `s` that `x` released |
| `carries` | the vote object itself, or an envelope that a node signs around it (`.voteForward`) |
| `seen v s d` | the pool of slot `s` in the state of `v` after the events of time `time s d - 1` |
| `brings` | a wrapper as the engine reads it: signed around a block and the parent's wrapper |
| `taken v t` | the roots of the blocks in the store of `v` after the events of time `t` |
| `rooted v t` | the roots of the blocks that extend the root of `v`, in the tree of all blocks |
| `leader s` | the validators whose key is selected for the proposer role of slot `s` |
| `proposed s` | the proposer's own wrapper around its block of the slot, released at its start |
| `watched` | the committee that today's regimes watch: the keys of the slot's vote role |

A message carries a vote only in one of the two forms that honest nodes send. A vote inside
another object, say an unsigned relay wrapper, is admitted too, but no honest node sends one, and
`Sends` and `Unforged` are about what honest nodes send. A proposal is the wrapper and not the bare
block, because the wrapper carries the chain of wrappers below the block: a node that holds the
bare block and lacks its parent does not take the block.

A wrapper holds the wrapper of the parent, and that one the wrapper of its parent, down to
genesis. Genesis has no wrapper, and every node has it from the start. A message brings a block
only if the engine reads it as such a chain (`Simulation.decodeForward`): every wrapper in it has
the same signer, holds exactly one block object and the wrapper of that block's parent, and is
stamped no earlier than its block's slot and its parent's wrapper. The block that a wrapper brings
is the one the engine reads off the block object, whose root is the digest of its header. The wire
does not carry the root, so the form of the message alone would not tell which block it brings.

`TodaySends`, `TodayUnforged`, `TodayVoting` and `TodayProposes` say that the nodes owe what the
map asks. They are stated here and proved: `todaySends` in `TodayBlocks`, `todayUnforged` in
`TodayProof`, `todayVoting` in `TodayVoting` and `todayProposes` in `TodayProposes`. -/

namespace Consensus.Layers.Slots

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Run (compiled (goldilocks S)) E)

namespace Today

/-- The messages of a run. -/
abbrev Message (S : Setup) (E : Env V) : Type := (protoOf (compiled (goldilocks S)) E).Object

/-- The vote object of validator `x` for the block with root `X` in slot `s`. -/
noncomputable def ballot (s : Nat) (x : V) (X : Nat) : Message S E :=
  voteObj (binding := S.vote) ⟨rho.ownKey x, s, X⟩

/-- **What a validator votes for**: the head of the vote object of the slot that it released. An
honest node releases at most one. -/
noncomputable def vote (s : Nat) (x : V) : Nat :=
  Classical.epsilon fun X => ∃ t, rho.releases x (ballot S rho s x X) t

/-- **A message carries a vote**: it is the vote object, or an envelope around it, signed by any
node with any time of admission. -/
def carries (m : Message S E) (s : Nat) (x : V) (X : Nat) : Prop :=
  m = ballot S rho s x X ∨ ∃ (k : Fin (Fintype.card V)) (τ : Time),
    m = .mk (.signed k .poll) (.data (.voteForward τ (encodeVote ⟨rho.ownKey x, s, X⟩)))
      [ballot S rho s x X]

/-- The state of node `v` after the events of time `t`. -/
noncomputable def stateAt (v : V) (t : Time) (hn : 1 ≤ (pubOf E).n) :
    State (S.params (pubOf E) hn) S.vote :=
  (rho.stateBefore ((reads rho).endCut t) v).st.1 hn

/-- **The votes a node has admitted** before `d` delays into slot `s`: the pool of the slot in its
state after the events of the time before. A restart empties the pool. -/
def seen (v : V) (s d : Nat) : Set (V × Nat) :=
  {x | ∃ hn : 1 ≤ (pubOf E).n, (⟨rho.ownKey x.1, s, x.2⟩ : AC.Vote (S.params (pubOf E) hn).n) ∈
    (stateAt S rho v (((4 * s + d : Nat) : Time) * E.ΔAC - 1) hn).node.ac.pool s}

/-- **A message brings a block**: the engine reads it as a wrapper around the block, signed by
any node with any time of acceptance and any wrapper of the parent. -/
def brings (m : Message S E) (b : Nat) : Prop :=
  ∃ (hn : 1 ≤ (pubOf E).n) (k : Fin (Fintype.card V)) (τ : Time)
    (parent : Option (Wire (pubOf E).n (binding := S.vote))) (B : Blk (S.params (pubOf E) hn)),
    B.root = b ∧ Simulation.decodeForward (S.params (pubOf E) hn) (digests rho.hash m) m =
      some (k, τ, parent, B)

/-- **The blocks a node has taken**: the roots of the blocks in its store. A restart keeps
them. -/
def taken (v : V) (t : Time) : Set Nat :=
  {b | ∃ hn : 1 ≤ (pubOf E).n, ∃ B ∈ (stateAt S rho v t hn).node.fg.tree, B.root = b}

/-- All blocks that nodes hold in the run while they are honest. -/
def blocks (hn : 1 ≤ (pubOf E).n) : Set (Blk (S.params (pubOf E) hn)) :=
  {B | ∃ (u : V) (t : Time), 0 ≤ t ∧ rho.point.HonestAt u t ∧
    B ∈ (stateAt S rho u t hn).node.fg.tree}

/-- **The blocks that extend the root of a node**: the roots whose block extends the finalized block
of this node, in the tree of all blocks. The node itself may lack a block in between. -/
def rooted (v : V) (t : Time) : Set Nat :=
  {b | ∀ hn : 1 ≤ (pubOf E).n, ∀ B ∈ blocks S rho hn, B.root = b →
    Goldilocks.Anc (blocks S rho hn) (stateAt S rho v t hn).node.fg.F B}

/-- **The validators selected to propose** in a slot. -/
def leader (s : Nat) : Set V := {p | rho.ownKey p ∈ rho.sel (ShapeRole.proposer s)}

/-- **The committee that is watched** at a time: the validators whose key is selected for the vote
role of the slot, or everybody if all validators vote. -/
def watched (t : Time) : Finset V :=
  match S.vote.participationKind with
  | none => Finset.univ
  | some k => (rho.sel (ShapeRole.duty (t / (4 * E.ΔAC)).toNat k)).map rho.key.toEmbedding

/-- **The honest proposers** of a slot, each with the wrapper around its block that it released at
the start of the slot. Slot 0 has none. -/
def proposed (s : Nat) : Set (V × Message S E) :=
  {x | rho.ownKey x.1 ∈ rho.sel (ShapeRole.proposer s) ∧
    rho.point.HonestAt x.1 (((4 * s : Nat) : Time) * E.ΔAC) ∧
    rho.releases x.1 x.2 (((4 * s : Nat) : Time) * E.ΔAC) ∧
    ∃ (hn : 1 ≤ (pubOf E).n) (τ : Time) (parent : Option (Wire (pubOf E).n (binding := S.vote)))
      (B : Blk (S.params (pubOf E) hn)), B.slot = s ∧
      Simulation.decodeForward (S.params (pubOf E) hn) (digests rho.hash x.2) x.2 =
        some (rho.ownKey x.1, τ, parent, B)}

end Today

/-- **A run of today's Goldilocks as a world with slots.** The catch-up, the look-ahead and the
look-back are those of the situation that is mapped. -/
noncomputable def today (catchUp ahead back : Time) : World V (Today.Message S E) Nat where
  point := rho.point
  log := rho.log
  watched := Today.watched S rho
  catchUp := catchUp
  ahead := ahead
  back := back
  vote := Today.vote S rho
  carries := Today.carries S rho
  seen := Today.seen S rho
  brings := Today.brings S rho
  taken := Today.taken S rho
  rooted := Today.rooted S rho
  leader := Today.leader S rho
  proposed := Today.proposed S rho

/-- **Today's nodes send what the map asks**, on every run that follows the rules, without a
forged signature and without two observed headers of one digest, if a ready node has been awake for
6 delays: then it has joined, and so it votes. -/
def TodaySends : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Env V) (S : Setup)
    (rho : Run (compiled (goldilocks S)) E) (catchUp ahead back : Time),
    rho.StructuralValid → ¬ rho.Forgery → ¬ rho.HashCollision → 0 ≤ ahead → 6 * E.ΔAC ≤ catchUp →
    (today S rho catchUp ahead back).Sends

/-- **Nobody speaks for an honest validator today**, on every run that follows the rules, without
a forged signature and without two observed headers of one digest. -/
def TodayUnforged : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Env V) (S : Setup)
    (rho : Run (compiled (goldilocks S)) E) (catchUp ahead back : Time),
    rho.StructuralValid → ¬ rho.Forgery → ¬ rho.HashCollision →
    (today S rho catchUp ahead back).Unforged

/-- **Today's votes tell of their voters what the map asks**, on every run that follows the rules,
without a forged signature and without two observed headers of one digest. A node votes only once
it has joined, which is when it has not restarted since the slot before began, and it restarts
whenever it wakes up. -/
def TodayVoting : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Env V) (S : Setup)
    (rho : Run (compiled (goldilocks S)) E) (catchUp ahead back : Time),
    rho.StructuralValid → ¬ rho.Forgery → ¬ rho.HashCollision →
    (today S rho catchUp ahead back).Voting

/-- **Today's leaders propose**, on every run that follows the rules, without a forged signature
and without two observed headers of one digest, if a ready node has been awake for 4 delays. The
proposer needs three things. It has joined, which the 4 delays give. The engine releases its block,
which it does only if the node has seen every attestation object that the block carries. And its
own store takes the block, so that it wraps it: the wrapper is the proposal. -/
def TodayProposes : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Env V) (S : Setup)
    (rho : Run (compiled (goldilocks S)) E) (catchUp ahead back : Time),
    rho.StructuralValid → ¬ rho.Forgery → ¬ rho.HashCollision → 4 * E.ΔAC ≤ catchUp →
    (today S rho catchUp ahead back).Proposes

end Consensus.Layers.Slots
end

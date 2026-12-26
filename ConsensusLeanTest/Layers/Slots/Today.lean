module
public import ConsensusLean.Instances.Goldilocks.Family
public import ConsensusLean.Spec.Correct
public import ConsensusLeanTest.Layers.Slots.Map

@[expose] public section

/-! # Today's Goldilocks as a world with slots: the statements

A run of today's engine (`goldilocksFamily`) gives a `World`: its environment and its log as they
are, and the four things that `World` leaves open read off the engine.

| `World` | Today |
| --- | --- |
| a block | its root |
| `vote s x` | the head of the vote object of slot `s` that `x` released |
| `carries` | the vote object itself, or an envelope that a node signs around it (`.voteForward`) |
| `seen v s d` | the pool of slot `s` in the state of `v` after the events of time `time s d - 1` |
| `proposed s` | the proposer's own wrapper around its block, released at the start of the slot |
| `watched` | the committee that today's regimes watch |

A message carries a vote only in one of the two forms that honest nodes send. A vote inside
another object, say an unsigned relay wrapper, is admitted too, but no honest node sends one, and
`Sends` and `Unforged` are about what honest nodes send. A proposal is the wrapper and not the bare
block, because the wrapper carries the chain of wrappers below the block: a node that holds the
bare block and lacks its parent does not take the block.

`TodaySends` and `TodayUnforged` say that the nodes owe what the map asks. They are stated here and
not proved. -/

namespace Consensus.Layers.Slots

open Consensus Model Shape Goldilocks Goldilocks.AsChainShape

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Run (goldilocksFamily S) E)

namespace Today

/-- The messages of a run. -/
abbrev Message (S : Setup) (E : Env V) : Type := (protoOf (goldilocksFamily S) E).Object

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

/-- **The honest proposers** of a slot, each with the wrapper around its block that it released at
the start of the slot. Slot 0 has none. -/
def proposed (s : Nat) : Set (V × Message S E) :=
  {x | rho.ownKey x.1 ∈ rho.sel (ShapeRole.proposer s) ∧
    rho.point.HonestAt x.1 (((4 * s : Nat) : Time) * E.ΔAC) ∧
    rho.releases x.1 x.2 (((4 * s : Nat) : Time) * E.ΔAC) ∧
    ∃ (hn : 1 ≤ (pubOf E).n) (τ : Time) (parent : Option (Wire (pubOf E).n (binding := S.vote)))
      (B : Blk (S.params (pubOf E) hn)), B.slot = s ∧
      x.2 = forwardObj (S.params (pubOf E) hn) (binding := S.vote) (rho.ownKey x.1) τ parent B}

end Today

/-- **A run of today's Goldilocks as a world with slots.** The catch-up, the look-ahead and the
look-back are those of the situation that is mapped. -/
noncomputable def today (catchUp ahead back : Time) : World V (Today.Message S E) Nat where
  point := rho.point
  log := rho.log
  watched := committee (goldilocksLeaders S) rho
  catchUp := catchUp
  ahead := ahead
  back := back
  vote := Today.vote S rho
  carries := Today.carries S rho
  seen := Today.seen S rho
  proposed := Today.proposed S rho

/-- **Today's nodes send what the map asks**, on every run that follows the rules and has no
forged signature, if a ready node has been awake for 6 delays: then it has joined, and so it
votes. -/
def TodaySends : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Env V) (S : Setup)
    (rho : Run (goldilocksFamily S) E) (catchUp ahead back : Time),
    rho.StructuralValid → ¬ rho.Forgery → 0 ≤ ahead → 6 * E.ΔAC ≤ catchUp →
    (today S rho catchUp ahead back).Sends

/-- **Nobody speaks for an honest validator today**, on every run that follows the rules and has
no forged signature. -/
def TodayUnforged : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Env V) (S : Setup)
    (rho : Run (goldilocksFamily S) E) (catchUp ahead back : Time),
    rho.StructuralValid → ¬ rho.Forgery → (today S rho catchUp ahead back).Unforged

end Consensus.Layers.Slots
end

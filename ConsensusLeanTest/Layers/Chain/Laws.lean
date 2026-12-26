module
public import ConsensusLeanTest.Layers.Chain.Reading

@[expose] public section

/-! # What the proofs of the chain need to know of counting, locks and proposals

A reader of the claims does not need this file. First come the laws of the parts that are not locks.
Then come the laws of all locks together, on one run. They bound a lock from above and never say
which block it is on, so another way to hold locks may have them too. Last come the laws of one lock
rule. Each holds beside any other rules, and `ChainWorks` derives the laws of all locks from them.
-/

namespace Consensus.Layers.Chain

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-! ## Counting and proposals -/

/-- **Counting**: sizes add up. -/
structure Counts (size : Nat → Set V → Nat) : Prop where
  empty : ∀ s, size s ∅ = 0
  mono : ∀ s A A', A ⊆ A' → size s A ≤ size s A'
  union : ∀ s A A', size s (A ∪ A') + size s (A ∩ A') = size s A + size s A'

/-- **What nodes do with proposals**: neither a vote nor a proposal goes below the head. A node
takes votes only from proposals that it received, and from a single one it does. -/
structure Balloting (b : Ballot V B) : Prop where
  builds : ∀ s p H X, b.builds s p H X → H ≤ X
  up : ∀ s v S H X, (∀ Q ∈ S, Q.parent < Q.block) → b.picks s v S H X → H ≤ X
  among : ∀ s v S, b.takes s v S ⊆ S
  takes : ∀ s v Q, b.takes s v {Q} = {Q}

/-- Voters with the proposer's head vote for its proposal, if it is the only one. -/
def Ballot.Smooth (b : Ballot V B) (s : Nat) : Prop :=
  ∀ p v H Q X, b.builds s p H Q.parent → b.picks s v {Q} H X → X = Q.block

namespace Run

variable (r : Run V B) (P : Parts V B)

/-! ## All locks together -/

/-- The blocks on which `v` holds a lock in slot `s`, what any votes make of them, and what is left
of them after the count of slot `s`. -/
def mayBind (v : V) (s : Nat) : Set B :=
  {X | X ∈ P.holds r v s ∨ (∃ S, X ∈ P.binds r v s S) ∨ X ∈ P.vetoes r v s}

/-- **`X` can be locked after slot `j`**: a result of slot `j`, of any node, extends it. -/
def Found (j : Nat) (X : B) : Prop := ∃ u R, r.result u j = some R ∧ X ≤ R

/-- A voter of some slot up to `j` voted for `X`. -/
def Voted (j : Nat) (X : B) : Prop := X = ⊥ ∨ ∃ i ≤ j, ∃ x ∈ r.voters i, X ≤ r.vote i x

/-- **`X` is fair in slot `j`**, if one of the last `k` slots was on time. -/
structure Fair (k j : Nat) (X : B) : Prop where
  /-- It is on one chain with every `C` for which all voters have voted in the slots after some `a`
  up to `j`, if one of these slots was on time and is one of the last `k`, and no lock that was held
  up to slot `j` is against `C`. -/
  one : ∀ a C, (∀ i, a < i → i ≤ j → (r.outcome P).AllVoteFor i C) →
    (∃ i, a < i ∧ i ≤ j ∧ j < i + k ∧ r.OnTime P.toCount i) → r.Uncontested P (j + 1) C →
      OneChain C X
  /-- A voter voted for it, if this holds for all locks held up to slot `j`. -/
  voted : (∃ i ≤ j, j < i + k ∧ r.OnTime P.toCount i) →
    (∀ u, ∀ t ≤ j, ∀ Y ∈ P.holds r u t, r.Voted j Y) → r.Voted j X

/-- **The locks that bind one vote** are on one chain. A node needs this to have a head. -/
def Together : Prop := ∀ v s S, ∀ X ∈ P.binds r v s S, ∀ Y ∈ P.binds r v s S, OneChain X Y

/-- **Every lock rests on a result** of an earlier slot. This is enough from a good start. -/
def Resting : Prop := ∀ v s, ∀ X ∈ r.mayBind P v s, X = ⊥ ∨ ∃ j < s, r.Found j X

/-- **For recovery**: every lock rests on results of `k` slots in a row, and binds for `k` slots at
most after the last of them. So it has met every lock that somebody can still hold. -/
def Rooted (k : Nat) : Prop := ∀ v s, ∀ X ∈ r.mayBind P v s, ∃ j < s, s < j + k ∧
  Past.Rests (j := j) (fun i _ => r.notes v i) k X

/-- **For outages**: every lock rests on a result, and was fair in its slot. -/
def Steady (k : Nat) : Prop := ∀ v s, ∀ X ∈ r.mayBind P v s, X = ⊥ ∨
  ∃ j < s, r.Found j X ∧ r.Fair P k j X

/-- **For outages: some lock stays.** If the results of a node in `k` slots up to `m` extend `C`, it
has a lock on `C` or above in the slots `m + 2` to `m + l`, when it votes and when it has counted
the slot before, as long as all voters vote for `C` and nobody is locked against it. -/
def Covered (k l : Nat) : Prop := ∀ v m C, Past.Rests (j := m) (fun i _ => r.notes v i) k C →
  ∀ s, m < s → s < m + l → (∀ i, m < i → i ≤ s → (r.outcome P).AllVoteFor i C) →
    r.Uncontested P (s + 1) C →
      (∃ X ∈ r.locks P v (s + 1), C ≤ X) ∧ ∃ X ∈ P.vetoes r v s, C ≤ X

end Run

/-! ## One lock rule beside any others -/

namespace LockRule

variable (ρ : LockRule V B)

/-- **What every rule must do**, for locks that bind some vote: they bind for `k` slots at most,
rest on the result of their slot, and fit every lock that the node still holds, if that one does so
too. -/
structure Sound (k : Nat) : Prop where
  last : ∀ j n H, ∀ L ∈ ρ j n H, L.last ≤ j + k
  rests : ∀ j n H, ∀ L ∈ ρ j n H, j + 2 ≤ L.last → ∃ R, (n j le_rfl).result = some R ∧ L.block ≤ R
  fits : Tree B → ∀ j n H, (∀ M ∈ H, ∃ i, ∃ h : i < j, M.last ≤ i + k ∧
    ∃ R, (n i h.le).result = some R ∧ M.block ≤ R) → ∀ L ∈ ρ j n H, ∀ M ∈ H, j + 2 ≤ M.last →
      OneChain L.block M.block

/-- For recovery: its locks rest on results of `k` slots in a row. -/
def Rooted (k : Nat) : Prop := ∀ j n H, ∀ L ∈ ρ j n H, j + 2 ≤ L.last → n.Rests k L.block

/-- For outages, on a run: a lock is fair in the slot after which it is written. -/
def Fair (r : Run V B) (P : Parts V B) (k : Nat) : Prop := ∀ v j H,
  ∀ L ∈ ρ j (fun i _ => r.notes v i) H, j + 2 ≤ L.last → r.Fair P k j L.block

/-- For outages: results in `k` slots in a row give a lock that binds for `l` slots. One rule of a
level must do this, and not each. -/
def Covers (k l : Nat) : Prop := ∀ j n H X, n.Rests k X → ∃ L ∈ ρ j n H, L.block = X ∧
  j + l ≤ L.last

end LockRule

/-! ## Moving locks -/

/-- Locks move down only, and bind for as long as before. -/
def Locks.Lowers (Λ : Locks V B) : Prop :=
  (∀ v s S L, (Λ.moves v s S L).block ≤ L.block ∧ (Λ.moves v s S L).last = L.last) ∧
    ∀ v s L, (Λ.trims v s L).block ≤ L.block ∧ (Λ.trims v s L).last = L.last

/-- For outages, on a run: **a lock on `C` stays where it is** if a result of the node extends `C`
and nobody was locked against it. At the vote of slot `s + 1` this may need all votes of slot `s` to
be for `C` too. -/
def Locks.Keeps (Λ : Locks V B) (r : Run V B) (P : Parts V B) : Prop := ∀ v s C,
  r.Uncontested P (s + 1) C → ∀ L : Lock B, L.block = C →
    ((∃ i < s, ∃ R, r.result v i = some R ∧ C ≤ R) → (r.outcome P).AllVoteFor s C →
      (Λ.moves v s (r.used P.ballot v s) L).block = C) ∧
    ((∃ i ≤ s, ∃ R, r.result v i = some R ∧ C ≤ R) → (Λ.trims v s L).block = C)

/-! ## What follows from counting -/

namespace Run

variable (r : Run V B) (P : Parts V B)

/-- **What counting gives on a run.** All other proofs use these facts and no numbers. -/
structure Counted : Prop where
  someone : ∀ s, r.OnTime P.toCount s → (r.voters s).Nonempty
  /-- In a slot on time, one of the voters is behind each majority that a node counts. -/
  voter : ∀ s C, r.OnTime P.toCount s → ∀ v ∈ r.awake s,
    Majority P.size s (r.look v s 2 (4 * s + 6)).resolved (r.seen v s 6) C →
      ∃ x ∈ r.voters s, C ≤ r.vote s x
  /-- Two majorities in one look are on one chain. -/
  one : ∀ s (S : Look V B) (C D : B), S.resolved ⊆ S.all → Majority P.size s S.resolved S.all C →
    Majority P.size s S.resolved S.all D → OneChain C D
  /-- In a slot on time, a block that all voters support has a majority in every later view, if
  they support the root that the node reads with too. -/
  all : ∀ s C, r.OnTime P.toCount s → (r.outcome P).AllVoteFor s C → ∀ v ∈ r.up s 2, ∀ t,
    4 * s + 2 ≤ t → (r.outcome P).AllVoteFor s (P.root v t) → ∀ w d E S,
      (r.look v s 2 t).resolved ⊆ E → Backed S (r.seen w s d) → Majority P.size s E S C
  /-- A majority that a node counts at the end is one in its view too. -/
  own : ∀ s C, ∀ v ∈ r.awake s,
    Majority P.size s (r.look v s 2 (4 * s + 6)).resolved (r.seen v s 6) C →
      Majority P.size s (r.view P.ballot v s).resolved (r.view P.ballot v s).all C
  /-- In a good slot, a majority that one node counts at the end is one for every voter of the next
  slot, if the block extends its root, and the voter had a vote's block for it in time. -/
  passed : ∀ s C, r.Good P.toCount s → ∀ v ∈ r.awake s,
    Majority P.size s (r.look v s 2 (4 * s + 6)).resolved (r.seen v s 6) C → ∀ w ∈ r.up s 5,
      P.root w (4 * s + 5) ≤ C →
        Majority P.size s (r.view P.ballot w s).resolved (r.view P.ballot w s).all C ∧
          ∃ W ∈ r.has w (4 * s + 3), C ≤ W

/-- `Live`, for the slots in which voters go along with a proposer that has their head, and that
meet a condition `agree`. -/
def LiveIf (agree : Nat → Prop) (life g : Nat) : Prop :=
  ∀ s p Q, (r.outcome P).Settled life g s → r.OnlyLeader s p Q → P.ballot.Smooth (s + 1) →
    agree s → ∀ s' > s, (r.outcome P).GoodFrom (s + 1) s' → ∀ v ∈ r.awake s',
      r.Confirms P v s' Q.block

end Run

end Consensus.Layers.Chain
end

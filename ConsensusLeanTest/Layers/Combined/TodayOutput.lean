module
public import ConsensusLeanTest.Layers.Chain.Move
public import ConsensusLeanTest.Layers.Chain.Output
public import ConsensusLeanTest.Layers.Combined.TodayRecovery
public import ConsensusLeanTest.Layers.Paper.Level

@[expose] public section

/-! # What today's nodes show to their users

`Combined/Today` says what a node confirms. Here is what it shows at any time (`Chain/Output`), with
the head that today's nodes compute when somebody asks. This is the output that today's certified
statement is about.

The claims are derived from those of `Combined/Today` and from the facts in `OutputFacts`. -/

namespace Consensus.Layers.Today

open Chain Finality Framed

variable {V B : Type} [PartialOrder B] [OrderBot B]

open Classical in
/-- The locks that node `v` had before its last count, that of slot `s - 1`, as it stored them then.
With this count some of them bind no vote any more. Until slot `s` is over they are live, and a head
still starts from them. -/
noncomputable def beforeCount (r : Run V B) (P : Parts V B) (v : V) : Nat → Set B
  | 0 => ∅
  | s + 1 => if r.result v s = none then r.locks P v (s + 1) else P.vetoes r v s

/-- The locks of node `v` that are live at time `t`. Once it has voted, these are the locks that it
moved with its vote. -/
def liveAt (r : Run V B) (P : Parts V B) (v : V) (t : Nat) : Set B :=
  let s := slotAt t
  {X | if t = 4 * s + 5 then X ∈ r.locks P v (s + 1) else
    X ∈ P.holds r v s ∨ t < 4 * s + 4 ∧ X ∈ beforeCount r P v s}

/-- These locks, moved back to where the limits of that time allow them. The walk starts there. -/
noncomputable def locksAt (r : Run V B) (P : Parts V B) (Φ : V → Nat → Limits B) (v : V) (t : Nat) :
    Set B :=
  highestUpTo (Φ v t).Fits '' liveAt r P v t

/-- **The head that a node computes at time `t`**: the end `H₀` of today's walk from these locks,
over all votes that it has of slot `slotAt t`. A vote domain plays no part here.

From there today's walk takes one step more, to a block of the current slot, although nobody has
voted for it yet. Such a block is right above `H₀`, and nothing is above it. The paper level does
not know the slot of a block, so here the step may go to any block right above `H₀`. -/
def HeadAt (rank : B → Nat) (r : Run V B) (P : Parts V B) (Φ : V → Nat → Limits B) (v : V) (t : Nat)
    (H : B) : Prop :=
  let s := slotAt t
  ∃ H₀ ∈ (byWalkIn (fun _ A => A.ncard) rank Φ fun _ _ => Set.univ).heads v s (locksAt r P Φ v t)
    (r.look v s (t - 4 * s) t), H = H₀ ∨ H₀ ⋖ H ∧ H ∈ (Φ v t).cross

/-- Every reader has such a head at every time. -/
def Heads (rank : B → Nat) (r : Run V B) (P : Parts V B) (Φ : V → Nat → Limits B)
    (head : V → Nat → B) : Prop :=
  ∀ v t, (r.display P head).reads v t → HeadAt rank r P Φ v t (head v t)

/-- **Facts about the output**, on every run of the level. The first two are about records, the
others about heads and roots. -/
def OutputFacts (V B : Type) [PartialOrder B] [OrderBot B] (k c : Nat) : Prop :=
  ∀ (committee : Nat → Set V) (rank : B → Nat) (r : Run V B) (f : Record V B)
    (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : Set V)
    (head : V → Nat → B),
      let Φ := fun v t => (K v t).limits f
      let P := goldilocks k c committee rank Φ r.domain
      Runs k c committee rank r f justified K honest →
        Heads rank r P Φ head →
          r.ResultsHeld P ∧ r.LocksInRecord P ∧
            (∀ v t, (r.display P head).reads v t → P.root v t ≤ head v t) ∧
            (r.display P head).Heads (r.outcome P) k 0 ∧
              (FewOthers committee r → (r.display P head).Through (r.outcome P) k k)

/-- **There is a head at every time**, if fewer than a third of the validators offended and every
block has finitely many ancestors. So the claims are about something. -/
def OutputThere (V B : Type) [PartialOrder B] [OrderBot B] (k c : Nat) : Prop :=
  ∀ (committee : Nat → Set V) (rank : B → Nat) (r : Run V B) (f : Record V B)
    (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : Set V),
      let Φ := fun v t => (K v t).limits f
      let P := goldilocks k c committee rank Φ r.domain
      Runs k c committee rank r f justified K honest →
        (∀ X : B, ({Y | Y ≤ X} : Set B).Finite) → 3 * {v | f.Offends v}.ncard < Nat.card V →
          ∀ v t, ∃ H, HeadAt rank r P Φ v t H

/-- **What is claimed of the output.** Not claimed: anything at a time whose slot is not good. -/
def OutputClaims (V B : Type) [PartialOrder B] [OrderBot B] (k c : Nat) : Prop :=
  ∀ (committee : Nat → Set V) (rank : B → Nat) (r : Run V B) (f : Record V B)
    (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : Set V)
    (head : V → Nat → B),
      let Φ := fun v t => (K v t).limits f
      let P := goldilocks k c committee rank Φ r.domain
      let d := r.display P head
      Runs k c committee rank r f justified K honest →
        Heads rank r P Φ head →
          d.Safe (r.outcome P) k 0 0 ∧ d.HasAll (r.outcome P) k 0 ∧
            (3 * {v | f.Offends v}.ncard < Nat.card V → d.Live (r.outcome P) k 0) ∧
              (FewOthers committee r → d.Survives (r.outcome P) k k)

/-- **Recovery of the output**: once the chain is renewed in slot `a`, the output has all that is
confirmed, and is live. It is safe from the first *new* block on, one that all nodes confirm and
nobody confirmed before, as that of a sole honest proposer (`Fresh`).

Without a new block, `Renewed` is not enough. A node can have found a block above that of `raised`
before slot `a`, with more than half of the votes but less than half of the committee. Then no lock
keeps the others on it, but the node keeps it as its record. -/
def OutputRecovers (V B : Type) [PartialOrder B] [OrderBot B] (k c : Nat) : Prop :=
  ∀ (committee : Nat → Set V) (rank : B → Nat) (r : Run V B) (f : Record V B)
    (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : Set V)
    (head : V → Nat → B) (g H a : Nat),
      let Φ := fun v t => (K v t).limits f
      let P := goldilocks k c committee rank Φ r.domain
      let d := r.display P head
      Runs k c committee rank r f justified K honest →
        Heads rank r P Φ head →
          (∀ s, r.voters s ∪ r.others s ⊆ committee s) →
            3 * {v | f.Offends v}.ncard < Nat.card V → Renewed f P r g H a →
              d.HasAll (r.outcome P) 1 a ∧ d.Live (r.outcome P) 1 a ∧
                ∀ p X, (r.outcome P).Fresh 1 a p X → d.Safe (r.outcome P) 1 a (p + 1)

/-! ## Where the output is less than what was confirmed -/

/-- **The output can lack a block that the node just confirmed.** There is a run in which all slots
up to `s` are good and a node confirms a block in slot `s`. But the votes of slot `s + 1` are lost.
So its head falls back to its highest lock, which is below the block, and the block is not
shown. -/
def ShowsLess : Prop := ∃ (V B : Type) (_ : Finite V) (_ : PartialOrder B) (_ : OrderBot B)
  (k c : Nat) (committee : Nat → Set V) (rank : B → Nat) (r : Run V B) (f : Record V B)
  (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : Set V) (head : V → Nat → B),
    let Φ := fun v t => (K v t).limits f
    let P := goldilocks k c committee rank Φ r.domain
    2 ≤ k ∧ Runs k c committee rank r f justified K honest ∧
      Heads rank r P Φ head ∧ ∃ s v C, (∀ i ≤ s, r.Good P.toCount i) ∧
        (r.display P head).reads v (4 * s + 6) ∧ r.Confirms P v s C ∧
          ¬ (r.display P head).Shows v (4 * s + 6) C

/-- **An old record can be shown again and taken back**, at the paper level without finality, which
recovers after any disturbance. There is a run in which all slots from `g` on are good, so that
`Confirms` is safe after the usual wait. Yet a node shows a block and takes it back later, both
after this wait: no new block was confirmed in between (`Outcome.Fresh`). -/
def OldRecordShows : Prop := ∃ (V B : Type) (_ : Finite V) (_ : PartialOrder B) (_ : OrderBot B)
  (k g : Nat) (r : Run V B) (head : V → Nat → B),
    let P := Paper.goldilocks V B k
    let d := r.display P head
    2 ≤ k ∧ r.Follows P ∧ (∀ i ≥ g, r.Good P.toCount i) ∧
      (∀ v t, d.reads v t →
        head v t ∈ P.heads v (slotAt t) (liveAt r P v t)
          (r.look v (slotAt t) (t - 4 * slotAt t) t)) ∧
        ∃ v t t' C, t ≤ t' ∧ (r.outcome P).Settled k g (slotAt t) ∧ d.reads v t ∧ d.reads v t' ∧
          d.Shows v t C ∧ ¬ d.Shows v t' C

end Consensus.Layers.Today
end

module
public import ConsensusLeanTest.Layers.Combined.TodayOutput
public import ConsensusLeanTest.Layers.Optimistic.Recovery

@[expose] public section

/-! # What users see with optimistic confirmation

As in `Combined/TodayOutput`, a node shows the common part of its record and its head. An early
confirmation replaces the record at once, before the count. So a block can be seen 1 or 2 delays
into the slot in which it was proposed.

**One claim is weaker than without it.** What a reader sees, all others see from the count of the
next slot on, and not one slot after it saw it. The reason is not that others confirm later, but
that this reader saw it earlier: the count of the same slot can stop below the block
(`CountStopsBelow`). `OthersLater` has the run. -/

namespace Consensus.Layers.Optimistic

open Chain Finality Framed

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-! ## The definition -/

open Classical in
/-- **What a node makes of its record `E`** by its early confirmations in slot `s`, those before its
vote (`d = 1`) or all of them (`d = 2`). Each replaces the record, unless it is part of the record
already and this is in the tree at this moment. The node has its record at any time, so only the
root at the moment matters. -/
noncomputable def _root_.Consensus.Layers.Chain.Quick.renews (q : Quick V B) (r : Run V B) (v : V)
    (s d : Nat) (E : B) : B :=
  (if d = 1 then q v s 1 else q.all v s).foldl (fun E w =>
    if w.block ≤ E ∧ InTree (r.has v (4 * s + 2)) w.limits.root E then E else w.block) E

/-- **The output.** At time `t` a node can show blocks for which the votes of slot `slotAt (t + 1)`
speak: from 1 delay after the start of a slot on, those that it confirmed early in this slot. -/
noncomputable def _root_.Consensus.Layers.Chain.Quick.display (q : Quick V B) (r : Run V B)
    (P : Parts V B) (head : V → Nat → B) : Display V B :=
  { r.display P head (early := q.renews r) with next := fun t => slotAt (t + 1) + 1 }

/-- What nodes confirm at a count or early. -/
def _root_.Consensus.Layers.Chain.Quick.either (q : Quick V B) (o : Outcome V B) : Outcome V B :=
  { o with confirms := fun v s C => o.confirms v s C ∨ q.Shows v s C }

/-- The blocks of the locks of node `v` that are live at time `t`, as in `Today.liveAt`. After a
count, locks that bind no vote of a later slot are live until this slot is over. -/
def liveAt (k c : Nat) (committee : Nat → Set V) (Φ : V → Nat → Limits B) (q : Quick V B)
    (r : Run V B) (P : Parts V B) (v : V) (t : Nat) : Set B :=
  let Λ := Today.locks (fun _ A => A.ncard) committee k c
  let e := Fresh.fast k c
  let stock := q.stock Λ Φ e twoProposals r v
  {X | match slotAt t with
    | 0 => t = 5 ∧ X ∈ r.locks P v 1
    | s + 1 => if t = 4 * s + 9 then X ∈ r.locks P v (s + 2) else
        X ∈ Lock.block '' if t < 4 * s + 8
          then {L ∈ (q.counted Λ Φ e twoProposals r v s (stock s)).all | s + 1 ≤ L.last}
          else (stock (s + 1)).all}

/-- Every reader has at every time the head that its node computes. -/
def Heads (k c : Nat) (committee : Nat → Set V) (rank : B → Nat) (r : Run V B) (P : Parts V B)
    (Φ : V → Nat → Limits B) (q : Quick V B) (head : V → Nat → B) : Prop :=
  ∀ v t, (q.display r P head).reads v t →
    Today.HeadFrom rank r Φ (liveAt k c committee Φ q r P v t) v t (head v t)

/-! ## The claims -/

/-- **What a node confirmed early, it shows** from 2 delays into the slot on. -/
def _root_.Consensus.Layers.Chain.Quick.AtOnce (q : Quick V B) (d : Display V B) (o : Outcome V B)
    (life g : Nat) : Prop :=
  ∀ v s C, o.Settled life g s → q.Shows v s C → ∀ t, s ≤ slotAt t → d.reads v t →
    o.Settled life g (slotAt t) → d.Shows v t C

/-- **What is claimed of the output from a good start**: all that `Today.OutputClaims` says, where
confirmed means at a count or early, and that a node shows its early confirmations at once. -/
def OutputClaims (V B : Type) [PartialOrder B] [OrderBot B] (k c : Nat) : Prop :=
  ∀ (committee : Nat → Set V) (rank : B → Nat) (r : Run V B) (f : Record V B)
    (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : Set V) (q : Quick V B)
    (head : V → Nat → B),
      let Φ := fun v t => (K v t).limits f
      let P := goldilocks k c committee rank Φ r.domain q
      let o := q.outcome P r
      let d := q.display r P head
      Runs k c committee rank r f justified K honest q → Today.FewOthers committee r →
        Heads k c committee rank r P Φ q head →
          d.Guarantees (q.either o) k k (outages := True) ∧ q.AtOnce d o k 0

/-- **Recovery of the output**, as `Today.OutputRecovers`. The first new block must be new for early
confirmations too: nobody confirmed it before, not even early. A node shows its early confirmations
at once from slot `a + 1` on. -/
def OutputRecovers (V B : Type) [PartialOrder B] [OrderBot B] (k c : Nat) : Prop :=
  ∀ (committee : Nat → Set V) (rank : B → Nat) (r : Run V B) (f : Record V B)
    (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : Set V) (q : Quick V B)
    (head : V → Nat → B) (g H a : Nat),
      let Φ := fun v t => (K v t).limits f
      let P := goldilocks k c committee rank Φ r.domain q
      let o := q.outcome P r
      let d := q.display r P head
      Runs k c committee rank r f justified K honest q → (∀ s, (committee s).Nonempty) →
        (∀ s ≥ g, 2 * (r.others s).ncard < (committee s).ncard) →
        Heads k c committee rank r P Φ q head → 3 * {v | f.Offends v}.ncard < Nat.card V →
          Today.Renewed f P r g H a (o := o) →
            d.Recovered (q.either o) a ∧ q.AtOnce d o 1 (a + 1)

/-- **There is a head at every time**, as `Today.OutputThere`. -/
def OutputThere (V B : Type) [PartialOrder B] [OrderBot B] (k c : Nat) : Prop :=
  ∀ (committee : Nat → Set V) (rank : B → Nat) (r : Run V B) (f : Record V B)
    (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : Set V) (q : Quick V B),
      let Φ := fun v t => (K v t).limits f
      let P := goldilocks k c committee rank Φ r.domain q
      Runs k c committee rank r f justified K honest q → Today.FewOthers committee r →
        (∀ X : B, ({Y | Y ≤ X} : Set B).Finite) → 3 * {v | f.Offends v}.ncard < Nat.card V →
          ∀ v t, ∃ H, Today.HeadFrom rank r Φ (liveAt k c committee Φ q r P v t) v t H

/-- **Others can show it later than without early confirmations.** There is a run with few others in
which all slots are good. A reader shows a block, and another one does not, although it is asked in
the next slot. Without early confirmations this cannot happen (`Display.Safe`). -/
def OthersLater : Prop := ∃ (V B : Type) (_ : Finite V) (_ : PartialOrder B) (_ : OrderBot B)
  (k c : Nat) (committee : Nat → Set V) (rank : B → Nat) (r : Run V B) (f : Record V B)
  (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : Set V) (q : Quick V B)
  (head : V → Nat → B),
    let Φ := fun v t => (K v t).limits f
    let P := goldilocks k c committee rank Φ r.domain q
    let d := q.display r P head
    2 ≤ k ∧ Runs k c committee rank r f justified K honest q ∧ Today.FewOthers committee r ∧
      Heads k c committee rank r P Φ q head ∧ (∀ i, (q.outcome P r).good i) ∧
        ∃ u v t t' C, slotAt t < slotAt t' ∧ d.reads u t ∧ d.reads v t' ∧ d.Shows u t C ∧
          ¬ d.Shows v t' C

end Consensus.Layers.Optimistic
end

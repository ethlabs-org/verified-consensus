module
public import ConsensusLeanLayers.Combined.TodayRecovery
public import ConsensusLeanLayers.Optimistic.Level

@[expose] public section

/-! # Recovery with optimistic confirmation: the statement

The chain is renewed as in `Combined/TodayRecovery`, by a lock on a block above all old ones. The
lock can now be an optimistic one of the same slot. Then a third reason makes the block firm: three
quarters of the slot voted for it. -/

namespace Consensus.Layers.Optimistic

open Chain Finality Framed

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-- **The chain is renewed in slot `a`**, with early confirmation: a node holds a lock on a block
above height `H`, or has confirmed such a block early in this slot. The second case is needed
because a validator can sign for finality with a block that it has just confirmed, before the lock
is in its stock, and where that lock is stored depends on its limits then. Either way a lock on the
block could be written, which is all that recovery uses. -/
structure Renewed (f : Record V B) (P : Parts V B) (q : Quick V B) (r : Run V B) (g H a : Nat)
    (o : Outcome V B) : Prop extends Today.Before r f o g H (fun i => a < i) where
  good : o.GoodFrom g a
  raised : ∃ v, (∃ X ∈ P.holds r v a, H < f.height X) ∨ ∃ x ∈ q.all v a, H < f.height x.block

omit [OrderBot B] in
/-- A chain that is renewed by a lock is renewed. -/
theorem Renewed.of_lock {f : Record V B} {P : Parts V B} {q : Quick V B} {r : Run V B}
    {g H a : Nat} {o : Outcome V B} (h : Today.Renewed f P r g H a o) : Renewed f P q r g H a o :=
  ⟨h.toBefore, h.good, let ⟨v, X, hX, hh⟩ := h.raised; ⟨v, Or.inl ⟨X, hX, hh⟩⟩⟩

/-- **Recovery.** Once the chain is renewed in slot `a`, all that `Today.Recovers` claims holds from
this slot on, and what is shown early is safe. It is fast one slot later: until the vote of slot
`a + 1` a node may keep an old lock against the renewed chain, and then it need not write a new
one.

The others are few from slot `g` on. Nothing is asked of the votes before, only that each slot has
a committee, since three quarters of nobody back every block. -/
def Recovers (V B : Type) [PartialOrder B] [OrderBot B] (k c : Nat) : Prop :=
  ∀ (committee : Nat → Set V) (rank : B → Nat) (r : Run V B) (f : Record V B)
    (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : Set V) (q : Quick V B)
    (g H a : Nat),
      let P := goldilocks k c committee rank (fun v t => (K v t).limits f) r.domain q
      let o := q.outcome P r
      Runs k c committee rank r f justified K honest q → (∀ s, (committee s).Nonempty) →
        Today.FewOthers committee r g →
        3 * {v | f.Offends v}.ncard < Nat.card V → Renewed f P q r g H a o →
          Today.Recovered f P r a (o := o) ∧ q.Safe o 1 a ∧ q.Live P.size committee o 1 (a + 1)

/-- **An optimistic lock can renew the chain before any count does.** There is a run with a bad slot
before `g` and good slots from then on, in which the chain is renewed in slot `a`, but no result of
an earlier slot is above height `H`. -/
def RenewedEarly : Prop := ∃ (V B : Type) (_ : Finite V) (_ : PartialOrder B) (_ : OrderBot B)
  (k c : Nat) (committee : Nat → Set V) (rank : B → Nat) (r : Run V B) (f : Record V B)
  (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : Set V) (q : Quick V B)
  (g H a : Nat),
    let P := goldilocks k c committee rank (fun v t => (K v t).limits f) r.domain q
    let o := q.outcome P r
    2 ≤ k ∧ Runs k c committee rank r f justified K honest q ∧ Today.FewOthers committee r ∧
      3 * {v | f.Offends v}.ncard < Nat.card V ∧ Today.Renewed f P r g H a (o := o) ∧
        (∀ i ≥ g, o.good i) ∧ (∃ i < g, ¬ o.good i) ∧
          ∀ i < a, ∀ v R, r.result v i = some R → f.height R ≤ H

end Consensus.Layers.Optimistic
end

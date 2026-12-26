module
public import ConsensusLeanTest.Layers.Modules.Chain.Run

@[expose] public section

/-! # When the claims hold for a chain

The confirmed blocks are both the available and the stable output. This file has the terms under
which chains make the claims of `Generic/Claims`, as pieces: a level lists those that it offers. -/

namespace Consensus.Layers.Modules

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-- What users see. A level may have runs with more in them than the chain. -/
def chainSystem {R : Type} (chain : R → Run V B) : System V Nat B B where
  Run := R
  out
    | .final => none
    | _ => some fun r => (chain r).Confirms
  has C X := X ≤ C

/-- Two terms together: a read is covered if one of them covers it. -/
def Terms.and {V T P X : Type} {S : System V T P X} (A A' : Terms S) : Terms S where
  honest r v t := A.honest r v t ∨ A'.honest r v t
  agree c r v t w u := A.agree c r v t w u ∨ A'.agree c r v t w u
  keep c r v t w u := A.keep c r v t w u ∨ A'.keep c r v t w u
  survive r v t w u := A.survive r v t w u ∨ A'.survive r v t w u
  due c r i v t := A.due c r i v t ∨ A'.due c r i v t

/-- A calm period: `p r g s` says that slot `s` is in a period of run `r` that began in slot `g`. -/
abbrev Calm (V B : Type) := Run V B → Nat → Nat → Prop

variable (D : Design V B)

/-- All slots have been good. -/
def fromStart : Calm V B := fun r g _ => g = 0 ∧ ∀ i, r.Good D i

/-- All slots are good from slot `g` on, and `g` was `d` slots ago: locks from before `g` need time
to expire. -/
def healed (d : Nat) : Calm V B := fun r g s => (∀ i, g ≤ i → r.Good D i) ∧ g + d ≤ s

/-- The calm periods of a chain that recovers `d` slots after an outage. -/
def recovering (d : Nat) : Calm V B := fun r g s => fromStart D r g s ∨ healed D d r g s

variable {R : Type} (chain : R → Run V B)

/-- **Sleepy safety, and recovery after an outage**: what nodes confirm in a calm period is on one
chain, and every awake node confirms it in all later slots. -/
def calmTerms (p : Calm V B) : Terms (chainSystem chain) where
  honest r v s := v ∈ (chain r).awake s
  agree _ r _ s _ s' := ∃ g, p (chain r) g s ∧ p (chain r) g s'
  keep _ r _ s w s' := s < s' ∧ w ∈ (chain r).awake s' ∧ ∃ g, p (chain r) g s
  survive _ _ _ _ _ := False
  due _ _ _ _ _ := False

/-- **The output survives an outage** of less than `l` slots. What a node confirmed at least `k + 1`
slots before it, every awake node confirms from the end of the outage on. And during the outage a
node that was awake for `k` slots before it confirms nothing that conflicts with it. -/
def outageTerms (k l : Nat) : Terms (chainSystem chain) where
  honest _ _ _ := False
  agree _ r _ s w s' := ∃ m e, (chain r).Outage D k l m e ∧ s + k + 1 ≤ m ∧ m < s' ∧ s' < e ∧
    ∀ i, m ≤ i + k → i ≤ m → w ∈ (chain r).awake i
  keep _ _ _ _ _ _ := False
  survive r _ s w s' := ∃ m e, (chain r).Outage D k l m e ∧ s + k + 1 ≤ m ∧ e ≤ s' ∧
    w ∈ (chain r).awake s'
  due _ _ _ _ _ := False

/-- **Progress**: `due r X v s` says that node `v` must confirm `X` in slot `s`. -/
def dueTerms (due : R → B → V → Nat → Prop) : Terms (chainSystem chain) where
  honest _ _ _ := False
  agree _ _ _ _ _ _ := False
  keep _ _ _ _ _ _ := False
  survive _ _ _ _ _ := False
  due _ := due

/-- What users do not see, but what the claims rest on: all later votes extend a block that was
confirmed in a calm period, or long enough before an outage. -/
def Run.VotesFollow (r : Run V B) (p : Calm V B) (k l : Nat) : Prop := ∀ v s C, r.Confirms v s C →
  ((∃ g, p r g s) ∨ ∃ m e, r.Outage D k l m e ∧ s + k + 1 ≤ m) → ∀ s' > s, r.AllVoteFor s' C

end Consensus.Layers.Modules
end

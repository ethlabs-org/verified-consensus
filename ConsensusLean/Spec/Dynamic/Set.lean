module
public import ConsensusLean.Spec.Problem.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Pairing

@[expose] public section

/-! # A changing validator set

Validators deposit and exit by requests, which are transactions of a fixed format. A validator set
is given by the requests that it applies, in order, to the genesis set. -/

namespace Consensus

/-- The weight of each validator. -/
abbrev Weight (V : Type) := V → Nat

/-- Stake in a finite set of validators. -/
def mass {V : Type} (w : Weight V) (A : Finset V) : Nat := ∑ v ∈ A, w v

/-- Total captured stake. -/
def total {V : Type} [Fintype V] (w : Weight V) : Nat := mass w Finset.univ

namespace Valset
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The two request kinds. A deposit carries its amount; an exit carries none. -/
inductive RequestKind where
  | deposit (amount : Nat)
  | exit
  deriving DecidableEq

/-- A decoded request: the owner's key slot, its kind and the owner's nonce. -/
structure Request (n : Nat) where
  owner : Fin n
  kind : RequestKind
  nonce : Nat
  deriving DecidableEq

/-- The problem-fixed transaction format. `x` unpairs to `(o, rest)`: `o = 0` is ownerless,
otherwise the owner is slot `o - 1`, which must exist. `rest` unpairs to `(k, nonce)`: `k = 0`
is an exit and `k = a + 1` a deposit of amount `a`. Ownerless and malformed transactions are
not requests.

Requests are not authenticated: Tx is opaque and there is no signature check. Under the
canonical rule every well-formatted fresh request applies, including an unfunded deposit or
a forged exit, and every guarantee holds whatever a request's authorship. -/
def Request.decode (n : Nat) (x : Tx) : Option (Request n) :=
  let (o, rest) := Nat.unpair x
  let (k, nonce) := Nat.unpair rest
  if h : 0 < o ∧ o - 1 < n then
    some ⟨⟨o - 1, h.2⟩, if k = 0 then .exit else .deposit (k - 1), nonce⟩
  else none

/-- Genesis membership: one unit per key slot. A setup-dependent seed would change only
this definition. -/
def genesis (n : Nat) : Weight (Fin n) := fun _ => 1

/-- Canonical membership state: the weights and the replay keys already used. -/
abbrev MemberState (n : Nat) := Weight (Fin n) × List (Fin n × Nat)

/-- One request. A replayed `(owner, nonce)` is ignored; a deposit adds its amount to the
owner, and an exit zeroes the owner and always applies. -/
def applyRequest {n : Nat} (s : MemberState n) (q : Request n) : MemberState n :=
  if (q.owner, q.nonce) ∈ s.2 then s else
    (Function.update s.1 q.owner (match q.kind with
      | .deposit a => s.1 q.owner + a
      | .exit => 0), s.2 ++ [(q.owner, q.nonce)])

/-- Protocol key slots, fixed before a run chooses its key-to-person map. -/
abbrev Slot (V : Type) [Fintype V] := Fin (Fintype.card V)

/-- Read a slot vector over persons through the run's fixed key map. -/
def pull (e : Slot V ≃ V) (w : Weight (Slot V)) : Weight V :=
  fun v => w (e.symm v)

/-- The weights after applying the requests `H` in order to genesis. -/
def weightsOf (n : Nat) (H : List Tx) : Weight (Fin n) :=
  (H.foldl (fun s x => match Request.decode n x with
    | some q => applyRequest s q
    | none => s) (genesis n, [])).1

end Valset
end Consensus
end

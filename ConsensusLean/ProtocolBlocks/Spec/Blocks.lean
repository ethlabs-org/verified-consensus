module
public import ConsensusLean.Spec.Problem.Basic
public import Mathlib.Logic.Equiv.List
public import Mathlib.Basic.Countable.Basic

@[expose] public section

/-! # The block format of slot-based protocols

Headers, chains and the ledger that a chain encodes. The generic definition of a correct protocol
does not read this file: Goldilocks uses all of it, ePBS Goldilocks only the encoding of
transactions.

A header names its parent by an explicit root or by a digest (no digest is reserved). A chain
lists headers oldest first, the root implicit before the first. `ledgerOf` is monotone under
prefixes (`ledgerOf_prefix`, `Lemmas/Blocks/Facts`), which carries safety, nesting and
monotonicity from chains to ledgers. -/

namespace Consensus.Blocks

/-- A parent reference: the explicit root, or a digest (no reserved digest). -/
inductive ParentRef where
  | root
  | digest (d : Nat)
  deriving DecidableEq, Repr

/-- `ParentRef ≃ Option Nat` (countability). -/
def ParentRef.equiv : ParentRef ≃ Option Nat where
  toFun
    | .root => none
    | .digest d => some d
  invFun
    | none => .root
    | some d => .digest d
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

instance : Countable ParentRef := ParentRef.equiv.injective.countable

/-- A header: parent, position (slot or height), encoded payload (written by
the engine), protocol information (e.g. a round). -/
structure Header (Info : Type) where
  /-- The parent: the root or a digest. -/
  parent : ParentRef
  /-- The position: a slot or a height. -/
  pos : Nat
  /-- The encoded payload; the engine writes it. -/
  input : Nat
  /-- Protocol information. -/
  info : Info
  deriving DecidableEq

/-- `Header Info ≃ ParentRef × Nat × Nat × Info` (countability). -/
def Header.equiv (Info : Type) : Header Info ≃ ParentRef × Nat × Nat × Info where
  toFun h := (h.parent, h.pos, h.input, h.info)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {Info : Type} [Countable Info] : Countable (Header Info) :=
  (Header.equiv Info).injective.countable

/-- A chain: headers oldest first, the root implicit before the first. -/
abbrev Chain (Info : Type) := List (Header Info)

/-! ## Transactions in blocks -/

/-- Encode a list of transactions as a natural number. -/
def encodeTxs (xs : List Tx) : Nat := Encodable.encode xs

/-- Decode a header input; an invalid code decodes to no transactions. -/
def decodeTxs (n : Nat) : List Tx := (Encodable.decode n).getD []

/-- The ledger of a chain: the decoded inputs in chain order, first occurrence
of each transaction kept. -/
def ledgerOf {Info : Type} (c : Chain Info) : Ledger :=
  (c.flatMap (decodeTxs ∘ Header.input)).eraseDups

end Consensus.Blocks
end

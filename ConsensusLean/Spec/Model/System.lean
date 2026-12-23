module
public import ConsensusLean.Spec.Model.Conditions

@[expose] public section

/-! # Slashable validators and hash collisions (L1)

Evidence is generic: a validator is slashable on a set of objects if two of
them (possibly the same one) are signed by its key (through the run's PKI) and
the protocol's rule `conflicts` convicts them.

The hash is arbitrary run data. `HashCollision`: two distinct observed items
with one digest. No digest is reserved: a root (such as a genesis block) is an
explicit constructor of the protocol's parent references, not a digest. An
item is observed if it occurs in an object that a node released or
received while honest, at any depth, under any signature; this is exactly the set of items
whose digests the engine passes to honest code. Honest code still chooses what
it signs, so collision resistance is an assumption about the deployed hash, not
a theorem. -/

namespace Consensus.Model

variable {V : Type} [Fintype V] [DecidableEq V]

namespace Run

variable {O : OutputSchema} {F : ProtocolFamily O} {E : Env V} (rho : Run F E)

/-- `x` is slashable on the objects `A`. -/
def Slashable (A : Set (protoOf F E).Object) (x : V) : Prop :=
  ∃ o ∈ A, ∃ o' ∈ A, rho.signerOf o = some x ∧ rho.signerOf o' = some x ∧
    (protoOf F E).conflicts o o' = true

/-- An item is observed: it is said by an object nodes saw while honest. -/
def ObservedItem (x : (protoOf F E).Item) : Prop :=
  ∃ o ∈ rho.Observed, o.item? = some x

/-- A hash collision was observed: two distinct observed items with one
digest. -/
def HashCollision : Prop :=
  ∃ x y, x ≠ y ∧ rho.ObservedItem x ∧ rho.ObservedItem y ∧ rho.hash x = rho.hash y

end Run

/-- The runs that the proofs work on: the rules of a run, and no forged signature. No certified
statement reads this definition; those that ask for clean runs state the two conditions themselves
(`CleanAt` in `Spec/Occurs`). The statements about chain shapes use it, through the system view
(`Milestones/SysOf`), and so does the older form of the statements with a changing validator set. -/
structure Run.ExecutionValid {O : OutputSchema} {F : ProtocolFamily O} {E : Env V} (rho : Run F E) :
    Prop extends rho.StructuralValid where
  unforged : ¬ rho.Forgery

end Consensus.Model

end

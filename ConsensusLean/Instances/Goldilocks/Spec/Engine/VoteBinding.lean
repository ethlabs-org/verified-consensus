module
public import ConsensusLean.ProtocolBlocks.Spec.Roles
public import ConsensusLean.Spec.Model.Protocol
public import ConsensusLean.Instances.Goldilocks.Spec.AC.State

@[expose] public section

/-! # Who signs head votes

A `VoteBinding` says in which role a head vote is signed and gives the rule that selects the keys
of that role. With `stock` every validator is eligible to vote in the poll role. With `committee`
each slot has a committee: the rule either names its keys (`.fixed`), and then every slot has the
same committee, or fixes only their number (`.sized`), and then each run chooses them slot by slot.
The same choice fixes whose participation the regimes watch and the committee size that the
available chain counts votes against. -/

namespace Consensus.Goldilocks.AsChainShape

open Blocks Shape
open Consensus.Model (Public SelSpec)

/-- The historical roles and public selection used by available-chain votes. -/
structure VoteBinding where
  /-- Signing kinds, independent of scheduled actions. -/
  Kind : Type
  decKind : DecidableEq Kind
  /-- Public selection specification for each kind. -/
  kindSel : (pub : Public) → Kind → SelSpec pub.n
  /-- The kind observed by available-chain participation. -/
  participationKind : Option Kind
  /-- Every kind's selection is nonempty at a nonempty population: a sized selection asks for at
  least one key, a fixed one names at least one. -/
  committeeSize_pos : ∀ (pub : Public) (k : Kind), 0 < pub.n →
    match kindSel pub k with
    | .sized m => 1 ≤ m
    | .fixed keys => keys.Nonempty

attribute [instance] VoteBinding.decKind

/-- Vote authentication uses the same kind as public participation. -/
def VoteBinding.voteRole (B : VoteBinding) (s : Slot) : ShapeRole B.Kind :=
  match B.participationKind with
  | none => .poll
  | some k => .duty s k

/-- The available-chain denominator is the size admitted by the participation selection. -/
def VoteBinding.committeeSize (B : VoteBinding) (pub : Public) : Nat :=
  match B.participationKind with
  | none => pub.n
  | some k => match B.kindSel pub k with
    | .sized m => min m pub.n
    | .fixed keys => keys.card

/-- Population-wide votes retain the poll role and the original empty kind. -/
def stock : VoteBinding where
  Kind := Empty
  decKind := inferInstance
  kindSel := fun _ k => k.elim
  participationKind := none
  committeeSize_pos := fun _ k => k.elim

/-- The historical committee vote role; no additional scheduled action is needed. -/
inductive VoteKind where
  | vote
  deriving DecidableEq

/-- A committee uses the same codec and state machine as the population binding. Its selection is
nonempty at every nonempty population (`hsel`). -/
def committee (selection : (pub : Public) → SelSpec pub.n)
    (hsel : ∀ pub : Public, 0 < pub.n →
      match selection pub with
      | .sized m => 1 ≤ m
      | .fixed keys => keys.Nonempty) : VoteBinding where
  Kind := VoteKind
  decKind := inferInstance
  kindSel := fun pub _ => selection pub
  participationKind := some .vote
  committeeSize_pos := fun pub _ => hsel pub

/-- Install historical own-role permission only for the committee binding.
Restart keeps this stored permission through `acRestart`. -/
def VoteBinding.installVote (B : VoteBinding) {n : Nat}
    (p : ShapeRole B.Kind → Bool) (a : AC.ACState n) : AC.ACState n :=
  match B.participationKind with
  | none => a
  | some _ => { a with mayVote := fun s => p (B.voteRole s) }

end Consensus.Goldilocks.AsChainShape

end

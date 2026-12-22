module
public import ConsensusLean.Instances.Goldilocks.Spec.Engine.VoteBinding
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Client

@[expose] public section

/-! # The messages of a Goldilocks node

The wire types, the canonical signed objects, the check of a head vote's membership proof, and
the slashing rule.

* **Wire format.** A block is a header item signed in role `.proposer s`: `pos` the slot,
  `input` the encoded transactions (`Block.input`), `info` the FG payload (the attestation list)
  and the AC payload (votes, support votes) in an `n`-independent encoding (`WireAtt`,
  `WireVote`: the validator index as a number; a header is read back through `decodeInfo`, and
  a block whose indices do not decode is dropped).
* **Votes and attestations.** A vote and an attestation are `.data` bodies signed by their
  validator (`voteObj`, `attObj`), a vote in the binding's vote role of its slot and an
  attestation in the `.poll` role. The vote role of slot `s` is `binding.voteRole s`: `.poll` for
  the `stock` binding, `.duty s .vote` for a `committee`.
* **What a block carries.** The canonical objects of its attestations (`payloadObjs`), so a node
  can later carry them on in its own blocks (the engine releases only carried objects it has
  seen). Its declared head votes are header data, not carried objects: a block carries no vote.
* **What a node reads.** Only an object in canonical form makes a node call (`blockObj`,
  `voteObj` with a valid proof, `attObj`; read back by `decodeBlock`, `decodeVoteObj` and
  `decodeAttObj`). Any other object makes no call. A delivery also processes, recursively, the
  objects that an object carries, whether or not the object itself makes a call. The exception is
  a block-shaped object that fails the wire checks, is of a future slot or is refused by the FG:
  then nothing it carries is processed (`NodeAsChainShape.Refuses`; composition.tex §"Blocks").
* **Slashing rule.** `conflicts` is `FG.slashable` on two canonical attestation objects. -/

namespace Consensus.Goldilocks.AsChainShape

open Blocks Shape
open AC (Vote Payload)

/-! ## Wire types -/

/-- The output identifiers of the Goldilocks shape. -/
inductive Out where
  | confirmed
  | finalized
  deriving DecidableEq, Repr

/-- The schema: `confirmed` serves the available and the stable capability, `finalized` the
final one. -/
def schema : OutputSchema :=
  ⟨Out, fun
    | .available => some .confirmed
    | .stable => some .confirmed
    | .final => some .finalized⟩

/-- An attestation on the wire: `FG.Att` with the validator index as a number. -/
structure WireAtt where
  val : Nat
  h : Nat
  T : Nat
  timeout : Bool
  fin : Option (Nat × Nat)
  deriving DecidableEq

/-- `WireAtt` as a tuple. -/
def WireAtt.equiv : WireAtt ≃ Nat × Nat × Nat × Bool × Option (Nat × Nat) where
  toFun a := (a.val, a.h, a.T, a.timeout, a.fin)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `WireAtt` is countable through `WireAtt.equiv`. -/
instance : Countable WireAtt := WireAtt.equiv.injective.countable

/-- A vote on the wire: `AC.Vote` with the validator index as a number. -/
structure WireVote where
  val : Nat
  slot : Nat
  head : Nat
  deriving DecidableEq

/-- `WireVote` as a tuple. -/
def WireVote.equiv : WireVote ≃ Nat × Nat × Nat where
  toFun v := (v.val, v.slot, v.head)
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `WireVote` is countable through `WireVote.equiv`. -/
instance : Countable WireVote := WireVote.equiv.injective.countable

/-- A header's protocol data: the attestation list, the votes and the support votes. -/
abbrev Info := List WireAtt × List WireVote × List WireVote

/-- The encoding of an attestation. -/
def encodeAtt {n : Nat} (a : FG.Att n) : WireAtt := ⟨a.val, a.h, a.T, a.timeout, a.fin⟩

/-- The decoding of an attestation; none if the index is not a validator. -/
def decodeAtt (n : Nat) (w : WireAtt) : Option (FG.Att n) :=
  if h : w.val < n then some ⟨⟨w.val, h⟩, w.h, w.T, w.timeout, w.fin⟩ else none

/-- The encoding of a vote. -/
def encodeVote {n : Nat} (v : Vote n) : WireVote := ⟨v.val, v.slot, v.head⟩

/-- The decoding of a vote; none if the index is not a validator. -/
def decodeVote (n : Nat) (w : WireVote) : Option (Vote n) :=
  if h : w.val < n then some ⟨⟨w.val, h⟩, w.slot, w.head⟩ else none

/-- The header data of a block with attestations `atts` and AC payload `p`. -/
def encodeInfo {n : Nat} (atts : List (FG.Att n)) (p : Payload n) : Info :=
  (atts.map encodeAtt, p.1.map encodeVote, p.2.map encodeVote)

/-- The attestations and the AC payload a header's data encodes, if every index decodes. -/
def decodeInfo (n : Nat) (i : Info) : Option (List (FG.Att n) × Payload n) := do
  let atts ← i.1.mapM (decodeAtt n)
  let votes ← i.2.1.mapM (decodeVote n)
  let support ← i.2.2.mapM (decodeVote n)
  pure (atts, (votes, support))

/-- The protocol data a node signs in the `.poll` role, or relays unsigned (`n`-independent, as
`Info`: the family fixes one body type for every parameter set). -/
inductive Body where
  /-- A head vote (an AC message) with its membership proof `z`, signed together. -/
  | vote (v : WireVote) (z : Nat)
  /-- An FG attestation. -/
  | att (a : WireAtt)
  /-- The unsigned relay wrapper; its carried objects are the relayed ones. -/
  | relay
  /-- Forwarding tag with a claimed acceptance time. Authentication and actual acceptance
  provenance are established separately. -/
  | forward (acceptedAt : Time)
  /-- A fresh vote admission, authenticated by the enclosing poll signer rather than the
  vote's author. The carried canonical vote is processed recursively. -/
  | voteForward (admittedAt : Time) (vote : WireVote)
  deriving DecidableEq

/-! ## Signed objects -/

/-- The single wire carrier, parameterised by the vote binding. -/
abbrev Wire (n : Nat) (binding : VoteBinding := stock) := ShapeObj n binding.Kind Info Body

variable {binding : optParam VoteBinding stock}

/-- The canonical object of a vote with proof `z`: signed by its validator in the binding's
effective vote role, carrying nothing. -/
def voteObj {n : Nat} (v : Vote n) (z : Nat) :
    Wire n (binding := binding) :=
  .mk (.signed v.val (binding.voteRole v.slot)) (.data (.vote (encodeVote v) z)) []

/-- The vote data a vote body claims: its decoded signer, in the binding's vote role of its
slot. -/
def voteClaim (n : Nat) (w : WireVote) : Option (Fin n × ShapeRole binding.Kind) :=
  (decodeVote n w).map fun v => (v.val, binding.voteRole v.slot)

/-- The delegated vote bodies: the standalone head vote, and nothing else. -/
def voteBody : Body → Bool
  | .vote _ _ => true
  | _ => false

/-- **The presented signed vote** of a received object: a head-vote body signed by its decoded
validator in the binding's vote role of its slot, carrying nothing, with its claimed signer, role,
vote data and proof. A parser, not a membership test; `none` for anything else. -/
def presented {n : Nat} :
    Wire n (binding := binding) →
      Option ((Fin n × ShapeRole binding.Kind × WireVote) × Nat)
  | .mk (.signed k r) (.data (.vote w z)) [] =>
      match decodeVote n w with
      | some v => if k = v.val ∧ r = binding.voteRole v.slot then some ((k, r, w), z) else none
      | none => none
  | _ => none

/-- **The vote authentication a Goldilocks node holds** (installed at `init`, kept across restarts):
`check k r w z` verifies the proof `z` shown with vote data `w` claimed signed by key `k` in role
`r`; `own r w` gives the proof for the node's *own* vote data `w` in role `r` (`none` when its key
is not selected for `r`). -/
structure VoteAuth (n : Nat) (binding : VoteBinding := stock) where
  check : Fin n → ShapeRole binding.Kind → WireVote → Nat → Bool
  own : ShapeRole binding.Kind → WireVote → Option Nat

/-- How a node authenticates votes, from what it can prove and check about membership. A vote's
proof is about its body with the proof itself left out (`0`). A check also asks that the vote data
claims this signer and role. -/
def voteAuth {n : Nat} (m : Model.Membership n (ShapeRole binding.Kind) Body) :
    VoteAuth n binding where
  check k r w z := decide (voteClaim n w = some (k, r)) && m.check k r (.vote w 0) z
  own r w := (m.own r).map fun f => f (.vote w 0)

/-- The canonical object of an attestation: signed by its validator in its effective role (`.poll`),
carrying nothing. -/
def attObj {n : Nat} (a : FG.Att n) :
    Wire n (binding := binding) :=
  .mk (.signed a.val .poll) (.data (.att (encodeAtt a))) []

/-- The objects a block carries: the canonical objects of its attestations. Its AC payload, the
declared head votes and their support list, carries no vote object. -/
def payloadObjs {n : Nat}
    (atts : List (FG.Att n)) (_p : Payload n) : List (Wire n (binding := binding)) :=
  atts.map (attObj (binding := binding))

/-- A standalone attestation object: an attestation body signed in the `.poll` role, carrying
nothing (the shape of `attObj`, whether or not its body decodes). -/
def IsAttObj {n : Nat} : Wire n (binding := binding) → Prop
  | .mk (.signed _ .poll) (.data (.att _)) [] => True
  | _ => False

/-- **The FG attestation objects**, the slow messages of Goldilocks (`Model.Protocol.slow`): a
standalone attestation (`IsAttObj`), and an unsigned relay wrapper whose carried
list is nonempty and consists of standalone attestations only. Every other object is delivered
strictly before `ΔAC`: blocks (with the attestations they carry), votes, `.forward` and
`.voteForward` wrappers, the empty relay wrapper, and a mixed relay wrapper (attestations relayed
together with a block or a vote).

Model choice (`docs/decisions.md` §"Network and delivery"): attestations bundled with a block or
a vote in one relay wrapper are delivered strictly before `ΔAC`, the bound of the bundle; so such
attestations reach the other nodes within the ordinary delay. -/
def isFGAtt {n : Nat} : Wire n (binding := binding) → Prop
  | .mk .none (.data .relay) cs => cs ≠ [] ∧ ∀ c ∈ cs, IsAttObj (binding := binding) c
  | o => IsAttObj (binding := binding) o

/-- The slashing rule: two canonical attestation objects whose attestations are `slashable`
(E1/E2 of fg.tex). -/
def conflicts {n : Nat} :
    Wire n (binding := binding) → Wire n (binding := binding) → Bool
  | .mk (.signed k .poll) (.data (.att w)) [], .mk (.signed k' .poll) (.data (.att w')) [] =>
      match decodeAtt n w, decodeAtt n w' with
      | some a, some b => decide (k = a.val ∧ k' = b.val ∧ FG.slashable a b)
      | _, _ => false
  | _, _ => false

end Consensus.Goldilocks.AsChainShape

end

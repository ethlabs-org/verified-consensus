module
public import ConsensusLeanTest.Layers.Combined.TodayEpbsQuick
public import ConsensusLeanTest.Layers.Slots.EpbsToday

@[expose] public section

/-! # A run of today's ePBS engine, read as a run of the paper level

How a run of `Combined/TodayEpbsQuick` is read off a run of today's ePBS engine.
`EpbsRunObligations` states what has to be proved about it.

The reading goes through the state of each node at the cuts of the run (`Reads.atCut`) and through
the log of its component calls (`eventLog`). `D` is the message delay of the engine.

| On paper | In the engine |
| --- | --- |
| a block | its root (`Name`). `a ≤ b` is ancestry among the blocks that honest nodes held |
| a place | a block, and whether its payload is open, there or missed: today's `Node` |
| what a node has at time `T` | its state at `T·D`, after a restart and before the tick |
| the same, if it votes early | its state in the call in which it votes (`votingEarly`) |
| a vote | an entry of the HEAD pool, up to the count of the slot |
| a vote of the payload committee | an entry of the PTC pool, up to the count of the slot |
| a result | what the node saved when it counted the slot |
| an early confirmation | a check of the engine that finds a block (`checks`, `finds`) |
| a sleeping node | not up. When it wakes up it restarts, and has lost both pools |
| voters, others, leaders | those of `Slots/World` |

**Locks** are not read off. On paper they follow from the votes, the results and the early
confirmations, and the engine's node keeps the same ones. That is part of what has to be proved.

A vote for something that does not fit its slot supports nothing in the engine. It is read as a vote
for a block that never comes, and different targets stay different (`target`, `reports`). -/

namespace Consensus.Layers.Slots

open Consensus EpbsGoldilocks Chain Epbs Framed TodayEpbs

namespace EpbsRun

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
  (r : (epbsSystem ep V).Run)

/-- The parameters of the run. -/
abbrev params : Goldilocks.AC.ACParams := clock ep (Model.pubOf r.1) Fintype.card_pos

/-! ## Blocks -/

/-- A block, by its root. The run is a parameter because it gives the order. -/
@[ext] structure Name (r : (epbsSystem ep V).Run) where
  root : Nat

variable {r} in
/-- The name is that of this block, and some honest node held it. -/
def Is (a : Name r) (A : Beacon (Fintype.card V)) : Prop := A ∈ HonestBlocks r ∧ A.root = a.root

variable {r} in
/-- **The order of blocks**: ancestry, and genesis is below all, also below unknown roots. -/
def Below (a b : Name r) : Prop := a = b ∨ a.root = ep.genesisRoot ∨
  ∃ A B, Is a A ∧ Is b B ∧ Goldilocks.Anc (HonestBlocks r) A B

/-- **The laws of the order**, which make names blocks of a tree with genesis below all. -/
class Ordered : Prop where
  trans : ∀ a b c : Name r, Below a b → Below b c → Below a c
  antisymm : ∀ a b : Name r, Below a b → Below b a → a = b

variable {r}

instance [h : Ordered r] : PartialOrder (Name r) where
  le := Below
  le_refl _ := Or.inl rfl
  le_trans := h.trans
  le_antisymm := h.antisymm

/-- Genesis is the lowest block. -/
instance [Ordered r] : OrderBot (Name r) where
  bot := ⟨ep.genesisRoot⟩
  bot_le _ := Or.inr (Or.inl rfl)

/-- The block says that it is on the payload of its parent. -/
def onPayload (a : Name r) : Prop := ∃ A, Is a A ∧ A.acPayload.parentPayload.isSome

open Classical in
/-- The slot of a block. One that never comes gets slot 1, since it is above genesis. -/
noncomputable def slot (a : Name r) : Nat := if h : ∃ A, Is a A then h.choose.slot else 1

/-! ## Places and votes -/

variable (r) in
/-- A place of the run. -/
abbrev Spot : Type := Place (onPayload (r := r))

/-- What today's node says about a payload. -/
def payload : Status → Payload
  | .pending => .open
  | .full => .paid
  | .empty => .missed

variable (r) in
/-- A node of today's refined tree, as a place. -/
def spot (x : Node) : Spot r := ⟨⟨x.root⟩, payload x.status⟩

variable (r) in
/-- Names of blocks that never come, one for each number. They are above all roots that honest nodes
held. -/
noncomputable def never (i : Nat) : Name r := ⟨sSup {a | ∃ A ∈ HonestBlocks r, A.root = a} + 1 + i⟩

open Classical in
variable (r) in
/-- **What a vote of slot `s` is for.** If the target does not fit the slot, or no honest node ever
held the block, it is a block that never comes. -/
noncomputable def target (s : Nat) (x : Node) : Spot r :=
  if ∃ A ∈ HonestBlocks r, A.root = x.root ∧ A.slot ≤ s ∧ (A.slot = s → x.status = .pending)
  then spot r x
  else
    let side := match x.status with | .pending => 0 | .full => 1 | .empty => 2
    ⟨never r (3 * x.root + side), .open⟩

open Classical in
variable (r) in
/-- **What a vote of the payload committee says.** With a wrong digest it speaks of a payload that
never comes. -/
noncomputable def reports (y : Sample) : Name r × Bool :=
  if ∃ A ∈ HonestBlocks r, A.root = y.root ∧ A.acPayload.bid.digest = y.digest
  then (⟨y.root⟩, y.yes)
  else (never r (Nat.pair (Nat.pair y.root y.digest) y.yes.toNat), false)

open Classical in
/-- **A block as a proposal**: on its parent, with or without the payload, and with the votes of the
slot before that it lists. Votes of other slots that it lists are ignored. -/
noncomputable def proposal (a : Name r) : Proposal V (Spot r) :=
  if h : ∃ A, Is a A then
    let A := h.choose
    let ballot := fun y : HeadVote (Fintype.card V) =>
      ((r.2.key y.signer, target r (A.slot - 1) y.target) : V × Spot r)
    let held := {y | y ∈ A.acPayload.heads.held ∧ y.slot + 1 = A.slot}
    { block := ⟨a, .open⟩
      parent := ⟨⟨A.parent.getD ep.genesisRoot⟩,
        if A.acPayload.parentPayload.isSome then .paid else .missed⟩
      votes := ⟨ballot '' held, ballot '' {y ∈ held | y ∈ A.acPayload.heads.support}, 4 * A.slot⟩ }
  else ⟨⟨a, .open⟩, ⟨⟨ep.genesisRoot⟩, .missed⟩, ⟨∅, ∅, 0⟩⟩

/-! ## Finality -/

open Classical in
/-- **The chain state of a block**, in the store of an honest node that has it. -/
noncomputable def chain (a : Name r) : Goldilocks.FG.ChainState (Fintype.card V) :=
  if h : ∃ st : Goldilocks.Store (params r).toParams (Header (Fintype.card V)),
      (∃ y i t, i ≤ r.2.events.length ∧ 0 ≤ t ∧ (∀ k < i, evtTime r k ≤ t) ∧
        r.2.point.HonestAt y t ∧ st = (Reads.atCut r y i).node.fg) ∧ ∃ A ∈ st.tree, A.root = a.root
  then h.choose.σ a.root else Goldilocks.FG.ChainState.init (params r).toParams.fg

/-- The attestations on the chain of a block. -/
def onChain (a : Name r) : Set (Goldilocks.FG.Att (Fintype.card V)) :=
  {x | ∃ b B, Below b a ∧ Is b B ∧ x ∈ B.fgPayload}

open Classical in
variable (r) in
/-- **What chains record of finality.** It speaks of blocks, so all payloads are open. -/
noncomputable def record : Finality.Record V (Spot r) where
  height X := (chain X.block).h
  final X := let σ := chain X.block
    if 0 < σ.hF then some (σ.hF, ⟨⟨σ.F⟩, .open⟩) else none
  leaving X := {x | ∃ y ∈ onChain X.block, x = (r.2.key y.val, y.h, ⟨⟨y.T⟩, .open⟩)}
  finalizing X := {x | ∃ y ∈ onChain X.block, ∃ p, y.fin = some p ∧
    x = (r.2.key y.val, p.1, ⟨⟨p.2⟩, .open⟩)}

/-- The pair that a chain has justified last. -/
noncomputable def justified (X : Spot r) : Option (Nat × Spot r) :=
  let σ := chain X.block
  if 0 < σ.hj then some (σ.hj, ⟨⟨σ.J⟩, .open⟩) else none

/-! ## What a node has at a moment -/

variable (r) in
/-- The time of step `T`. -/
def time (T : Nat) : Time := (T : Time) * r.1.ΔAC

variable (r) in
/-- **A moment of a node**: the state of its chain and the store of its finality part. -/
structure Moment where
  ac : State (Fintype.card V)
  fg : Goldilocks.Store (params r).toParams (Header (Fintype.card V))

namespace Moment

variable (m : Moment r)

/-- **The places that the node has**: its blocks, with the payload if this is there too. -/
def has : Set (Spot r) := {X | ∃ A ∈ m.fg.tree, A.root = X.block.root ∧
  (X.payload = .paid → ReadyPayload A m.ac.holds m.ac.sampled id)}

/-- Its finalized block. -/
def root : Spot r := ⟨⟨m.fg.F.root⟩, .open⟩

/-- What it knows of finality. -/
def known : Known (Spot r) where
  chains := m.has
  root := m.root
  justified := if 0 < m.fg.hj then some (m.fg.hj, ⟨⟨m.fg.J.root⟩, .open⟩) else none

/-- **The votes of slot `s`** that came before the slot is counted. The pool can get more after
that, which nobody uses. -/
def heads (s : Nat) : Votes V (Spot r) :=
  {x | ∃ y t, (y, t) ∈ m.ac.heads ∧ t < time r (4 * s + 6) ∧ y.slot = s ∧
    x = (r.2.key y.signer, target r s y.target)}

/-- The votes of the payload committee of slot `s`, up to the same time. -/
def payloads (s : Nat) : PayloadVotes V (Name r) :=
  {x | ∃ y t, (y, t) ∈ m.ac.ptc ∧ t < time r (4 * s + 6) ∧ y.slot = s ∧
    x = (r.2.key y.signer, reports r y.target)}

/-- The proposals of slot `s` that extend its root. -/
def offers (s : Nat) : Set (Proposal V (Spot r)) :=
  {Q | ∃ A ∈ m.fg.toFrame.tree, A.slot = s ∧ Q = proposal ⟨A.root⟩}

/-- It got at most one signed block of slot `s`. -/
def lone (s : Nat) : Prop :=
  ∀ a b, (s, a) ∈ m.ac.proposalReceipts → (s, b) ∈ m.ac.proposalReceipts → a = b

end Moment

/-! ## The moments that count -/

variable (r) in
/-- The events before the tick of step `T`. A restart at the time of the tick is one of them. -/
noncomputable def cut (T : Nat) : Nat := r.2.events.countP fun e =>
  decide (e.time < time r T ∨ e.time = time r T ∧ e.phase = 0)

variable (r) in
/-- **Node `v` at time `T`**, before its tick. -/
noncomputable def atTick (v : V) (T : Nat) : Moment r :=
  let n := (Reads.atCut r v (cut r T)).node
  ⟨n.ac, n.fg⟩

open Classical in
/-- The finality part after a call. -/
noncomputable def stored {sp : Goldilocks.AC.ACParams}
    (st : Goldilocks.Store sp.toParams (Header sp.n)) :
    Goldilocks.Cut (epbsAC sp) → Goldilocks.Store sp.toParams (Header sp.n)
  | .fg (.block B true) => (st.onBlock B).getD st
  | .fg (.attestation a) => st.onAttestation a
  | _ => st

variable (r) in
/-- Node `v` in event `k`, before call `j` of this event. -/
noncomputable def before (v : V) (k j : Nat) : Moment r :=
  let n := (Reads.atCut r v k).node
  { ac := ((eventLog r v k)[j]?).elim n.ac (·.acPre)
    fg := ((eventLog r v k).take j).foldl (fun st e => stored st e.cut) n.fg }

open Classical in
/-- The state with what a call brings: a message or a block. Today's node takes this first, and then
checks if it can confirm early or vote. -/
noncomputable def taking {sp : Goldilocks.AC.ACParams} (A : State sp.n) (t : Time) :
    (epbsAC sp).Call → State sp.n
  | .message x => AC.receive sp (eraseState A) t x
  | .block B => let A := eraseState A
      if ∃ C u, (C, u) ∈ A.blocks ∧ C.root = B.root then A
      else { A with blocks := (eraseBlock B, t) :: A.blocks }
  | _ => eraseState A

variable (r) in
/-- **The call in which node `v` votes early** in slot `s`, before 1 delay is over, and the moment
at which it looks for its head. A node that is no member of the committee settles its locks in the
same way, and sends nothing. -/
def votingEarly (v : V) (s : Nat) (m : Moment r) : Prop :=
  ∃ k j e ℓ, (eventLog r v k)[j]? = some e ∧ e.cut = .ac ℓ ∧ evtTime r k < time r (4 * s + 1) ∧
    e.acPre.voted ≠ (s : Int) ∧ e.acPost.voted = (s : Int) ∧
      m = { before r v k j with ac := taking e.acPre (evtTime r k) ℓ.call }

open Classical in
variable (r) in
/-- **The moment at which the level reads node `v` at time `T`**: in the delay in which it votes,
when it votes. -/
noncomputable def «at» (v : V) (T : Nat) : Moment r :=
  if h : T % 4 = 1 ∧ ∃ m, votingEarly r v (T / 4) m then h.2.choose else atTick r v T

/-! ## Early confirmations -/

/-- **What today's check finds** at time `t`, if anything. -/
noncomputable def finds (t : Time) (m : Moment r) : Option Node :=
  let sp := params r
  let Φ := eraseFrame m.fg.toFrame
  Confirmation.optimisticSelect sp Φ t (AC.joined sp m.ac t) (AC.veto sp m.ac Φ t)
    (m.ac.headView Φ (sp.slot t) ⊤)

variable (r) in
/-- **The moments at which today's node checks** in event `k`: with each message and each block that
it takes, before it may vote, and again with its own vote. -/
noncomputable def checks (v : V) (k : Nat) : List (Moment r) :=
  let t := evtTime r k
  (List.range (eventLog r v k).length).flatMap fun j => match (eventLog r v k)[j]? with
    | some e => match e.cut with
      | .ac ℓ => (match ℓ.call with
          | .message _ | .block _ => [{ before r v k j with ac := taking e.acPre t ℓ.call }]
          | _ => []) ++ ℓ.emits.filterMap fun x => match x.msg with
          | .head _ => some { before r v k j with ac := AC.receive (params r) x.readPoint t x.msg }
          | _ => none
      | .fg _ => []
    | none => []

section Ordered

variable [Ordered r]

/-- A check that found `x`, as an early confirmation of slot `s`. -/
noncomputable def write (m : Moment r) (s d : Nat) (x : Node) : Write V (Spot r) where
  block := spot r x
  votes := ⟨m.heads s, {y ∈ m.heads s | y.2 ∈ m.has ∧ m.root ≤ y.2}, 4 * s + d⟩
  limits := m.known.limits (record r)

open Classical in
variable (r) in
/-- **What nodes confirm early** in slot `s`, in its order: before the vote of the node (`1`), and
from its vote on (`2`). -/
noncomputable def quick : Quick V (Spot r) := fun v s d =>
  ((List.range r.2.events.length).filter fun k => (params r).slot (evtTime r k) = s).flatMap
    fun k => (checks r v k).filterMap fun m =>
      if d = 1 ∧ m.ac.voted ≠ (s : Int) ∨ d = 2 ∧ m.ac.voted = (s : Int) then
        (finds (evtTime r k) m).map (write m s d) else none

/-! ## The run -/

variable (r) (c W η : Time)

/-- **The run of the chain.** Who votes early may fall asleep after it. -/
noncomputable def run : Chain.Run V (Spot r) :=
  let w := epbsToday r c W η
  { voters := fun s => ↑(w.voters s)
    others := fun s => ↑(w.others s)
    up := fun s d => {v | v ∈ w.up s d ∧ time r (4 * s + d) ≤ r.2.horizon ∨
      d = 5 ∧ ∃ m, votingEarly r v (s + 1) m}
    vote := fun s v => target r s (w.vote s v)
    seen := fun v s d => (EpbsRun.at r v (4 * s + d)).heads s
    has := fun v t => (EpbsRun.at r v t).has
    root := fun v t => (EpbsRun.at r v t).root
    early := fun s => {v | ∃ m, votingEarly r v s m}
    result := fun v s =>
      ((Reads.atCut r v r.2.events.length).node.ac.saved s).map (spot r)
    received := fun s v => {Q ∈ (EpbsRun.at r v (4 * s + 1)).offers s | 0 < s}
    leaders := fun s => {x | ∃ m b, (x.1, m) ∈ w.proposed s ∧ w.brings m ⟨b, .pending⟩ ∧
      x.2 = proposal ⟨b⟩} }

/-- What nodes know of finality. -/
noncomputable def knows (v : V) (t : Nat) : Known (Spot r) := (EpbsRun.at r v t).known

omit [Ordered r] in
/-- **The votes of the payload committees**, and whether a node got a second block of a slot. -/
noncomputable def mail : Mail V (Name r) where
  votes v s d := (EpbsRun.at r v (4 * s + d)).payloads s
  lone v t := (EpbsRun.at r v t).lone (t / 4)

omit [Ordered r] in
/-- **The payload committees.** An honest member that votes is awake for it. Who turns faulty before
the slot is counted, within the look-ahead, is one of the others. -/
noncomputable def members : Members V (Name r) :=
  let w := epbsToday r c W η
  let ballot := fun s x y => (.ptc ⟨r.2.ownKey x, s, y⟩ : Message (Fintype.card V))
  { honest := fun s => {x | (w.view s).HonestAt x (w.time s 2) ∧ ∃ y t,
      r.2.releases x (Wire.acObj (r.2.ownKey x) (ballot s x y)) t}
    others := fun s => {x | r.2.ownKey x ∈ r.2.sel (.ptc s) ∧ x ∈ (w.view s).faultyAt (w.time s 2)}
    tells := fun s x =>
      have : Nonempty Sample := ⟨⟨0, 0, false⟩⟩
      reports r (EpbsToday.released r x (ballot s x)) }

omit [Ordered r] in
/-- The validators that are honest throughout. Their nodes may sleep. -/
def honest : Set V := {v | v ∉ r.2.faultyAt r.2.horizon}

omit [Ordered r] in
/-- The HEAD committee of a slot. -/
noncomputable def committee (s : Nat) : Set V := ↑((epbsToday r c W η).committee s)

end Ordered

end EpbsRun

end Consensus.Layers.Slots
end

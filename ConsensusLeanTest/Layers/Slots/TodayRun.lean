module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Interface
public import ConsensusLeanTest.Layers.Optimistic.Nodes
public import ConsensusLeanTest.Layers.Slots.Today

@[expose] public section

/-! # A run of today's engine, read as a run of nodes

How the run of `Combined/TodayCalls` is read off a run of today's engine. `TodayRunObligations`
states what has to be proved about it.

The reading goes through today's trace (`simTraceAt`), which lists all handler calls of all nodes as
*cuts*, in their order. Today's proofs show that the engine makes exactly these calls. `D` is the
message delay of the engine.

| In a run of nodes | In today's run |
| --- | --- |
| a block | its root (`Name`). `a ≤ b` is ancestry among the blocks that honest nodes held |
| step `T` | restarts after `(T - 1)·D` and up to `T·D`, then all else before `T·D`, then the tick |
| a call | a cut that accepts a block, gets a vote, casts one, or restarts |
| `own v T` | the block that the node accepts within its tick at `T·D` |
| `signs v T` | the pairs of the attestations that it signs at `T·D`, targets and timeouts alike |
| `up v T` | honest and awake at `T·D`, which the run reaches |
| `voters`, `others`, `leaders` | those of `Slots/World` |
| heights, justified and final pairs | the chain state of the block in a store that has it |

A root that no honest node holds a block for is a block right above genesis that never comes. A vote
for it counts as heard and supports nothing. -/

namespace Consensus.Layers.Slots

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation

namespace TodayRun

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

/-! ## Blocks -/

/-- A block, by its root. Today's roots are numbers, but their order as numbers means nothing. The
run is a parameter because it gives the order. -/
@[ext] structure Name (S : Setup) (rho : Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ Fintype.card V) where
  root : Nat

/-- The parameters of the run. -/
abbrev params : AC.ACParams := S.params (pubOf E) hn

/-- The blocks that nodes held while they were honest. -/
def held : Set (Blk (params (E := E) S hn)) :=
  (simTraceAt S rho hn).HonestBlocksAt (honestKeysAt S rho)

/-- The name is that of this block. -/
def Is (a : Name S rho hn) (A : Blk (params (E := E) S hn)) : Prop :=
  A ∈ held S rho hn ∧ A.root = a.root

/-- **The order of blocks**: ancestry, and genesis is below all, also below unknown roots. -/
def Below (a b : Name S rho hn) : Prop := a = b ∨ a.root = S.genesisRoot ∨
  ∃ A B, Is S rho hn a A ∧ Is S rho hn b B ∧ Goldilocks.Anc (held S rho hn) A B

open Classical in
/-- **The chain state of a block**, in the store of an honest node that has it. -/
noncomputable def chain (a : Name S rho hn) : FG.ChainState (params (E := E) S hn).n :=
  if h : ∃ st : Store (params (E := E) S hn).toParams (AC.Payload _), (∃ y i t, 0 ≤ t ∧
      (∀ k < i, (simTraceAt S rho hn).time k ≤ t) ∧ y ∈ honestKeysAt S rho t ∧
        st = ((simTraceAt S rho hn).state y i).fg) ∧ ∃ A ∈ st.tree, A.root = a.root
  then h.choose.σ a.root else FG.ChainState.init (params (E := E) S hn).toParams.fg

/-- The attestations on the chain of a block. -/
def onChain (a : Name S rho hn) : Set (FG.Att (Fintype.card V)) :=
  {x | ∃ b B, Below S rho hn b a ∧ Is S rho hn b B ∧ x ∈ B.fgPayload}

/-- A vote as the chain has it. -/
def ballotOf (x : AC.Vote (Fintype.card V)) : V × Name S rho hn := (rho.key x.val, ⟨x.head⟩)

open Classical in
/-- **A block as a proposal.** Of the votes that it lists as support, those for a block of its own
slot or later support nothing. -/
noncomputable def proposal (a : Name S rho hn) : Chain.Proposal V (Name S rho hn) :=
  if h : ∃ A, Is S rho hn a A then
    let A := h.choose
    { block := a
      parent := ⟨A.parent.getD S.genesisRoot⟩
      votes :=
        { all := ballotOf S rho hn '' {x | x ∈ AC.declaredHeadVotes A}
          resolved := ballotOf S rho hn '' {x | x ∈ AC.declaredSupportVotes A ∧
            ∃ b B, Is S rho hn b B ∧ B.root = x.head ∧ B.slot < A.slot}
          time := 4 * A.slot } }
  else ⟨a, ⟨S.genesisRoot⟩, ⟨∅, ∅, 0⟩⟩

open Classical in
/-- **What blocks say today.** -/
noncomputable def text : TodayCalls.Text V (Name S rho hn) where
  record :=
    { height := fun a => (chain S rho hn a).h
      final := fun a => let σ := chain S rho hn a
        if 0 < σ.hF then some (σ.hF, ⟨σ.F⟩) else none
      leaving := fun a => {x | ∃ y ∈ onChain S rho hn a, x = (rho.key y.val, y.h, ⟨y.T⟩)}
      finalizing := fun a =>
        {x | ∃ y ∈ onChain S rho hn a, ∃ p, y.fin = some p ∧ x = (rho.key y.val, p.1, ⟨p.2⟩)} }
  justified a := let σ := chain S rho hn a
    if 0 < σ.hj then some (σ.hj, ⟨σ.J⟩) else none
  rank := Name.root
  slot a := if h : ∃ A, Is S rho hn a A then h.choose.slot else 0
  proposal := proposal S rho hn

/-- **The laws of the order**, which make names blocks of a tree with genesis below all. -/
class Ordered : Prop where
  trans : ∀ a b c, Below S rho hn a b → Below S rho hn b c → Below S rho hn a c
  antisymm : ∀ a b, Below S rho hn a b → Below S rho hn b a → a = b

variable {S rho hn} in
instance [h : Ordered S rho hn] : PartialOrder (Name S rho hn) where
  le := Below S rho hn
  le_refl _ := Or.inl rfl
  le_trans := h.trans
  le_antisymm := h.antisymm

variable {S rho hn} in
/-- Genesis is the lowest block. -/
instance [Ordered S rho hn] : OrderBot (Name S rho hn) where
  bot := ⟨S.genesisRoot⟩
  bot_le _ := Or.inr (Or.inl rfl)

/-! ## Calls -/

/-- The time of step `T`. -/
def time (E : Env V) (T : Nat) : Time := (T : Time) * E.ΔAC

/-- A vote that the node casts or gets. -/
def voteCall (x : AC.Vote (Fintype.card V)) : TodayCalls.Call V (Name S rho hn) :=
  .vote x.slot (rho.key x.val) ⟨x.head⟩

/-- **The calls of a cut.** A block that a node refuses changes nothing and is left out, and so is
its own block. A vote that the call makes the node cast comes right after it. -/
noncomputable def callsOf (k : Nat) : List (TodayCalls.Call V (Name S rho hn)) :=
  match (simTraceAt S rho hn).label k with
  | some (.fg (.block B true)) =>
      if (simTraceAt S rho hn).pos k = 0 then [.block ⟨B.root⟩] else []
  | some (.ac ℓ) =>
      (match ℓ.call with
        | .restart => [.restart]
        | .message x => [voteCall S rho hn x]
        | _ => []) ++ ℓ.emits.map fun e => voteCall S rho hn e.msg
  | _ => []

open Classical in
/-- **The cut belongs to step `T`** of node `v`. A restart at the time of a tick comes before the
tick, and all else at that time after it. -/
def InStep (v : V) (T k : Nat) : Prop :=
  let tr := simTraceAt S rho hn
  tr.node k = rho.ownKey v ∧
    if tr.RestartAt (rho.ownKey v) k then time E T - E.ΔAC < tr.time k ∧ tr.time k ≤ time E T
    else time E T - E.ΔAC ≤ tr.time k ∧ tr.time k < time E T

open Classical in
/-- What reaches node `v` in step `T`. -/
noncomputable def calls (v : V) (T : Nat) : List (TodayCalls.Call V (Name S rho hn)) :=
  ((List.range (cutMap S rho hn rho.events.length)).filter (InStep S rho hn v T)).flatMap
    (callsOf S rho hn)

open Classical in
/-- **The block that `v` proposes** at the time of step `T` and takes itself. -/
noncomputable def own (v : V) (T : Nat) : Option (Name S rho hn) :=
  let tr := simTraceAt S rho hn
  if h : ∃ B k, tr.AcceptAt (rho.ownKey v) k B ∧ tr.pos k ≠ 0 ∧ tr.time k = time E T
  then some ⟨h.choose.root⟩ else none

/-- What `v` signs for finality at the time of step `T`. -/
def signs (v : V) (T : Nat) : Set (Nat × Name S rho hn) :=
  let tr := simTraceAt S rho hn
  {p | ∃ k a, tr.SignAt (rho.ownKey v) k a ∧ tr.time k = time E T ∧ p = (a.h, ⟨a.T⟩)}

/-! ## The run -/

variable [Ordered S rho hn] (c W η : Time)

/-- The protocol of the run, with optimistic confirmation if it is `on`. Its committee is the one
that today's regimes watch. -/
noncomputable abbrev protocol (on : Bool := false) : TodayCalls.Parts V (Name S rho hn) :=
  Optimistic.nodesIf on S.k S.c (fun s => ↑((today S rho c W η).committee s)) (text S rho hn)

/-- **The run of nodes in a run of today's engine.** Voters, others and leaders are those of the
world that the situation gives. -/
noncomputable def run (on : Bool := false) : TodayCalls.Run (protocol S rho hn c W η on) :=
  let w := today S rho c W η
  { honest := {v | v ∉ rho.faultyAt rho.horizon}
    up := fun v T => rho.point.HonestAt v (time E T) ∧ E.awake v (time E T) = true ∧
      time E T ≤ rho.horizon
    voters := fun s => ↑(w.voters s)
    others := fun s => ↑(w.others s)
    vote := fun s v => ⟨w.vote s v⟩
    leaders := fun s => {x | ∃ m b, (x.1, m) ∈ w.proposed s ∧ w.brings m b ∧
      x.2 = proposal S rho hn ⟨b⟩}
    own := own S rho hn
    signs := signs S rho hn
    calls := calls S rho hn }

end TodayRun

end Consensus.Layers.Slots
end

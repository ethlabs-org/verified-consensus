module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Interface
public import ConsensusLeanTest.Layers.Optimistic.Nodes
public import ConsensusLeanTest.Layers.Slots.Names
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

/-! ## Blocks

Names, their order and what chains record of finality are those of `Slots/Names`. -/

/-- The parameters of the run. -/
abbrev params : AC.ACParams := S.params (pubOf E) hn

/-- The blocks that nodes held while they were honest. -/
def held : Set (Blk (params (E := E) S hn)) :=
  (simTraceAt S rho hn).HonestBlocksAt (honestKeysAt S rho)

/-- **What is read of the run**: the stores that nodes had while they were honest. -/
noncomputable abbrev reading : Reading V where
  P := (params (E := E) S hn).toParams
  Payload := AC.Payload _
  genesisPayload := (goldilocksNode (params (E := E) S hn)).genesisPayload
  key := rho.key
  held := held S rho hn
  stores := {st | ∃ y i t, 0 ≤ t ∧ (∀ k < i, (simTraceAt S rho hn).time k ≤ t) ∧
    y ∈ honestKeysAt S rho t ∧ st = ((simTraceAt S rho hn).state y i).fg}

/-- A block, by its root. -/
abbrev Name : Type := Slots.Name (reading S rho hn)

/-- The name is that of this block. -/
abbrev Is (a : Name S rho hn) (A : Blk (params (E := E) S hn)) : Prop := Reading.Is a A

/-- **The order of blocks**: ancestry, and genesis is below all. -/
abbrev Below (a b : Name S rho hn) : Prop := Reading.Below a b

/-- **The chain state of a block**, in the store of an honest node that has it. -/
noncomputable abbrev chain (a : Name S rho hn) : FG.ChainState (params (E := E) S hn).n :=
  Reading.chain a

/-- The attestations on the chain of a block. -/
abbrev onChain (a : Name S rho hn) : Set (FG.Att (Fintype.card V)) := Reading.onChain a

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
  record := (reading S rho hn).record
  justified := Reading.justified
  rank := Name.root
  slot a := if h : ∃ A, Is S rho hn a A then h.choose.slot else 0
  proposal := proposal S rho hn

/-- **The laws of the order**, which make names blocks of a tree with genesis below all. -/
abbrev Ordered : Prop := Reading.Ordered (reading S rho hn)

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

module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.NetService
public import ConsensusLeanTest.Layers.Slots.World

@[expose] public section

/-! # Today's ePBS as a world with slots

A run of today's ePBS engine gives a `World`, as `Slots/Today` does for Goldilocks. A vote is for a
node of the refined tree: a block, and what the vote says about its payload.

| `World` | Today |
| --- | --- |
| `vote s x` | the target of the HEAD vote of slot `s` that `x` released |
| `carries` | the vote object, or an envelope that a node signs around it (`.messageForward`) |
| `seen v s d` | the HEAD pool of `v` for slot `s`, after the events of the time before |
| `taken v t` | the blocks in the store of `v`, and the payloads that it holds |
| `brings` | a wrapper around a block, or the envelope of a payload, alone or wrapped |
| `rooted v t` | the blocks that extend the root of `v`, in the tree of all blocks |
| `leader s` | the validators whose key is selected for the proposer role of slot `s` |
| `proposed s` | the proposer's own wrapper around its block of the slot, released at its start |
| `watched` | the HEAD committee of the slot |

A block and its payload travel apart. So `⟨b, .full⟩` stands here for the payload of `b` alone, and
the other two for the block. A node has the place *with the payload* when it has both. -/

namespace Consensus.Layers.Slots

open Consensus EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] (r : (epbsSystem ep V).Run)

namespace EpbsToday

/-- The messages of a run. -/
abbrev Message (r : (epbsSystem ep V).Run) : Type := Wire.Object (Model.pubOf r.1).n

/-- The target of a vote of slot `s` that validator `x` released. `msg` makes the vote. An honest
node releases at most one. -/
noncomputable def released {α : Type} [Nonempty α] (x : V)
    (msg : α → EpbsGoldilocks.Message (Fintype.card V)) : α :=
  Classical.epsilon fun X => ∃ t, r.2.releases x (Wire.acObj (r.2.ownKey x) (msg X)) t

/-- The HEAD vote of validator `x` for this target in slot `s`. -/
noncomputable def ballot (s : Nat) (x : V) (X : Node) : EpbsGoldilocks.Message (Fintype.card V) :=
  .head ⟨r.2.ownKey x, s, X⟩

instance : Nonempty Node := ⟨⟨0, .pending⟩⟩

/-- **A message carries this**: it is the object itself, or an envelope around it that some node
signed when it admitted it. -/
def carriesMsg (m : Message r) (x : V) (a : EpbsGoldilocks.Message (Fintype.card V)) : Prop :=
  let o : Message r := Wire.acObj (r.2.ownKey x) a
  m = o ∨ ∃ k τ, m = .mk (.signed k .localDuty) (.data (.messageForward τ a)) [o]

/-- **A message brings a block or a payload.** A wrapper around a block holds, last, the object of
the block, whose root is the digest that the engine computes. Before it comes the node's own wrapper
of the parent. The envelope of a payload counts without a wrapper too: its builder sends it like
this, and the wrapper only with its next event. -/
def brings (m : Message r) (X : Node) : Prop :=
  if X.status = .full then ∃ p, (∃ B ∈ HonestBlocks r, B.root = X.root ∧ p.Binds B id) ∧
      let o : Message r := Wire.acObj p.signer (.envelope p)
      m = o ∨ ∃ k τ, m = .mk (.signed k .localDuty) (.data (.messageForward τ (.envelope p))) [o]
  else ∃ k τ cs o i, m = .mk (.signed k .localDuty) (.data (.forward τ)) cs ∧
    cs.getLast? = some o ∧ o.msg = .item i ∧ Wire.taggedRoot ep.genesisRoot (r.2.hash i) = X.root

/-- The state of a node after the events of time `t`. -/
noncomputable def stateAt (v : V) (t : Time) :=
  (Reads.atCut r v (((epbsSystem ep V).trace r).endCut t)).node

/-- **What a node has taken**: the blocks in its store, and the payloads whose envelopes it holds. A
restart keeps both. -/
def taken (v : V) (t : Time) : Set Node :=
  {X | if X.status = .full then
      ∃ B ∈ HonestBlocks r, B.root = X.root ∧ ReadyPayload B (stateAt r v t).ac.holds
        (stateAt r v t).ac.sampled id
    else ∃ B ∈ (stateAt r v t).fg.tree, B.root = X.root}

/-- **The blocks that extend the root of a node**, in the tree of all blocks. -/
def rooted (v : V) (t : Time) : Set Node :=
  {X | ∀ B ∈ HonestBlocks r, B.root = X.root →
    Goldilocks.Anc (HonestBlocks r) (stateAt r v t).fg.F B}

/-- **The honest proposers** of a slot, each with the wrapper around its block that it released at
the start of the slot. Slot 0 has none. -/
def proposed (s : Nat) : Set (V × Message r) :=
  {x | r.2.ownKey x.1 ∈ r.2.sel (.proposer s) ∧
    r.2.point.HonestAt x.1 (((4 * s : Nat) : Time) * r.1.ΔAC) ∧
    r.2.releases x.1 x.2 (((4 * s : Nat) : Time) * r.1.ΔAC) ∧
    ∃ τ cs o i, x.2 = .mk (.signed (r.2.ownKey x.1) .localDuty) (.data (.forward τ)) cs ∧
      cs.getLast? = some o ∧ o.auth = .signed (r.2.ownKey x.1) (.proposer s) ∧
        o.msg = .item i ∧ i.slot = s}

end EpbsToday

/-- **A run of today's ePBS as a world with slots.** The catch-up, the look-ahead and the look-back
are those of the situation that is mapped. -/
noncomputable def epbsToday (catchUp ahead back : Time) :
    World V (EpbsToday.Message r) Node where
  point := r.2.point
  log := r.2.log
  watched t := (r.2.sel (.c1 (t / (4 * r.1.ΔAC)).toNat)).map r.2.key.toEmbedding
  catchUp := catchUp
  ahead := ahead
  back := back
  vote s x := EpbsToday.released r x (EpbsToday.ballot r s x)
  carries m s x X := EpbsToday.carriesMsg r m x (EpbsToday.ballot r s x X)
  seen v s d := {x | ∃ t, ((⟨r.2.ownKey x.1, s, x.2⟩ : HeadVote (Fintype.card V)), t) ∈
    (EpbsToday.stateAt r v (((4 * s + d : Nat) : Time) * r.1.ΔAC - 1)).ac.heads}
  brings := EpbsToday.brings r
  taken := EpbsToday.taken r
  rooted := EpbsToday.rooted r
  leader s := {p | r.2.ownKey p ∈ r.2.sel (.proposer s)}
  proposed := EpbsToday.proposed r

end Consensus.Layers.Slots
end

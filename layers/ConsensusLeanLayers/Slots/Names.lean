module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Common.Tree
public import ConsensusLeanLayers.Finality.Gadget
public import ConsensusLeanLayers.Slots.Quorum
public import Mathlib.Data.Set.Card

@[expose] public section

/-! # Blocks and finality, read off the stores of an engine

Every engine whose nodes run today's finality part keeps the same *store*: the blocks that a node
has, and the chain state of each. This file reads blocks and finality off these stores, for any such
engine. A block is named by its root. The rest of a node, how it votes and what it locks, plays no
role here.

`Sound` lists what the engine has to give for it. `NamesProof` proves from this that names form a
valid tree with finality data. -/

namespace Consensus.Layers.Slots

open Goldilocks

/-- **What is read of a run**: the stores that nodes had while they were honest. -/
structure Reading (V : Type) where
  P : Goldilocks.Params
  /-- What blocks carry besides finality votes. -/
  Payload : Type
  genesisPayload : Payload
  /-- The validator of a key. -/
  key : Fin P.n → V
  /-- The blocks that nodes held while they were honest. -/
  held : Set (NodeBlock P Payload)
  stores : Set (Store P Payload)

/-- A block, by its root. Roots are numbers, but their order as numbers means nothing. The run is a
parameter because it gives the order. -/
@[ext] structure Name {V : Type} (x : Reading V) where
  root : Nat

namespace Reading

variable {V : Type} (x : Reading V)

/-- **What a run has to give.** -/
structure Sound : Prop where
  held : ∀ B, B ∈ x.held ↔ ∃ st ∈ x.stores, B ∈ st.tree
  /-- Today's handlers made each store. -/
  reachable : ∀ st ∈ x.stores, st.Reachable x.genesisPayload
  /-- A root names one block, and slots grow from a block to the next. -/
  coherent : Coherent x.held
  /-- Each validator has one key. -/
  keys : x.key.Injective

/-- **The stock quorum rule**: two thirds of all validators, whatever the chain. -/
structure Stock : Prop where
  quorum : x.P.fg.quorum = .stock _ x.P.fg.hn
  all : x.P.n = Nat.card V

/-- A store that today's handlers made, with blocks of the run only. Each of `stores` is one, and so
is a store in the middle of an event. -/
structure IsStore (st : Store x.P x.Payload) : Prop where
  reachable : st.Reachable x.genesisPayload
  sub : st.tree ⊆ x.held

variable {x}

/-- The name is that of this block. -/
def Is (a : Name x) (A : NodeBlock x.P x.Payload) : Prop := A ∈ x.held ∧ A.root = a.root

/-- **The order of blocks**: ancestry, and genesis is below all, also below unknown roots. -/
def Below (a b : Name x) : Prop := a = b ∨ a.root = x.P.genesisRoot ∨
  ∃ A B, Is a A ∧ Is b B ∧ Goldilocks.Anc x.held A B

/-- **The laws of the order**, which make names blocks of a tree with genesis below all. -/
class Ordered (x : Reading V) : Prop where
  trans : ∀ a b c : Name x, Below a b → Below b c → Below a c
  antisymm : ∀ a b : Name x, Below a b → Below b a → a = b

instance [h : Ordered x] : PartialOrder (Name x) where
  le := Below
  le_refl _ := Or.inl rfl
  le_trans := h.trans
  le_antisymm := h.antisymm

/-- Genesis is the lowest block. -/
instance [Ordered x] : OrderBot (Name x) where
  bot := ⟨x.P.genesisRoot⟩
  bot_le _ := Or.inr (Or.inl rfl)

open Classical in
/-- The block below. That of an unknown name is genesis. -/
noncomputable def parent (a : Name x) : Name x :=
  if h : ∃ A, Is a A then ⟨h.choose.parent.getD x.P.genesisRoot⟩ else ⟨x.P.genesisRoot⟩

open Classical in
/-- **The chain state of a block**, in the store of an honest node that has it. -/
noncomputable def chain (a : Name x) : FG.ChainState x.P.n :=
  if h : ∃ st : Store x.P x.Payload, st ∈ x.stores ∧ ∃ A ∈ st.tree, A.root = a.root
  then h.choose.σ a.root else FG.ChainState.init x.P.fg

/-- **These validators are a quorum for a block right above `a`**, by the rule of the engine. -/
def tested (a : Name x) (S : Set V) : Prop := quorumOn x.P.fg x.key (chain a).chain S

/-- The attestations on the chain of a block. -/
def onChain (a : Name x) : Set (FG.Att x.P.n) :=
  {y | ∃ b B, Below b a ∧ Is b B ∧ y ∈ B.fgPayload}

variable (x) in
open Classical in
/-- **What chains record of finality.** -/
noncomputable def record : Finality.Record V (Name x) where
  height a := (chain a).h
  final a := if 0 < (chain a).hF then some ((chain a).hF, ⟨(chain a).F⟩) else none
  leaving a := {p | ∃ y ∈ onChain a, p = (x.key y.val, y.h, ⟨y.T⟩)}
  finalizing a := {p | ∃ y ∈ onChain a, ∃ q, y.fin = some q ∧ p = (x.key y.val, q.1, ⟨q.2⟩)}

open Classical in
/-- The pair that the chain has justified last. -/
noncomputable def justified (a : Name x) : Option (Nat × Name x) :=
  if 0 < (chain a).hj then some ((chain a).hj, ⟨(chain a).J⟩) else none

open Classical in
/-- The justified pair of a store, in names. -/
noncomputable def pairOf (x : Reading V) (st : Store x.P x.Payload) : Option (Nat × Name x) :=
  if 0 < st.hj then some (st.hj, ⟨st.J.root⟩) else none

end Reading

end Consensus.Layers.Slots
end

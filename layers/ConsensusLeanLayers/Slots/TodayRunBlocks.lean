module
public import ConsensusLeanLayers.Slots.NamesProof
public import ConsensusLeanLayers.Slots.TodayRunObligations
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.NoColl
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Run
import ConsensusLean.ProtocolBlocks.Lemmas.Growing.Compose.Trees

public section

/-! # The blocks of a run of today's engine

The store of a node that is honest is one that today's handlers reach (`reachable`), and among the
blocks of all these stores a root names one block (`coherent`). So the run gives what `Slots/Names`
asks for (`sound`), and `NamesProof` holds for its blocks. This file says so in the words of the
run, and adds what blocks say as proposals (`blocksValid`). -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Goldilocks.Store ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} {on : Bool}

/-! ## Stores of honest nodes -/

/-- The store of an honest node is one that today's handlers reach. -/
theorem reachable (hc : Faithful S rho on) {y : Fin (Fintype.card V)} {i : Nat} {t : Time}
    (h0 : 0 ≤ t)
    (h1 : ∀ k < i, (simTraceAt S rho hn).time k ≤ t) (h2 : y ∈ honestKeysAt S rho t) :
    ((simTraceAt S rho hn).state y i).fg.Reachable
      (goldilocksNode (params (E := E) S hn)).genesisPayload :=
  Goldilocks.Healing.Growing.fg_reachable_at
    (simTraceAt_goldilocksRun S rho hn ⟨hc.valid, hc.signed⟩) h0 h1 h2

/-- Among the blocks that honest nodes held, a root names one block, and slots grow. -/
theorem coherent (hc : Faithful S rho on) : Coherent (held S rho hn) :=
  Compose.Growing.honest_blocks_coherent_local
    (simTraceAt_goldilocksRun S rho hn ⟨hc.valid, hc.signed⟩).toLocalRun
    (noCollRun_simTraceAt S rho hn hc.valid hc.digests)

/-- The store of an honest node is one that `Slots/Names` speaks of. -/
theorem isStore (hc : Faithful S rho on) {y : Fin (Fintype.card V)} {i : Nat} {t : Time}
    (h0 : 0 ≤ t)
    (h1 : ∀ k < i, (simTraceAt S rho hn).time k ≤ t) (h2 : y ∈ honestKeysAt S rho t) :
    (reading S rho hn).IsStore ((simTraceAt S rho hn).state y i).fg :=
  ⟨reachable hc h0 h1 h2, fun _ hB => ⟨y, i, t, h0, h1, h2, hB⟩⟩

/-- **The run gives what `Slots/Names` asks for.** -/
theorem sound (hc : Faithful S rho on) : (reading S rho hn).Sound where
  held B := by
    constructor
    · rintro ⟨y, i, t, h0, h1, h2, hB⟩
      exact ⟨_, ⟨y, i, t, h0, h1, h2, rfl⟩, hB⟩
    · rintro ⟨_, ⟨y, i, t, h0, h1, h2, rfl⟩, hB⟩
      exact ⟨y, i, t, h0, h1, h2, hB⟩
  reachable := by
    rintro _ ⟨y, i, t, h0, h1, h2, rfl⟩
    exact reachable hc h0 h1 h2
  coherent := coherent hc
  keys := rho.key.injective

/-- **Its quorum rule is the stock one.** -/
theorem stock (hc : Clean S rho on) : (reading S rho hn).Stock where
  quorum := hc.quorum.quorum_eq _
  all := Nat.card_eq_fintype_card.symm

/-- **All honest nodes that have a block agree on its chain state.** -/
theorem chain_eq (hc : Faithful S rho on) {y : Fin (Fintype.card V)} {i : Nat} {t : Time}
    (h0 : 0 ≤ t)
    (h1 : ∀ k < i, (simTraceAt S rho hn).time k ≤ t) (h2 : y ∈ honestKeysAt S rho t)
    {A : Blk (params (E := E) S hn)} (hA : A ∈ ((simTraceAt S rho hn).state y i).fg.tree) :
    chain S rho hn ⟨A.root⟩ = ((simTraceAt S rho hn).state y i).fg.σ A.root :=
  (isStore hc h0 h1 h2).chain_eq (sound hc) hA

/-! ## The order -/

/-- **Below a block that an honest node has, the order is ancestry in its store.** -/
theorem below_iff (hc : Faithful S rho on) {y : Fin (Fintype.card V)} {i : Nat} {t : Time}
    (h0 : 0 ≤ t)
    (h1 : ∀ k < i, (simTraceAt S rho hn).time k ≤ t) (h2 : y ∈ honestKeysAt S rho t)
    {a : Name S rho hn} {B : Blk (params (E := E) S hn)}
    (hB : B ∈ ((simTraceAt S rho hn).state y i).fg.tree) :
    Below S rho hn a ⟨B.root⟩ ↔ ∃ A ∈ ((simTraceAt S rho hn).state y i).fg.tree,
      A.root = a.root ∧ ((simTraceAt S rho hn).state y i).fg.Anc A B :=
  (isStore hc h0 h1 h2).below_iff (sound hc) hB

/-- **The names of blocks are ordered by ancestry.** -/
theorem ordered (hc : Faithful S rho on) : Ordered S rho hn := Reading.ordered (sound hc)

/-- **There is no attestation on genesis.** -/
theorem onChain_genesis (hc : Faithful S rho on) : onChain S rho hn ⟨S.genesisRoot⟩ = ∅ :=
  Reading.onChain_genesis (sound hc)

private theorem proposal_parent (b : Name S rho hn) :
    (proposal S rho hn b).parent = Reading.parent b := by
  unfold proposal Reading.parent
  split_ifs <;> rfl

/-- **No block is between a block and its parent.** -/
theorem parent_next (hc : Faithful S rho on) {b a : Name S rho hn}
    (h1 : Below S rho hn (proposal S rho hn b).parent a) (h2 : Below S rho hn a b) :
    a = (proposal S rho hn b).parent ∨ a = b := by
  rw [proposal_parent] at h1 ⊢
  exact Reading.parent_next (sound hc) h1 h2

private theorem valid_of (hc : Faithful S rho on) [Ordered S rho hn]
    {enough : Name S rho hn → Set V → Prop} (rules : (text S rho hn).record.Rules enough)
    (justifies : ∀ b j T, (text S rho hn).justified b = some (j, T) →
      T ≤ b ∧ (text S rho hn).record.height T = j ∧
        Finality.Record.Passed enough ((text S rho hn).record.leaving b) (j, T)) :
    (text S rho hn).Valid enough := by
  have hx := sound (hn := hn) hc
  refine ⟨rules, fun _ _ => Reading.grows hx, justifies,
    fun _ _ => Name.ext, Reading.finite_below hx, ⟨Reading.leaving_genesis hx, ?_⟩, ?_⟩
  · -- the slot of genesis
    classical
    change (if h : _ then _ else _) = 0
    split_ifs with h
    · obtain ⟨st, hs, hA⟩ := hx.store h.choose_spec.1
      rw [hs.eq_genesis hA h.choose_spec.2]
      rfl
    · rfl
  · intro b hb
    refine ⟨?_, (proposal_parent b).trans_lt (Reading.parent_lt hx hb)⟩
    change (proposal S rho hn b).block = b
    unfold proposal
    split_ifs <;> rfl

/-- **Names form a valid tree**, for the quorum rule of the engine. -/
theorem textValid [Ordered S rho hn] (hc : Faithful S rho on) :
    (text S rho hn).Valid (counts S rho hn) :=
  valid_of hc (Reading.rules (sound hc)) fun _ _ _ => Reading.justifies (sound hc)

/-- **Names form a valid tree.** -/
theorem blocksValid : BlocksValid S rho hn on := fun hc =>
  have o := ordered (hn := hn) hc.toFaithful
  ⟨o, valid_of hc.toFaithful ((stock hc).rules (sound hc.toFaithful)) fun _ _ _ =>
    (stock hc).justifies (sound hc.toFaithful)⟩

end Consensus.Layers.Slots.TodayRun

set_option linter.style.whitespace false
set_option linter.style.longLine false

/-- info: 'Consensus.Layers.Slots.TodayRun.blocksValid' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.blocksValid
end

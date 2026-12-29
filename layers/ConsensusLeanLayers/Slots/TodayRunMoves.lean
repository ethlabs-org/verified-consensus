module
public import ConsensusLeanLayers.Combined.TodayFinality
public import ConsensusLeanLayers.Slots.TodayRunObligations
import ConsensusLeanLayers.Slots.NamesMoves
import ConsensusLeanLayers.Slots.NamesProof
import ConsensusLeanLayers.Slots.TodayRunBlocks

public section

/-! # Today's state transition moves finality as the paper level asks

`Today.Moves` for the blocks of a run of today's engine. `Slots/ChainMoves` proves it for any engine
with today's finality part, and `Slots/NamesMoves` says that the blocks of this one are steps of
today's state transition. -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Finality Layers.Today

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} {on : Bool}

/-! ## The votes and slots of the run -/

/-- An attestation as a vote for finality. -/
@[expose] def voteOf (S : Setup) (rho : Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ Fintype.card V) (a : FG.Att (Fintype.card V)) : FinalityVote (Name S rho hn) :=
  ⟨a.h, ⟨a.T⟩, a.timeout, a.fin.map fun p => (p.1, ⟨p.2⟩)⟩

/-- The votes on the chain of a block. -/
@[expose] def votesOn (S : Setup) (rho : Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ Fintype.card V) (b : Name S rho hn) : Set (V × FinalityVote (Name S rho hn)) :=
  {x | ∃ a ∈ onChain S rho hn b, x = (rho.key a.val, voteOf S rho hn a)}

open Classical in
/-- The slot of a block. A name that no honest node has a block for has no votes, and gets a slot
after genesis. -/
@[expose] noncomputable def slotOf (S : Setup) (rho : Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ Fintype.card V) (a : Name S rho hn) : Nat :=
  if a.root = S.genesisRoot then 0
  else if h : ∃ A, Is S rho hn a A then h.choose.slot else 1

theorem slotOf_eq (hc : Faithful S rho on) {A : Blk (params (E := E) S hn)} (hA : A ∈ held S rho hn)
    (h0 : A.root ≠ S.genesisRoot) : slotOf S rho hn ⟨A.root⟩ = A.slot := by
  have h : ∃ B, Is S rho hn (⟨A.root⟩ : Name S rho hn) B := ⟨A, hA, rfl⟩
  unfold slotOf
  rw [ite_eq_right h0, dite_eq_left h, (coherent hc).1 h.choose_spec.1 hA h.choose_spec.2]

/-! ## What a block does to finality -/

variable [Ordered S rho hn]

private theorem stepped (hc : Faithful S rho on) : Stepped
    (params (E := E) S hn).toParams.fg rho.key
    (Slots.Name.mk (x := reading S rho hn)) (chain S rho hn) (onChain S rho hn)
      (slotOf S rho hn) :=
  Reading.stepped (sound hc) (ite_eq_left rfl) fun _ hA h => slotOf_eq hc hA h

/-- **The entry in the state is the block with which the chain came to its height**, at its
slot. -/
theorem entry (hc : Faithful S rho on) (b : Name S rho hn) :
    (text S rho hn).record.Enters b ⟨(chain S rho hn b).Th⟩ ∧
      slotOf S rho hn ⟨(chain S rho hn b).Th⟩ = (chain S rho hn b).ThSlot :=
  (stepped hc).entry Reading.readsStates b

/-- **What a chain finalized, it justified**, or something later. -/
theorem final_justified (hc : Faithful S rho on) (b : Name S rho hn) (p : Nat × Name S rho hn)
    (h : (text S rho hn).record.final b = some p) :
    ∃ q, (text S rho hn).justified b = some q ∧ p.1 ≤ q.1 :=
  (stepped hc).final_justified Reading.readsStates b p h

/-- **A block has a later slot than its parent.** -/
theorem slot_step (hc : Faithful S rho on) {a b : Name S rho hn} (h : a ⋖ b) :
    slotOf S rho hn a < slotOf S rho hn b := by
  have h0 : slotOf S rho hn (⊥ : Name S rho hn) = 0 := ite_eq_left rfl
  by_cases hb : ∃ B, Is S rho hn b B
  · exact Reading.slot_step (sound hc) h0 (fun _ hA h => slotOf_eq hc hA h) h hb
  · rw [(Reading.unknown (sound hc) hb h).1, h0, show slotOf S rho hn b = 1 from
      (ite_eq_right fun e => not_lt_bot (h.1.trans_eq (Name.ext e))).trans (dite_eq_right hb)]
    exact Nat.one_pos

/-- **Today's state transition moves finality** as the paper level asks, for the quorum rule by
which a chain tests its votes. -/
theorem moves (hc : Faithful S rho on) {e : FinalityRun V (Name S rho hn)}
    (hs : e.slot = slotOf S rho hn) (hv : e.votes = votesOn S rho hn) (hδ : e.timeout = S.δt) :
    Moves (text S rho hn).record (text S rho hn).justified e Reading.tested :=
  (stepped hc).moves Reading.readsStates hs (fun b => congrFun hv b) hδ

/-- `moves` for a fixed set, where a chain tests for two thirds. -/
theorem stockMoves (hc : Clean S rho on) {e : FinalityRun V (Name S rho hn)}
    (hs : e.slot = slotOf S rho hn) (hv : e.votes = votesOn S rho hn) (hδ : e.timeout = S.δt) :
    Moves (text S rho hn).record (text S rho hn).justified e :=
  (moves hc.toFaithful hs hv hδ).stricter fun _ _ =>
    have hq := stock (hn := hn) hc
    (quorumOn_stock hq.quorum (sound (hn := hn) hc.toFaithful).keys hq.all).2

end Consensus.Layers.Slots.TodayRun
end

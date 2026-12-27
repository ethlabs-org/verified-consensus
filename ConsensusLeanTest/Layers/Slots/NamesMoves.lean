module
public import ConsensusLeanTest.Layers.Slots.ChainMoves
public import ConsensusLeanTest.Layers.Slots.Names
import ConsensusLeanTest.Layers.Slots.NamesProof
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Certificates
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

public section

/-! # The blocks of an engine are steps of today's state transition

`Stepped` for the names that are read off the stores of an engine (`Slots/Names`), with any
numbering `slot` that gives a block its slot. A block that an honest node had is one step above its
parent. A name that no honest node has a block for lies right above genesis and has its state. -/

namespace Consensus.Layers.Slots.Reading

open Goldilocks Goldilocks.Store ProtocolBlocks Chain

variable {V : Type} {x : Reading V} [Ordered x]

/-- What a covering says of a name that no honest node has a block for. -/
theorem unknown (hx : x.Sound) {a b : Name x} (h : ¬ ∃ B, Is b B) (hab : a ⋖ b) :
    a = ⊥ ∧ chain b = FG.ChainState.init x.P.fg ∧ onChain b = ∅ := by
  have below : ∀ c ≤ b, c = b ∨ c = ⊥ := by
    rintro c (h' | h' | ⟨_, B, _, hB, _⟩)
    exacts [.inl h', .inr (Name.ext h'), absurd ⟨B, hB⟩ h]
  refine ⟨(below a hab.le).resolve_left hab.1.ne, dite_eq_right ?_, ?_⟩
  · rintro ⟨st, hst, A, hA, e⟩
    exact h ⟨A, (hx.isStore hst).sub hA, e⟩
  · refine Set.eq_empty_of_forall_notMem fun y hy => ?_
    obtain ⟨c, C, hc, hC, hy⟩ := hy
    rcases below c hc with rfl | rfl
    · exact h ⟨C, hC⟩
    · have : y ∈ onChain (⊥ : Name x) := ⟨⊥, C, .inl rfl, hC, hy⟩
      rw [show onChain (⊥ : Name x) = ∅ from onChain_genesis hx] at this
      exact this

/-- **A block has a later slot than its parent**, whatever numbers other names have. -/
theorem slot_step (hx : x.Sound) {slot : Name x → Nat} (h0 : slot ⊥ = 0)
    (hs : ∀ A ∈ x.held, A.root ≠ x.P.genesisRoot → slot ⟨A.root⟩ = A.slot) {a b : Name x}
    (hab : a ⋖ b) (h : ∃ B, Is b B) : slot a < slot b := by
  obtain ⟨B, hB, e⟩ := h
  obtain rfl : (⟨B.root⟩ : Name x) = b := Name.ext e
  obtain ⟨st, s, hBt⟩ := hx.store hB
  obtain ⟨A, hA, eA, -⟩ := (s.below_iff hx hBt).1 hab.le
  obtain rfl : (⟨A.root⟩ : Name x) = a := Name.ext eA
  have hlt := slot_lt hx (s.sub hA) hB hab.1
  rw [hs B hB fun e => not_lt_bot (hab.1.trans_eq (Name.ext e))]
  by_cases h : A.root = x.P.genesisRoot
  · rw [show (⟨A.root⟩ : Name x) = ⊥ from Name.ext h, h0]
    exact (Nat.zero_le _).trans_lt hlt
  · rwa [hs A (s.sub hA) h]

/-- **The blocks of the run are steps of today's state transition.** -/
theorem stepped (hx : x.Sound) {slot : Name x → Nat} (h0 : slot ⊥ = 0)
    (hs : ∀ A ∈ x.held, A.root ≠ x.P.genesisRoot → slot ⟨A.root⟩ = A.slot) :
    Stepped x.P.fg x.key (Name.mk (x := x)) chain onChain slot where
  tree := tree hx
  finite := finite_below hx
  quorum := hx.quorum
  all := hx.all
  names _ _ h := congrArg Name.root h
  genesis := rfl
  start := ⟨chain_genesis hx, onChain_genesis hx, h0⟩
  state b := by
    by_cases h : ∃ st : Store x.P x.Payload, st ∈ x.stores ∧ ∃ A ∈ st.tree, A.root = b.root
    · obtain ⟨st, hst, A, hA, e⟩ := h
      obtain rfl : (⟨A.root⟩ : Name x) = b := Name.ext e
      have s := hx.isStore hst
      rw [s.chain_eq hx hA]
      exact (held_certified s.reachable hA).1
    · rw [show chain b = _ from dite_eq_right h]
      rfl
  step a b hab := by
    by_cases h : ∃ B, Is b B
    swap
    · obtain ⟨rfl, h1, h2⟩ := unknown hx h hab
      exact .inr ⟨h1.trans (chain_genesis hx).symm, h2.trans (onChain_genesis hx).symm,
        .inr ⟨h2, h0.trans_le (Nat.zero_le _)⟩⟩
    obtain ⟨B, hB, e⟩ := h
    obtain rfl : (⟨B.root⟩ : Name x) = b := Name.ext e
    have hne : B.root ≠ x.P.genesisRoot := fun e => not_lt_bot (hab.1.trans_eq (Name.ext e))
    obtain ⟨st, s, hBt⟩ := hx.store hB
    obtain ⟨A, hA, eA, hst⟩ := s.reachable.step_σ hBt ((covBy_iff hx hB).1 hab)
    obtain rfl : (⟨A.root⟩ : Name x) = a := Name.ext eA
    refine .inl ⟨B.fgView, ?_, rfl, hs B hB hne, slot_step hx h0 hs hab ⟨B, hB, rfl⟩,
      ?_⟩
    · rw [s.chain_eq hx hA, s.chain_eq hx hBt]
      exact hst
    · ext y
      constructor
      · rintro ⟨c, C, hc, hC, hy⟩
        rcases (show c ≤ ⟨B.root⟩ from hc).eq_or_lt with rfl | hc
        · obtain rfl := hx.coherent.1 hC.1 hB hC.2
          exact .inr hy
        · have hca : c ≤ (⟨A.root⟩ : Name x) := (tree hx _ _ _ hc.le hab.le).elim id fun h =>
            (h.eq_or_lt.resolve_right fun h => hab.2 h hc).ge
          exact .inl ⟨c, C, hca, hC, hy⟩
      · rintro (⟨c, C, hc, hC, hy⟩ | hy)
        · exact ⟨c, C, le_trans (show c ≤ ⟨A.root⟩ from hc) hab.le, hC, hy⟩
        · exact ⟨⟨B.root⟩, B, .inl rfl, ⟨hB, rfl⟩, hy⟩

omit [Ordered x] in
/-- **The record of the run is read off these chain states.** -/
theorem readsStates : ReadsStates (gp := x.P.fg) (Name.mk (x := x)) chain x.key onChain
    x.record justified :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

end Consensus.Layers.Slots.Reading
end

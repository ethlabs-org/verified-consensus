module
public import ConsensusLeanLayers.Finality.Level
public import ConsensusLeanLayers.Finality.ByChain
public import ConsensusLeanLayers.Framed.Backed
public import ConsensusLeanLayers.Slots.Names
import ConsensusLeanLayers.Check.TodayCallsNewest
import ConsensusLeanLayers.Framed.Glue
import ConsensusLeanLayers.Slots.NamesProof
import ConsensusLeanLayers.Slots.StoreAccepts
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Certificates
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Frame
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

public section

/-! # The root of a store is the newest finalized block in it

`Check/TodayCallsNewest` for the stores of an engine, for any quorum rule: as long as finality does
not rule itself out (`Record.Sole`), no chain of a store has finalized a block that is not at or
below its root. -/

namespace Consensus.Layers.Slots.Reading

open Goldilocks Goldilocks.Store ProtocolBlocks Chain Finality

variable {V : Type} {x : Reading V} [Ordered x]

/-- What the chains of the run say. Only what they say of finality is used here. -/
private noncomputable def words (x : Reading V) [Ordered x] : TodayCalls.Text V (Name x) where
  record := x.record
  justified := justified
  rank := Name.root
  slot _ := 0
  proposal b := ⟨b, parent b, ⟨∅, ∅, 0⟩⟩

private theorem words_valid (hx : x.Sound) : (words x).Valid (x.record.byChain tested) where
  rules := Reading.rules hx
  grows _ _ := grows hx
  justifies _ _ _ := Reading.justifies hx
  ranks _ _ := Name.ext
  finite := finite_below hx
  genesis := ⟨leaving_genesis hx, rfl⟩
  proposes _ hb := ⟨rfl, parent_lt hx hb⟩

/-- For the stock quorum rule finality does not rule itself out if fewer than a third offend. -/
theorem Stock.sole [Finite V] (hq : x.Stock) (hx : x.Sound)
    (few : 3 * {v | x.record.Offends v}.ncard < Nat.card V) :
    x.record.Sole justified (x.record.byChain tested) := fun b b' h T T' hT hd =>
  (hq.rules hx).sole few b b' h T T' hT ⟨hd.1, hq.enough hx _ _ hd.2.1, hd.2.2⟩

/-- **The root of a store is at or above every block that a chain in it has finalized.** -/
theorem newest (hx : x.Sound) (un : x.record.Sole justified (x.record.byChain tested))
    {st : Store x.P x.Payload} (hr : st.Reachable x.genesisPayload) (hsub : st.tree ⊆ x.held) :
    ∀ A ∈ st.tree, ∀ p, x.record.final ⟨A.root⟩ = some p → p.2 ≤ ⟨st.F.root⟩ := by
  have hw := words_valid hx
  have un : (words x).record.Sole (words x).justified (x.record.byChain tested) := un
  induction hr with
  | refl =>
    intro A hA p hp
    have hA : (if A.root = _ then some _ else none) = some A := hA
    split_ifs at hA with e
    have h0 : (chain (⟨A.root⟩ : Name x)).hF = 0 := by
      rw [show (⟨A.root⟩ : Name x) = ⟨x.P.genesisRoot⟩ from Name.ext e, chain_genesis hx]
      rfl
    have hp : (if 0 < (chain (⟨A.root⟩ : Name x)).hF then some _ else none) = some p := hp
    rw [h0] at hp
    cases hp
  | @tail st st' hr hs ih =>
    rcases hs with ⟨B, hB⟩ | ⟨a, rfl⟩
    swap
    · have e : (st.onAttestation a).tree = st.tree ∧ (st.onAttestation a).F = st.F := by
        unfold onAttestation Store.tree
        split <;> exact ⟨rfl, rfl⟩
      rw [e.1] at hsub ⊢
      rw [e.2]
      exact ih hsub
    obtain ⟨ht, -, -, X, hX, Y, hY, eX, eY, h3, h4, h5, -⟩ := accept_eq hr hB
    have hB' : B ∈ st'.tree := ht ▸ .inl rfl
    have hsub' : st.tree ⊆ x.held := fun A hA => hsub (ht ▸ .inr hA)
    have s' : x.IsStore st' := ⟨hr.tail (.inl ⟨B, hB⟩), hsub⟩
    have s : x.IsStore st := ⟨hr, hsub'⟩
    have hF := (cache_invariants _ _ _ _ s'.reachable).1
    have hF₀ : st.F ∈ st'.tree := ht ▸ .inr (cache_invariants _ _ _ _ hr).1
    have up : (⟨st.F.root⟩ : Name x) ≤ ⟨st'.F.root⟩ :=
      (s'.le_iff hx hF₀ hF).2 ((finalized_monotone _ _ _).1 B _ hB)
    intro A hA p hp
    rw [ht] at hA
    rcases hA with rfl | hA
    swap
    · exact (ih hsub' A hA p hp).trans up
    -- the new block
    have hσ := s'.chain_eq hx hB'
    have h1 : (if 0 < (chain (⟨A.root⟩ : Name x)).hF then some ((chain (⟨A.root⟩ : Name x)).hF,
      (⟨(chain (⟨A.root⟩ : Name x)).F⟩ : Name x)) else none) = some p := hp
    split_ifs at h1 with h0
    have e2 : p.2 = ⟨Y.root⟩ := by
      cases h1
      exact Name.ext (by rw [hσ, eY])
    by_contra hlt
    have hlt' : ¬ p.2 ≤ ⟨st.F.root⟩ := fun h => hlt (h.trans up)
    have hFY : (⟨st.F.root⟩ : Name x) ≤ p.2 := by
      rcases s.root_final hx with e | ⟨C, hC, n, hn⟩
      · rw [show (⟨st.F.root⟩ : Name x) = ⊥ from Name.ext e]
        exact bot_le
      · rcases le_total n p.1 with h | h
        · exact TodayCalls.final_mono hw un hn hp h
        · exact absurd (TodayCalls.final_mono hw un hp hn h) hlt'
    rw [e2] at hFY hlt hlt'
    -- its chain has justified a block at or above
    obtain ⟨hle, hq⟩ : p.1 ≤ (st'.σ A.root).hj ∧
        justified (⟨A.root⟩ : Name x) = some ((st'.σ A.root).hj, ⟨X.root⟩) := by
      have h2 := (FG.chain_invariants _ _ _ (held_certified s'.reachable hB').1).2.1
      cases h1
      rw [hσ] at h0 ⊢
      refine ⟨h2, ?_⟩
      unfold justified
      rw [hσ, ite_eq_left (h0.trans_le h2), eX]
    have hYX := TodayCalls.final_justified hw un hp hq hle
    rw [e2] at hYX
    -- and the store goes by a block that is as high
    have hj : p.1 ≤ st'.hj := by
      by_cases h : st'.Anc st.F X ∧ LexLt (st.hj, st.J.root) ((st'.σ A.root).hj, X.root)
      · exact hle.trans_eq (h3 h).2.symm
      · rw [(h4 h).2]
        by_contra h'
        exact h ⟨(s'.le_iff hx hF₀ hX).1 (hFY.trans hYX), .inl (by dsimp only; omega)⟩
    have hpos : 0 < p.1 := by cases h1; exact h0
    obtain ⟨C, -, hC⟩ := s'.pair_justified hx (p := (st'.hj, ⟨st'.J.root⟩))
      (ite_eq_left (hpos.trans_le hj))
    have hYJ := TodayCalls.final_justified hw un hp hC hj
    rw [e2] at hYJ
    obtain ⟨-, G, hG, e3⟩ := s'.greatest hx
    have hYG : p.2 ≤ (⟨G.root⟩ : Name x) := by
      refine TodayCalls.final_below hw un hp ?_
      refine lt_of_lt_of_le (hw.rules.finalize _ p.1 p.2 hp).2.1 ?_
      exact ((s'.greatest hx).1 A hB').trans_eq e3.symm
    rw [e2] at hYG
    have := h5 ⟨(s'.le_iff hx hF₀ hY).1 hFY, fun e => hlt' (by rw [e]),
      (s'.le_iff hx hY (cache_invariants _ _ _ _ s'.reachable).2.1).1 hYJ, G, hG,
      (s'.le_iff hx hY hG).1 hYG, .inl ((s'.height hx hG).symm.trans e3).ge⟩
    exact hlt (by rw [this])

end Consensus.Layers.Slots.Reading
end

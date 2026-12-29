module
public import ConsensusLeanLayers.Slots.Names
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Client
import ConsensusLeanLayers.Slots.NamesProof
import ConsensusLeanLayers.Slots.StoreAccepts
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Frame
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

public section

/-! # A store goes by the newest justified pair in it

`Check/TodayCallsPairs` for the stores of an engine. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.Reading

open Goldilocks Goldilocks.Store ProtocolBlocks Chain Finality

variable {V : Type} {x : Reading V} [Ordered x]

/-- **The pair of a store is the newest one** that a chain in it has justified at or above its root. -/
theorem newest_pair (hx : x.Sound) {st : Store x.P x.Payload} (hr : st.Reachable x.genesisPayload) (hsub : st.tree ⊆ x.held) :
    ∀ A ∈ st.tree, ∀ p, justified (⟨A.root⟩ : Name x) = some p → (⟨st.F.root⟩ : Name x) ≤ p.2 → 0 < st.hj ∧ (p.1 < st.hj ∨ p.1 = st.hj ∧ p.2.root ≤ st.J.root) := by
  induction hr with
  | refl =>
    intro A hA p hp
    have hA : (if A.root = _ then some _ else none) = some A := hA
    split_ifs at hA with e
    have h0 : (chain (⟨A.root⟩ : Name x)).hj = 0 := by
      rw [show (⟨A.root⟩ : Name x) = ⟨x.P.genesisRoot⟩ from Name.ext e, chain_genesis hx]
      rfl
    have hp : (if 0 < (chain (⟨A.root⟩ : Name x)).hj then some _ else none) = some p := hp
    rw [h0] at hp
    cases hp
  | @tail st st' hr hs ih =>
    rcases hs with ⟨B, hB⟩ | ⟨a, rfl⟩
    swap
    · have e : (st.onAttestation a).tree = st.tree ∧ (st.onAttestation a).F = st.F ∧ (st.onAttestation a).hj = st.hj ∧ (st.onAttestation a).J = st.J := by
        unfold onAttestation Store.tree
        split <;> exact ⟨rfl, rfl, rfl, rfl⟩
      rw [e.1] at hsub ⊢
      rw [e.2.1, e.2.2.1, e.2.2.2]
      exact ih hsub
    obtain ⟨ht, -, -, X, hX, Y, hY, eX, eY, h3, h4, -⟩ := accept_eq hr hB
    have hB' : B ∈ st'.tree := ht ▸ .inl rfl
    have hsub' : st.tree ⊆ x.held := fun A hA => hsub (ht ▸ .inr hA)
    have s' : x.IsStore st' := ⟨hr.tail (.inl ⟨B, hB⟩), hsub⟩
    have hF := (cache_invariants _ _ _ _ s'.reachable).1
    have hF₀ : st.F ∈ st'.tree := ht ▸ .inr (cache_invariants _ _ _ _ hr).1
    have up : (⟨st.F.root⟩ : Name x) ≤ ⟨st'.F.root⟩ :=
      (s'.le_iff hx hF₀ hF).2 ((finalized_monotone _ _ _).1 B _ hB)
    intro A hA p hp hroot
    have hroot := up.trans hroot
    -- the pair is newer than before, or the same
    have newer : 0 < st.hj ∧ (p.1 < st.hj ∨ p.1 = st.hj ∧ p.2.root ≤ st.J.root) → 0 < st'.hj ∧ (p.1 < st'.hj ∨ p.1 = st'.hj ∧ p.2.root ≤ st'.J.root) := fun h => by
      by_cases hq : st'.Anc st.F X ∧ LexLt (st.hj, st.J.root) ((st'.σ B.root).hj, X.root)
      · obtain ⟨e1, e2⟩ := h3 hq
        have := hq.2
        unfold LexLt at this
        dsimp only at this
        rw [e1, e2]
        omega
      · obtain ⟨e1, e2⟩ := h4 hq
        rw [e1, e2]
        exact h
    rw [ht] at hA
    rcases hA with rfl | hA
    swap
    · exact newer (ih hsub' A hA p hp hroot)
    -- the pair of the new block
    have hσ := s'.chain_eq hx hB'
    have h1 : (if 0 < (chain (⟨A.root⟩ : Name x)).hj then some ((chain (⟨A.root⟩ : Name x)).hj,
      (⟨(chain (⟨A.root⟩ : Name x)).J⟩ : Name x)) else none) = some p := hp
    split_ifs at h1 with h0
    cases h1
    rw [hσ] at h0 hroot ⊢
    dsimp only at hroot ⊢
    rw [← eX] at hroot ⊢
    have hFX := (s'.le_iff hx hF₀ hX).1 hroot
    by_cases hq : LexLt (st.hj, st.J.root) ((st'.σ A.root).hj, X.root)
    · obtain ⟨e1, e2⟩ := h3 ⟨hFX, hq⟩
      rw [e1, e2]
      exact ⟨h0, .inr ⟨rfl, le_rfl⟩⟩
    · obtain ⟨e1, e2⟩ := h4 fun h => hq h.2
      unfold LexLt at hq
      dsimp only at hq
      rw [e1, e2]
      omega

end Consensus.Layers.Slots.Reading
end

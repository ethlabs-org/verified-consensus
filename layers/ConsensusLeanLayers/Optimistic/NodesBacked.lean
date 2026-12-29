module
public import ConsensusLeanLayers.Combined.TodayCallsBacked
public import ConsensusLeanLayers.Optimistic.NodesLevel

@[expose] public section

/-! # Nodes that confirm early, for any quorum rule

`Combined/TodayCallsBacked` with optimistic confirmation. What `Optimistic/NodesLevel` claims
follows from `NodesBacked` too, and for a fixed set `NodesBacked` follows from the numbers. -/

namespace Consensus.Layers.Optimistic

open Chain Finality TodayCalls

variable {V B : Type} [PartialOrder B] [OrderBot B] {P : TodayCalls.Parts V B}

/-- **What nodes that confirm early need of any quorum rule.** `honest t` are those who are honest
at time `t`. -/
structure NodesBacked (r : TodayCalls.Run P) (committee : Nat → Set V)
    (honest : (time : Nat) → Set V) (enough : B → Set V → Prop) : Prop where
  decided : r.Backed honest enough
  less : ∀ t t', t ≤ t' → honest t' ⊆ honest t
  /-- **What a chain finalized, somebody voted to finalize before**, and only because a chain that
  he had then justified it (`Assumed.justified`). For this in turn somebody honest had signed. -/
  finalized : ∀ b p, P.text.record.final b = some p → ∀ v t, r.own v t = some b ∨
    .block b ∈ r.calls v t → ∃ t' < t, ∃ u, ∃ i, r.OwnFirst u t' i ∧
      let n := r.within u t' i
      ∃ b' ∈ n.known.chains, ((∃ L ∈ P.keeper.holds n.locks (t' / 4), b' ≤ L.block) ∨
        b' ≤ n.known.root) ∧ b' ≠ ⊥ ∧ r.SignedOn honest b' p
  /-- **Nobody gets a vote of his own before he votes.** -/
  once : ∀ s, ∀ u ∈ honest (4 * (s + 1)), ∀ t X, .vote (s + 1) u X ∈ r.calls u t →
    ∀ Y, .vote (s + 1) u Y ∉ (r.step u (4 * (s + 1))).take (untilVote r u (s + 1))
  /-- **A voter who is the whole committee votes for a block that he has then**, also if another
  node tells of his vote. He need not if he turns faulty right after he voted, but then he is no
  voter of the slot: he is one of the others. -/
  alone : ∀ s, ∀ u ∈ honest (4 * (s + 1)), u ∈ r.voters (s + 1) → committee (s + 1) = {u} →
    ∀ v t X, 4 * (s + 1) < t → t ≤ 4 * (s + 1) + 6 → .vote (s + 1) u X ∈ r.calls v t →
      X ∈ (r.voting u s).known.chains

/-- A rule that asks for more gives the same. -/
theorem NodesBacked.stricter {r : TodayCalls.Run P} {committee : Nat → Set V}
    {honest : (time : Nat) → Set V} {enough enough' : B → Set V → Prop}
    (h : NodesBacked r committee honest enough) (h' : ∀ T S, enough' T S → enough T S) :
    NodesBacked r committee honest enough' :=
  { h with decided := fun b p hp => h.decided b p ⟨hp.1, h' _ _ hp.2.1, hp.2.2⟩ }

end Consensus.Layers.Optimistic
end

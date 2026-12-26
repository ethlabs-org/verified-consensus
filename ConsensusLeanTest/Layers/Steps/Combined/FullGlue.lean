module
public import ConsensusLeanTest.Layers.Steps.Combined.Full
public import ConsensusLeanTest.Layers.Steps.Combined.FullObligations
public import ConsensusLeanTest.Layers.Steps.FastLocks.Glue
public import ConsensusLeanTest.Layers.Steps.ShortLocks.Obligations
public import ConsensusLeanTest.Layers.Steps.TwoProposers.Obligations
public import ConsensusLeanTest.Layers.Steps.Weights.Obligations

public section

/-! # The obligations give the claims of the combination

A fast lock may bind longer than a slow one here (`c > l`), so the contracts are used with the
longer of the two times. -/

namespace Consensus.Layers.Steps.Full

open Chain FastLocks ShortLocks TwoProposers Weights

variable {V B : Type} [PartialOrder B] [OrderBot B]

omit [OrderBot B] in
/-- From a good start the lifetime does not matter. -/
theorem start {o : Outcome V B} {l l' : Nat} (h : o.Safe l 0 ∧ o.Live l 0) :
    o.Safe l' 0 ∧ o.Live l' 0 :=
  have e : ∀ {a b s}, o.Settled a 0 s → o.Settled b 0 s := fun h => ⟨h.1, h.2.1, Or.inl rfl⟩
  ⟨fun s v C hs hC => have ⟨h1, h2, h3⟩ := h.1 s v C (e hs) hC
    ⟨h1, h2, fun s' v' C' hs' => h3 s' v' C' (e hs')⟩, fun s p Q hs => h.2 s p Q (e hs)⟩

theorem claims (f : FastWorks) (h : ChainWorks) (hn : WeightsCount) (hl : ShortLocking)
    (hB : ShortBacked) (ho : TwoProposals) (hs : ShortSteady) [Finite V] {k l c : Nat} (hk : l ≤ k)
    (hc : c ≤ k) : Claims V B k l c := by
  intro w committee r P hr
  obtain ⟨l1, -, l3⟩ := hl V B k l hr.tree hk
  have b := hB V B _ r k l hk hr (h.counting V B _ r (hn V w) hr)
  obtain ⟨h1, h2, h3, h4⟩ := f.claims h (base := shortLocks k l) (hold := max c l) rfl (hn V w)
    (max_le hc hk) (le_max_left _ _)
    ⟨l1.chain, fun n s X hX => have ⟨j, a, b, c⟩ := l1.rests n s X hX; ⟨j, a, by omega, c⟩⟩
    (hs V B k l c hc) l3
    (fun m e O v s X hX => have ⟨j, a, b, c⟩ := b m e O v s X hX; ⟨j, a, by omega, c⟩)
    (ho V B).1 (ho V B).2 hr
  exact ⟨h1, (start ⟨h2, h3⟩).1, (start ⟨h2, h3⟩).2, h4⟩

end Consensus.Layers.Steps.Full
end

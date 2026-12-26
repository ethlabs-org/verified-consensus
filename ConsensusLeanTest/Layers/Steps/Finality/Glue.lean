module
public import ConsensusLeanTest.Layers.Steps.Finality.Obligations
public import ConsensusLeanTest.Layers.Steps.Paper.Glue

public section

/-! # The obligations give the claims about finality -/

namespace Consensus.Layers.Steps.Finality

open Chain

variable {V B : Type} [Finite V] [PartialOrder B]

theorem accountable (h : ConflictShows) (hm : TwoThirdsMeet) : Accountable V B := by
  intro f hf hc
  obtain ⟨-, -, -, T, T', S, S', -, -, hS, hS', hsub⟩ := h V B f _ hf hc
  exact (hm V S S' hS hS').trans
    (Nat.mul_le_mul_left 3 (Set.ncard_le_ncard hsub (Set.toFinite _)))

omit [Finite V] in
/-- If a lock on every block that honest validators vote for is on one chain with `C`, so is every
finalized block, as long as no set without them is enough. -/
theorem stays {f : Record V B} {enough : B → Set V → Prop} (hf : f.Rules enough) {honest : Set V}
    {locks : V → Nat → Set B} (hl : f.FromLocks locks honest)
    (hq : ∀ T S, enough T S → (S ∩ honest).Nonempty) {C : B}
    (hC : ∀ u t, ∀ X ∈ locks u t, OneChain C X) : f.StaysWith C := by
  intro b p hb
  obtain ⟨u, hu, huh⟩ := hq _ _ (hf.finalize b p.1 p.2 hb).2.2.2.1
  obtain ⟨t, ht⟩ := hl b p.1 p.2 u huh hu
  exact hC u t _ ht

theorem agrees [OrderBot B] (h : ChainWorks) (hL : LocksStay) (hn : Paper.NumbersCount)
    (hl : Paper.SlowLocks) (hB : Paper.SlowLocksBacked) (ho : Paper.OneProposal) (k : Nat) :
    Agrees V B k := by
  intro r f honest hr hf hlock hcard m e v s C O hs hC
  have hc := h.counting V B _ r (hn V) hr
  have hu := (h.chooses V B _ _ _ r hc).1
  have hb := hB V B _ r k hr hc hu
  refine stays hf hlock (fun T S hS => ?_) (hL V B _ r k k hc hu
    ((hl V B k hr.tree).1.resting fun _ => rfl) hb
    (ho V B).1 (Paper.claims h hn hl hB ho V B k r hr).2.2.2 hr m e v s C O hs hC)
  by_contra hn
  have := Set.ncard_le_ncard (s := S) (t := honestᶜ) (fun x hx hh => hn ⟨x, hx, hh⟩)
    (Set.toFinite _)
  unfold twoThirds at hS
  omega

end Consensus.Layers.Steps.Finality
end

module
public import ConsensusLeanLayers.Framed.Level
public import ConsensusLeanLayers.Framed.Backed
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Lattice

public section

/-! # The greatest height that anybody has passes to all

If blocks pass from node to node unless a root is against them, the greatest height does without
this condition. A root that is against a block of height `H` is finalized at `H` or a greater
height, and the chain that finalized it is higher still.

`leader_stops` says of a leader that its block is on a block where a head may stop. -/

namespace Consensus.Layers.Framed

open Chain Finality

variable {V B : Type} [PartialOrder B] [OrderBot B] {f : Record V B}
  {justified : B → Option (Nat × B)} {K : V → Nat → Known B} {L : V → (time : Nat) → B → Prop}
  {r : Run V B} {honest : Set V} {enough enough' : B → Set V → Prop}

/-- **A node has a block as high as `b`, or its root is below `b`.** -/
theorem high_or_above (hf : f.Rules enough') (few : f.Binds)
    (ht : Tied f justified K L r honest enough) (u : V)
    (t : Nat) (b : B) : (K u t).root ≤ b ∨ ∃ b' ∈ r.has u t, f.height b ≤ f.height b' := by
  rcases ht.root u t with e | ⟨b', hb', h, e⟩
  · exact .inl (e ▸ bot_le)
  · rcases Nat.lt_or_ge h (f.height b) with hlt | hge
    · exact .inl (few _ _ _ _ e hlt).1
    · exact .inr ⟨b', hb', hge.trans (hf.finalize _ _ _ e).2.1.le⟩

/-- **So all get to the greatest height `H` that anybody had**, if they get each block that their
root is not against. -/
theorem highest_passed [Finite V] [Nonempty V] (hf : f.Rules enough') (few : f.Binds)
    (ht : Tied f justified K L r honest enough) {t t' : Nat} {U : Set V}
    (pass : ∀ v, ∀ b ∈ r.has v t, ∀ u ∈ U, (K u t').root ≤ b → b ∈ r.has u t') :
    ∃ H, (∀ v, ∀ b ∈ r.has v t, f.height b ≤ H) ∧ ∀ u ∈ U, ∃ b ∈ r.has u t', H ≤ f.height b := by
  have fin := Set.finite_iUnion fun v => ht.knows.finite v t
  obtain ⟨b, hb, top⟩ := fin.toFinset.exists_max_image f.height
    ⟨⊥, fin.mem_toFinset.2 (Set.mem_iUnion.2 ⟨Classical.arbitrary V, ht.genesis _ t⟩)⟩
  obtain ⟨v, hv⟩ := Set.mem_iUnion.1 (fin.mem_toFinset.1 hb)
  refine ⟨f.height b, fun w a ha =>
    top a (fin.mem_toFinset.2 (Set.mem_iUnion.2 ⟨w, ha⟩)), fun u hu => ?_⟩
  exact (high_or_above hf few ht u t' b).elim (fun h => ⟨b, pass v b hv u hu h, le_rfl⟩) id

/-- **A leader builds on a block where its head may stop.** Only a voter's head can be a lock. -/
theorem leader_stops {Φ : V → Nat → Limits B} {P : Parts V B} {frozen : Prop}
    (h : HeadsStop Φ P r frozen) (hf : r.Follows P)
    (hb : ∀ s p H X, P.ballot.builds s p H X → X = H) {s : Nat} {p : V} {Q : Proposal V B}
    (hQ : (p, Q) ∈ r.leaders (s + 1)) : Q.parent ∈ (Φ p (4 * (s + 1))).stop := by
  obtain ⟨-, -, e, H, hH, hH'⟩ := hf.proposes s p Q hQ
  rw [hb _ _ _ _ hH']
  rw [e] at hH
  exact (h p s _ H hH).resolve_right fun h => absurd h.1.2 (Nat.ne_of_lt (Nat.lt_succ_self _))

end Consensus.Layers.Framed
end

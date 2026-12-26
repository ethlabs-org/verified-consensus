module
public import ConsensusLeanTest.Layers.Chain.Outcomes
public import ConsensusLeanTest.Layers.Chain.Laws
public import ConsensusLeanTest.Layers.Plain.Text

@[expose] public section

/-! # The short text is a special case of the core -/

namespace Consensus.Layers.Plain

open Chain

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-- The same parts in the core: a level that counts by majority, with locks that stay. -/
noncomputable abbrev Parts.core (P : Parts V B) : Chain.Parts V B :=
  simple P.size { writes := P.writes } P.ballot

/-- The same run in the core: every node has every block, there is no root but genesis, and nobody
votes early. -/
def Run.core (r : Run V B) : Chain.Run V B where
  voters := r.voters
  others := r.others
  up s _ := r.awake s
  vote := r.vote
  seen := r.seen
  has _ _ := Set.univ
  root _ _ := ⊥
  early _ := ∅
  result := r.result
  received := r.received
  leaders := r.leaders

/-- **Still to be proved: the short text is a special case of the core.** Every run of it is a run
of the core with the same outcome, if nodes take votes only from proposals that they received. So
what is claimed of the core holds here. -/
def SpecialCase : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B] (P : Parts V B)
  (r : Run V B), (∀ s v S, P.ballot.takes s v S ⊆ S) → r.Follows P →
    r.core.Follows P.core ∧ (r.outcome P).Refines (r.core.outcome P.core)

/-- Then all guarantees carry over. -/
theorem SpecialCase.guarantees (h : SpecialCase) {P : Parts V B} {r : Run V B} {k l : Nat}
    {recovers outages : Prop} {progress : Nat → Prop} (hb : Balloting P.ballot)
    (claim : r.core.Follows P.core → (r.core.outcome P.core).Guarantees k l (recovers := recovers)
      (progress := progress) (outages := outages)) (hr : r.Follows P) :
    (r.outcome P).Guarantees k l (recovers := recovers) (progress := progress)
      (outages := outages) :=
  have ⟨h1, h2⟩ := h V B P r hb.among hr
  h2.guarantees (claim h1)

end Consensus.Layers.Plain
end

module
public import ConsensusLeanTest.Layers.Steps.Chain.Obligations

public section

/-! # The obligations of the chain and the contracts of the parts give the claims -/

namespace Consensus.Layers.Steps.Chain

/-- All that is still to be proved about the chain itself. -/
structure ChainWorks : Prop where
  counting : CountingWorks
  heads : HeadsExist
  start : StartWorks
  recovery : RecoveryWorks
  outage : OutageWorks

variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {P : Parts V B} {r : Run V B}
  {k life : Nat}

/-- Heads, and safety and progress from a good start. -/
theorem ChainWorks.fromStart (h : ChainWorks) (hc : Counts P.size) (hl : Locking P.locks life)
    (hb : Balloting P.ballot) (hs : ∀ s, P.ballot.Smooth s) (hr : r.Follows P) :
    r.HasHeads P ∧ r.Safe P life 0 ∧ r.Live P life 0 :=
  have c := h.counting V B P r hc hr
  have ⟨h1, h2⟩ := h.start V B P r life c hl hb hr
  ⟨h.heads V B P r life hc c hl hr, h1, fun s p Q h3 h4 => h2 s p Q h3 h4 (hs _)⟩

/-- Safety and progress after a disturbance. -/
theorem ChainWorks.again (h : ChainWorks) (hc : Counts P.size) (hl : Locking P.locks life)
    (ho : Rooted P.locks life) (hb : Balloting P.ballot) (hs : ∀ s, P.ballot.Smooth s)
    (hr : r.Follows P) : (∀ g, r.Safe P life g) ∧ ∀ g, r.Live P life g :=
  have h := h.recovery V B P r life (h.counting V B P r hc hr) hl ho hb hr
  ⟨fun g => (h g).1, fun g s p Q h3 h4 => (h g).2 s p Q h3 h4 (hs _)⟩

/-- The output survives an outage. -/
theorem ChainWorks.through (h : ChainWorks) (hk : life ≤ k) (hc : Counts P.size)
    (hl : Locking P.locks life) (ha : Arms P.locks k life) (hB : r.Backed P k life)
    (hb : Balloting P.ballot) (hr : r.Follows P) : r.Survives P k life :=
  h.outage V B P r k life hk (h.counting V B P r hc hr) hl ha hB hb hr

end Consensus.Layers.Steps.Chain
end

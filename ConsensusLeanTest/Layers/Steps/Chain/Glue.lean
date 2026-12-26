module
public import ConsensusLeanTest.Layers.Steps.Chain.Obligations
public import ConsensusLeanTest.Layers.Steps.Chain.ProblemGlue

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
  {k hold life : Nat}

/-- Heads, and safety and progress from a good start. -/
theorem ChainWorks.fromStart (h : ChainWorks) (hc : Counts P.size) (hl : Locking P.locks life)
    (hb : Balloting P.ballot) (hs : ∀ s, P.ballot.Smooth s) (hr : r.Follows P) :
    r.HasHeads P ∧ (r.outcome P).Safe life 0 ∧ (r.outcome P).Live life 0 :=
  have c := h.counting V B P r hc hr
  have ⟨h1, h2⟩ := h.start V B P r life c hl hb hr
  ⟨h.heads V B P r life hc c hl hr, h1, fun s p Q h3 h4 => h2 s p Q h3 h4 (hs _)⟩

/-- Safety and progress after a disturbance. -/
theorem ChainWorks.again (h : ChainWorks) (hc : Counts P.size) (hl : Locking P.locks life)
    (ho : Rooted P.locks life) (hb : Balloting P.ballot) (hs : ∀ s, P.ballot.Smooth s)
    (hr : r.Follows P) : (∀ g, (r.outcome P).Safe life g) ∧ ∀ g, (r.outcome P).Live life g :=
  have h := h.recovery V B P r life (h.counting V B P r hc hr) hl ho hb hr
  ⟨fun g => (h g).1, fun g s p Q h3 h4 => (h g).2 s p Q h3 h4 (hs _)⟩

/-- The output survives an outage. -/
theorem ChainWorks.throughArmed (h : ChainWorks) (hk : hold ≤ k) (hc : Counts P.size)
    (hl : Locking P.locks hold) (ha : r.Armed P k life) (hB : r.Backed P P.locks k hold life)
    (hb : Balloting P.ballot) (hr : r.Follows P) : (r.outcome P).Survives k life :=
  h.outage V B P r k hold life hk (h.counting V B P r hc hr) hl ha hB hb hr

/-- The same, for locks that stay whatever others vote for. -/
theorem ChainWorks.through (h : ChainWorks) (hk : hold ≤ k) (hc : Counts P.size)
    (hl : Locking P.locks hold) (ha : Arms P.locks k life) (hB : r.Backed P P.locks k hold life)
    (hb : Balloting P.ballot) (hr : r.Follows P) : (r.outcome P).Survives k life :=
  h.throughArmed hk hc hl (fun _ m C hk hC s h1 h2 _ => ha _ m C hk hC s h1 h2) hB hb hr

/-- **All claims at once**, for locks that meet all four contracts. -/
theorem ChainWorks.all (h : ChainWorks) (hk : life ≤ k) (hc : Counts P.size)
    (hl : Locking P.locks life) (ho : Rooted P.locks life) (ha : Arms P.locks k life)
    (hB : r.Counted P → r.Backed P P.locks k life life) (hb : Balloting P.ballot)
    (hs : ∀ s, P.ballot.Smooth s) (hr : r.Follows P) : r.HasHeads P ∧
      (∀ g, (r.outcome P).Safe life g) ∧ (∀ g, (r.outcome P).Live life g) ∧
        (r.outcome P).Survives k life :=
  have ⟨h1, h2⟩ := h.again hc hl ho hb hs hr
  ⟨(h.fromStart hc hl hb hs hr).1, h1, h2,
    h.through hk hc hl ha (hB (h.counting V B P r hc hr)) hb hr⟩

omit [Finite V] in
/-- The two plain facts that the generic problem needs besides the claims. -/
theorem Run.plain (hc : Counts P.size) (hr : r.Follows P) : Plain (r.outcome P) where
  closed := fun v s C D ⟨⟨R, hR, hC⟩, hX⟩ hD => ⟨⟨R, hR, hD.trans hC⟩, fun X hx =>
    (hX X hx).elim (fun h => Or.inl (hD.trans h)) fun h => hr.tree _ _ _ hD h⟩
  someone s hs := by
    obtain ⟨v, hv⟩ : (r.voters (s + 1)).Nonempty := by
      by_contra hn
      have h : P.size (s + 1) (r.others (s + 1)) < P.size (s + 1) (r.voters (s + 1)) := hs.majority
      rw [Set.not_nonempty_iff_eq_empty.1 hn, hc.empty] at h
      omega
    exact ⟨v, hr.joined s hv⟩

end Consensus.Layers.Steps.Chain
end

module
public import ConsensusLeanTest.Layers.Steps.Chain.Obligations
public import ConsensusLeanTest.Layers.Steps.Chain.ProblemGlue

public section

/-! # The obligations of the chain and the contracts of the parts give the claims -/

namespace Consensus.Layers.Steps.Chain

/-- All that is still to be proved about the chain itself. -/
structure ChainWorks : Prop where
  counting : CountingWorks
  chooses : MajorityChooses
  heads : HeadsExist
  start : StartWorks
  recovery : RecoveryWorks
  outage : OutageWorks

variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {P : Parts V B} {r : Run V B}
  {k hold life : Nat} {size : Nat → Set V → Nat} {locks : (Nat → Note V B) → Nat → Set B}
  {b : Ballot V B}

omit [Finite V] in
/-- A lock rule that rests on results does so on every run. -/
theorem Locking.resting (hl : Locking locks life) (hP : ∀ v, P.locks v = locks) : r.Resting P :=
  fun v s n hn X hX =>
    have ⟨j, h1, _, R, hR, hX⟩ := hl.rests n s X (hP v ▸ hX)
    Or.inr ⟨v, j, R, h1, (hn j).symm.trans hR, hX⟩

omit [Finite V] [OrderBot B] in
/-- Locks that stay whatever others vote for. -/
theorem Arms.armed (ha : Arms locks k life) (hP : ∀ v, P.locks v = locks) : r.Armed P k life :=
  fun v _ _ _ hk hC s h1 h2 _ _ _ => show _ ∈ P.locks v _ s from hP v ▸ ha _ _ _ hk hC s h1 h2

/-- Heads, and safety and progress from a good start. -/
theorem ChainWorks.fromStart (h : ChainWorks) (hc : Counts size) (hl : Locking locks life)
    (hb : Balloting b) (hs : ∀ s, b.Smooth s) (hr : r.Follows (simple size locks b)) :
    r.HasHeads (simple size locks b) ∧ (r.outcome (simple size locks b)).Safe life 0 ∧
      (r.outcome (simple size locks b)).Live life 0 :=
  have c := h.counting V B _ r hc hr
  have ⟨c1, _, c3⟩ := h.chooses V B size locks b r c
  have ⟨h1, h2⟩ := h.start V B _ r life c c1 (hl.resting fun _ => rfl) hb hr
  ⟨h.heads V B size locks b r life hc c hl, h1,
    fun s p Q h3 h4 => h2 s p Q h3 h4 (hs _) (c3 s (h3.1 s h3.2.1))⟩

/-- Safety and progress after a disturbance. -/
theorem ChainWorks.again (h : ChainWorks) (hc : Counts size) (hl : Locking locks life)
    (ho : Rooted locks life) (hb : Balloting b) (hs : ∀ s, b.Smooth s)
    (hr : r.Follows (simple size locks b)) :
    (∀ g, (r.outcome (simple size locks b)).Safe life g) ∧
      ∀ g, (r.outcome (simple size locks b)).Live life g :=
  have c := h.counting V B _ r hc hr
  have ⟨c1, c2, c3⟩ := h.chooses V B size locks b r c
  have h := h.recovery V B _ r life c c1 c2 (hl.resting fun _ => rfl) (fun _ => ho) hb hr
  ⟨fun g => (h g).1, fun g s p Q h3 h4 => (h g).2 s p Q h3 h4 (hs _) (c3 s (h3.1 s h3.2.1))⟩

/-- The output survives an outage. -/
theorem ChainWorks.throughArmed (h : ChainWorks) (hc : Counts size) (hl : Locking locks hold)
    (ha : r.Armed (simple size locks b) k life)
    (hB : r.Backed (simple size locks b) (fun _ => locks) k life) (hb : Balloting b)
    (hr : r.Follows (simple size locks b)) :
    (r.outcome (simple size locks b)).Survives k life :=
  have c := h.counting V B _ r hc hr
  h.outage V B _ r k life c (h.chooses V B size locks b r c).1 (hl.resting fun _ => rfl) ha hB hb hr

/-- The same, for locks that stay whatever others vote for. -/
theorem ChainWorks.through (h : ChainWorks) (hc : Counts size) (hl : Locking locks hold)
    (ha : Arms locks k life) (hB : r.Backed (simple size locks b) (fun _ => locks) k life)
    (hb : Balloting b) (hr : r.Follows (simple size locks b)) :
    (r.outcome (simple size locks b)).Survives k life :=
  h.throughArmed hc hl (ha.armed fun _ => rfl) hB hb hr

/-- **All claims at once**, for locks that meet all four contracts. -/
theorem ChainWorks.all (h : ChainWorks) (hc : Counts size) (hl : Locking locks life)
    (ho : Rooted locks life) (ha : Arms locks k life)
    (hB : r.Counted (simple size locks b) → r.Chooses (simple size locks b) →
      r.Backed (simple size locks b) (fun _ => locks) k life)
    (hb : Balloting b) (hs : ∀ s, b.Smooth s) (hr : r.Follows (simple size locks b)) :
    r.HasHeads (simple size locks b) ∧
      (∀ g, (r.outcome (simple size locks b)).Safe life g) ∧
        (∀ g, (r.outcome (simple size locks b)).Live life g) ∧
          (r.outcome (simple size locks b)).Survives k life :=
  have ⟨h1, h2⟩ := h.again hc hl ho hb hs hr
  have c := h.counting V B _ r hc hr
  ⟨(h.fromStart hc hl hb hs hr).1, h1, h2,
    h.through hc hl ha (hB c (h.chooses V B _ _ _ r c).1) hb hr⟩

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

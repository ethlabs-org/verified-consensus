module
public import ConsensusLeanTest.Layers.Steps.Chain.Claims

@[expose] public section

/-! # A step between two levels of the chain

`o` is the outcome of a run at a detailed level and `o'` that of the simple run in it. The nodes
vote and confirm the same, and a slot that is good in detail is good in the simple run. Then all
claims carry over. -/

namespace Consensus.Layers.Steps.Chain

variable {V B : Type} [PartialOrder B]

/-- **What a step owes.** -/
structure Outcome.Refines (o o' : Outcome V B) : Prop where
  good : ∀ s, o.good s → o'.good s
  awake : o.awake = o'.awake
  voters : o.voters = o'.voters
  vote : o.vote = o'.vote
  confirms : ∀ v s C, o.confirms v s C ↔ o'.confirms v s C
  onlyLeader : ∀ s p Q, o.good s → o.onlyLeader s p Q → o'.onlyLeader s p Q

namespace Outcome.Refines

variable {o o' : Outcome V B} {k life g : Nat}

theorem all (h : o.Refines o') {s : Nat} {C : B} : o'.AllVoteFor s C ↔ o.AllVoteFor s C := by
  simp only [AllVoteFor, h.voters, h.vote]

omit [PartialOrder B] in
theorem settled (h : o.Refines o') {s : Nat} (hs : o.Settled life g s) : o'.Settled life g s :=
  ⟨fun i hi => h.good i (hs.1 i hi), hs.2⟩

theorem safe (h : o.Refines o') (ho : o'.Safe life g) : o.Safe life g := by
  intro s v C hs hC
  obtain ⟨h1, h2, h3⟩ := ho s v C (h.settled hs) ((h.confirms ..).1 hC)
  exact ⟨fun s' hs' => h.all.1 (h1 s' hs'), fun s' hs' w hw =>
    (h.confirms ..).2 (h2 s' hs' w (h.awake ▸ hw)),
    fun s' v' C' hs' hC' => h3 s' v' C' (h.settled hs') ((h.confirms ..).1 hC')⟩

omit [PartialOrder B] in
theorem live (h : o.Refines o') (ho : o'.Live life g) : o.Live life g :=
  fun s p Q hs hl v hv => (h.confirms ..).2
    (ho s p Q (h.settled hs) (h.onlyLeader s p Q (hs.1 s hs.2.1) hl) v (h.awake ▸ hv))

theorem survives (h : o.Refines o') (ho : o'.Survives k life) : o.Survives k life := by
  intro m e v s C O hs hC
  obtain ⟨h1, h2, h3⟩ := ho m e v s C ⟨fun i hi => h.good i (O.before i hi),
    fun i hi => h.good i (O.after i hi), O.short, h.voters ▸ h.awake ▸ O.stayed⟩ hs
      ((h.confirms ..).1 hC)
  exact ⟨fun s' hs' => h.all.1 (h1 s' hs'), fun s' hs' w hw =>
    (h.confirms ..).2 (h2 s' hs' w (h.awake ▸ hw)),
    fun w hw s' a b D hD => h3 w (h.awake ▸ hw) s' a b D ((h.confirms ..).1 hD)⟩

omit [PartialOrder B] in
/-- Two steps make a step. -/
theorem trans {o'' : Outcome V B} (h : o.Refines o') (h' : o'.Refines o'') : o.Refines o'' :=
  ⟨fun s hs => h'.good s (h.good s hs), h.awake.trans h'.awake, h.voters.trans h'.voters,
    h.vote.trans h'.vote, fun v s C => (h.confirms v s C).trans (h'.confirms v s C),
    fun s p Q hs hl => h'.onlyLeader s p Q (h.good s hs) (h.onlyLeader s p Q hs hl)⟩

end Outcome.Refines

end Consensus.Layers.Steps.Chain
end

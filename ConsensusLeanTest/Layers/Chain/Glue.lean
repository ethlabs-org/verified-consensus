module
public import ConsensusLeanTest.Layers.Chain.Obligations
public import ConsensusLeanTest.Layers.Chain.ProblemGlue

public section

/-! # The obligations of the chain and the contracts of the parts give the claims -/

namespace Consensus.Layers.Chain

/-- All that is still to be proved about the chain itself. -/
structure ChainWorks : Prop where
  counting : CountingWorks
  reads : MajorityReads
  heads : HeadsExist
  start : StartWorks
  recovery : RecoveryWorks
  outage : OutageWorks
  stay : LocksStay
  holding : HoldingWorks
  both : BothSound

variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {P : Parts V B} {r : Run V B}
  {k life : Nat} {size : Nat → Set V → Nat} {Λ : Locks V B} {b : Ballot V B}

/-! ## Two rules together -/

omit [Finite V] [OrderBot B] in
theorem LockRule.Rooted.and {ρ ρ' : LockRule V B} (h : ρ.Rooted k) (h' : ρ'.Rooted k) :
    (ρ.and ρ').Rooted k := fun j n H L hL => hL.elim (h j n H L) (h' j n H L)

omit [Finite V] in
theorem LockRule.Fair.and {ρ ρ' : LockRule V B} (h : ρ.Fair r P k) (h' : ρ'.Fair r P k) :
    (ρ.and ρ').Fair r P k := fun v j H L hL => hL.elim (h v j H L) (h' v j H L)

omit [Finite V] [OrderBot B] in
theorem LockRule.Covers.and {ρ : LockRule V B} (h : ρ.Covers k life) (ρ' : LockRule V B) :
    (ρ.and ρ').Covers k life := fun j n H X hX =>
  let ⟨L, h1, h2⟩ := h j n H X hX
  ⟨L, Or.inl h1, h2⟩

omit [Finite V] [PartialOrder B] [OrderBot B] in
theorem next_still (ρ : LockRule V B) (v D s H) :
    ({ writes := ρ } : Locks V B).next v D s H = H := by
  simp [Locks.next, Locks.left, Locks.moved]

omit [Finite V] [PartialOrder B] [OrderBot B] in
/-- Locks that do not move are held as they were written, if the rule does not look at them. -/
theorem held_still {ρ : LockRule V B} (hρ : ∀ j n H, ρ j n H = ρ j n ∅) (v : V)
    (D : Diary V B) (s : Nat) : ({ writes := ρ } : Locks V B).held v D s =
      {L | ∃ j < s, L ∈ ρ j (fun i _ => D.notes i) ∅ ∧ s < L.last} := by
  induction s with
  | zero => exact Set.ext fun L => ⟨fun h => h.elim, fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)⟩
  | succ s ih =>
    ext L
    rw [Locks.held]
    simp only [next_still, hρ s _ _]
    rw [ih]
    constructor
    · rintro ⟨⟨j, h1, h2, -⟩ | h, h3⟩
      · exact ⟨j, by omega, h2, h3⟩
      · exact ⟨s, Nat.lt_succ_self s, h, h3⟩
    · rintro ⟨j, h1, h2, h3⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | rfl
      · exact ⟨Or.inl ⟨j, h, h2, by omega⟩, h3⟩
      · exact ⟨Or.inr h2, h3⟩

omit [Finite V] [PartialOrder B] [OrderBot B] in
/-- What binds a node then. -/
theorem binds_still {ρ : LockRule V B} (hρ : ∀ j n H, ρ j n H = ρ j n ∅) {v : V}
    {D : Diary V B} {s : Nat} {votes : Look V B} {X : B} :
    X ∈ Lock.block '' ({ writes := ρ } : Locks V B).moved v s votes
      (({ writes := ρ } : Locks V B).held v D s) ↔
        ∃ j < s, ∃ L ∈ ρ j (fun i _ => D.notes i) ∅, s < L.last ∧ L.block = X := by
  rw [held_still hρ]
  simp only [Locks.moved, Set.image_id', Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨L, ⟨j, h1, h2, h3⟩, h4⟩ => ⟨j, h1, L, h2, h3, h4⟩,
    fun ⟨j, h1, L, h2, h3, h4⟩ => ⟨L, ⟨j, h1, h2, h3⟩, h4⟩⟩

omit [Finite V] [OrderBot B] in
/-- Locks that do not move stay where they are. -/
theorem still (ρ : LockRule V B) : ({ writes := ρ } : Locks V B).Lowers ∧
    ∀ (r : Run V B) P, ({ writes := ρ } : Locks V B).Keeps r P :=
  ⟨⟨fun _ _ _ _ => ⟨le_rfl, rfl⟩, fun _ _ _ => ⟨le_rfl, rfl⟩⟩,
    fun _ _ _ _ _ _ _ _ _ h => ⟨h, h⟩⟩

/-! ## The claims of a level that counts by majority -/

/-- **What a level without recovery gets**, for sound locks. What is left is that the output
survives outages, on some condition. -/
theorem ChainWorks.fromStart (h : ChainWorks) (hc : Counts size) (hl : Λ.writes.Sound k)
    (hm : Λ.Lowers) (hb : Balloting b) (hs : ∀ s, b.Smooth s) (hr : r.Follows (simple size Λ b))
    {outages : Prop} (ho : outages → (r.outcome (simple size Λ b)).Survives k life) :
    (r.outcome (simple size Λ b)).Guarantees k life (recovers := False) (outages := outages) :=
  have c := h.counting V B _ r hc hr
  have ⟨q, _, a⟩ := h.reads V B _ r rfl c hr
  have l := h.holding V B (byMajority size) Λ b r k hr.tree hl hm
  have ⟨h1, h2⟩ := h.start V B _ r life q c l.resting hb hr
  { heads := h.heads V B _ r rfl hc c l.together l.resting
    safe := fun _ hg => hg.elim (fun h => h ▸ h1) False.elim
    live := fun _ hg => hg.elim
      (fun h => h ▸ fun s p Q h3 h4 h5 _ => h2 s p Q h3 h4 h5 (hs _) fun _ => a s) False.elim
    survives := ho }

/-- **What a level with recovery gets**, for locks that rest on `life` results in a row. Progress
may have a condition on a slot, under which its voters go along with the proposer. -/
theorem ChainWorks.again (h : ChainWorks) (hc : Counts size) (hl : Λ.writes.Sound life)
    (hm : Λ.Lowers) (ho : Λ.writes.Rooted life) (hb : Balloting b) {progress : Nat → Prop}
    (hs : ∀ s, progress s → b.Smooth s) (hr : r.Follows (simple size Λ b))
    (hv : (r.outcome (simple size Λ b)).Survives k life) :
    (r.outcome (simple size Λ b)).Guarantees k life (progress := progress) :=
  have c := h.counting V B _ r hc hr
  have ⟨q, p, a⟩ := h.reads V B _ r rfl c hr
  have l := h.holding V B (byMajority size) Λ b r life hr.tree hl hm
  have w := h.recovery V B _ r life q p c l.resting (l.rooted ho) hb hr
  { heads := h.heads V B _ r rfl hc c l.together l.resting
    safe := fun g _ => (w g).1
    live := fun g _ s p Q h3 h4 h5 hp => (w g).2 s p Q h3 h4 h5 (hs _ hp) (a s)
    survives := fun _ => hv }

/-- The output survives an outage, and no lock is against it. -/
theorem ChainWorks.through (h : ChainWorks) (hk : life ≤ k) (hc : Counts size)
    (hl : Λ.writes.Sound k) (hm : Λ.Lowers) (hf : Λ.writes.Fair r (simple size Λ b) k)
    (ha : Λ.writes.Covers k life) (hs : Λ.Keeps r (simple size Λ b)) (hb : Balloting b)
    (hr : r.Follows (simple size Λ b)) : let P := simple size Λ b
      (r.outcome P).Survives k life ∧ ∀ m e v s C, (r.outcome P).Outage k life m e →
        s + k + 1 ≤ m → r.Confirms P v s C → ∀ s', (r.outcome P).GoodFrom e s' →
          ∀ u, ∀ t ≤ s' + 1, ∀ X ∈ r.mayBind P u t, OneChain C X :=
  have c := h.counting V B _ r hc hr
  have ⟨q, _⟩ := h.reads V B _ r rfl c hr
  have l := h.holding V B (byMajority size) Λ b r k hr.tree hl hm
  have a := l.steady k hf
  have a' := l.covered k life ha hs
  ⟨h.outage V B _ r k life hk q c a a' hb hr, h.stay V B _ r k life hk q c a a' hb hr⟩

omit [Finite V] in
/-- The three plain facts that the generic problem needs besides the claims. -/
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
  leader s p Q h := (hr.proposes s p Q (h.1 ▸ Set.mem_singleton _)).1

end Consensus.Layers.Chain
end

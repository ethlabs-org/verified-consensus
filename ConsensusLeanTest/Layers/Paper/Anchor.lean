module
public import ConsensusLeanTest.Layers.Chain.Glue
public import ConsensusLeanTest.Layers.Paper.Level
public import ConsensusLeanTest.Refinement.Paper

public section

/-! # The anchor: this level says at least what `Refinement/Paper` says

A run of the earlier text is a run here (`ofPaper`), with the same rules, and the claims here give
the earlier claims for it. One rule differs. If a proposal lists a vote that the node does not have,
but it has seen two others of the same sender, then the node takes the vote here, as today, and not
in the earlier text. So the anchor is for runs in which this does not happen (`NoThird`). -/

namespace Consensus.Layers.Paper

open Chain
open Consensus.Goldilocks.Test

variable {V B : Type} [PartialOrder B] [OrderBot B] {r : Paper.Run V B} {k : Nat}

/-- A proposal of the earlier text. -/
@[expose] def proposal (Q : Paper.Proposal V B) : Proposal V B := ⟨Q.block, Q.parent, Q.votes⟩

/-- A run of the earlier text. "The only proposal received" becomes a set with one proposal. -/
@[expose] def ofPaper (r : Paper.Run V B) : Run V B where
  voters := r.voters
  others := r.others
  awake := r.awake
  vote := r.vote
  seen := r.seen
  result := r.result
  received s v := {Q | ∃ Q', r.received s v = some Q' ∧ Q = proposal Q'}
  leaders s := {x | ∃ p Q', r.leader s = some (p, Q') ∧ x = (p, proposal Q')}

omit [PartialOrder B] [OrderBot B] in
theorem received_eq {s : Nat} {v : V} {Q : Proposal V B} :
    (ofPaper r).received s v = {Q} ↔ ∃ Q', r.received s v = some Q' ∧ Q = proposal Q' := by
  simp only [ofPaper]
  constructor
  · intro h
    exact h.superset (Set.mem_singleton Q)
  · rintro ⟨Q', h, rfl⟩
    ext Q
    simp [h]

/-- A listed vote whose sender the node has seen vote twice is one that the node has. -/
@[expose] def NoThird (r : Paper.Run V B) : Prop := ∀ v s P, r.received (s + 1) v = some P →
  ∀ x ∈ P.votes, x.1 ∈ votedTwice (r.seen v s 5) → x ∈ r.seen v s 5

theorem view_eq (hn : NoThird r) (v : V) (s : Nat) :
    (ofPaper r).view (goldilocks V B k).ballot v s = r.view v s := by
  refine congrArg (r.seen v s 3 ∪ ·) (Set.ext fun x => ?_)
  constructor
  · rintro ⟨⟨Q, hQ, hx⟩, hs⟩
    obtain ⟨Q', h, rfl⟩ := received_eq.1 hQ
    exact ⟨hs.elim id (hn v s Q' h x hx), Q', h, hx⟩
  · rintro ⟨hs, Q', h, hx⟩
    exact ⟨⟨_, received_eq.2 ⟨Q', h, rfl⟩, hx⟩, Or.inl hs⟩

/-- The locks are the same. -/
theorem locked {v : V} {s : Nat} {S : Votes V B} {X : B} :
    X ∈ (goldilocks V B k).binds (ofPaper r) v s S ↔ r.Locked k v (s + 1) X := by
  refine (binds_still fun _ _ _ => rfl).trans ⟨?_, fun ⟨j, h1, h2, h3, h4⟩ => ?_⟩
  · rintro ⟨j, h1, L, ⟨-, h2, h3⟩, h4, rfl⟩
    exact ⟨j, by omega, by omega, h2.1, fun i h5 h6 => h2.2 i h6 h5⟩
  · exact ⟨j, by omega, ⟨"slow", X, j + k⟩, ⟨rfl, ⟨h3, fun i h5 h6 => h4 i h6 h5⟩, rfl⟩, h2, rfl⟩

theorem confirms {v : V} {s : Nat} {C : B} :
    (ofPaper r).Confirms (goldilocks V B k) v s C ↔ r.Confirms k v s C :=
  and_congr_right fun _ => ⟨fun h X hX => h X (locked.2 hX), fun h X hX => h X (locked.1 hX)⟩

theorem head {v : V} {s : Nat} {S : Votes V B} {H : B} (h : r.Head k v (s + 1) S H) :
    (ofPaper r).Head (goldilocks V B k) v s S H :=
  ⟨fun X hX => h.1 X (locked.1 hX), fun C hC hX => h.2 C hC fun X h => hX X (locked.2 h),
    h.3.imp id (·.imp_left locked.2)⟩

/-- **The rules carry over.** -/
theorem follows (hn : NoThird r) (h : r.Follows k) : (ofPaper r).Follows (goldilocks V B k) where
  tree := h.tree
  start := h.start
  genuine := h.genuine
  keeps := h.keeps
  joined := h.joined
  results := h.results
  asleep := h.asleep
  onParent := by
    rintro s v _ ⟨Q, hQ, rfl⟩
    exact h.onParent s v Q hQ
  votes s v hv := by
    obtain ⟨H, hH, hX⟩ := h.votes s v hv
    refine ⟨H, (view_eq (k := k) hn v s).symm ▸ head hH, ?_⟩
    rcases hX with ⟨Q, hQ, h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨_, received_eq.2 ⟨Q, hQ, rfl⟩, h1, h2⟩
    · refine Or.inr ⟨fun Q hQ => ?_, h2⟩
      obtain ⟨Q', h, rfl⟩ := received_eq.1 hQ
      exact h1 Q' h
  proposes := by
    rintro s p Q ⟨p', Q', hl, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨h1, h2, h3⟩ := h.proposes s p Q' hl
    exact ⟨h1, h2, _, head h3, rfl⟩

theorem good {s : Nat} (h : r.Good s) : (ofPaper r).Good (goldilocks V B k).size s where
  arrive := h.arrive
  relay v hv w hw d h1 h2 := fun _ _ hX => Or.inl (h.relay v hv w hw d h1 h2 hX)
  proposal := by
    rintro _ ⟨p, Q, hl, rfl⟩ v hv
    exact ⟨Q, h.proposal p Q hl v hv, rfl⟩
  majority := h.majority

theorem settled {g s : Nat} (h : r.Settled k g s) :
    ∀ s' ≥ s, ((ofPaper r).outcome (goldilocks V B k)).Settled k g s' := fun s' hs' =>
  ⟨fun i hi _ => good (h.1 i hi), h.2.1.trans hs', h.2.2.imp id fun h => h.trans (by omega)⟩

/-- **The claims here give the earlier claims.** -/
theorem anchor (h : Claims V B k) (hn : NoThird r) (hr : r.Follows k) :
    r.Safe k ∧ r.Live k ∧ (2 ≤ k → r.Survives k) := by
  obtain ⟨-, h1, h2, h3⟩ := h _ (follows hn hr)
  refine ⟨fun g s v C hs hC => ?_, fun g s p Q hs hl v hv => ?_, fun hk m e v s C O hs hC => ?_⟩
  · obtain ⟨a, b, c⟩ := h1 g (Or.inr trivial) s v C (settled hs s le_rfl) (confirms.2 hC)
    refine ⟨fun s' hs' => ?_, fun s' hs' w hw => confirms.1 (b s' hs' (settled hs s' hs'.le) w hw),
      fun s' v' C' hs' hC' => c s' v' C' (settled hs' s' le_rfl) (confirms.2 hC')⟩
    obtain ⟨t, rfl⟩ : ∃ t, s' = t + 1 := ⟨s' - 1, by omega⟩
    exact a t (by omega) (settled hs t (by omega))
  · refine confirms.1 (h2 g (Or.inr trivial) s p (proposal Q) (settled hs s le_rfl)
      (good (hs.1 (s + 1) (Nat.le_succ_of_le hs.2.1))) ⟨?_, ?_⟩ trivial v hv)
    · ext x
      simp [ofPaper, hl]
    · rintro w hw _ ⟨Q', hQ', rfl⟩
      obtain rfl := Option.some.inj (((hs.1 s hs.2.1).proposal p Q hl w hw).symm.trans hQ')
      rfl
  · obtain ⟨a, b, c⟩ := h3 trivial m e v s C ⟨fun i hi => good (O.before i hi.le),
      (good (O.before m le_rfl)).toOnTime, O.short, hk,
      O.stayed⟩ hs (confirms.2 hC)
    have after : ∀ s', ((ofPaper r).outcome (goldilocks V B k)).GoodFrom e s' :=
      fun _ i hi _ => good (O.after i hi)
    refine ⟨fun s' hs' => ?_, fun s' hs' w hw => confirms.1 (b s' hs' (after s') w hw),
      fun w hw s' h4 h5 D hD => c w hw s' h4.le h5 D (confirms.2 hD)⟩
    obtain ⟨t, rfl⟩ : ∃ t, s' = t + 1 := ⟨s' - 1, by omega⟩
    exact a t (by omega) (after t)

end Consensus.Layers.Paper
end

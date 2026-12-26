module
public import ConsensusLeanTest.Layers.BlankSlate.Levels.G1Glue
public import ConsensusLeanTest.Refinement.Paper

public section

/-! # G1 gives the claims of `Paper`

The anchor. Every run of `Paper` that follows its rules is a run of the voting family that follows
the rules of `G1.paper` (`follows`). So the claims of G1 give `Paper.Run.Safe`, `Live` and
`Survives` word for word, and so do the obligations of G1. -/

namespace Consensus.Slate.G1

open Consensus.Slate.Voting Consensus.Slate.Carry Consensus.Goldilocks.Test

variable {V B : Type} [PartialOrder B] [OrderBot B] {k : Nat}

/-- A proposal of `Paper`, as one of the voting family. -/
def conv (P : Paper.Proposal V B) : Proposal V B := ⟨P.block, P.parent, P.votes⟩

/-- **A run of `Paper`, as a run of the voting family.** A node received the one proposal that
`Paper` records for it, or none. The locks are those that `Paper` defines. -/
def ofPaper (r : Paper.Run V B) (k : Nat) : Run V B where
  voters := r.voters
  others := r.others
  awake := r.awake
  vote := r.vote
  seen := r.seen
  received s v := {Q | ∃ P, r.received s v = some P ∧ conv P = Q}
  leaders s := {x | ∃ P, r.leader s = some (x.1, P) ∧ conv P = x.2}
  result := r.result
  locked := r.Locked k

variable {r : Paper.Run V B}

omit [PartialOrder B] [OrderBot B] in
theorem conv_inj {P P' : Paper.Proposal V B} (h : conv P = conv P') : P = P' := by
  cases P
  cases P'
  simp only [conv, Proposal.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

omit [OrderBot B] in
theorem received_single {s : Nat} {v : V} {Q : Proposal V B} :
    (ofPaper r k).received s v = {Q} ↔ ∃ P, r.received s v = some P ∧ conv P = Q := by
  constructor
  · intro h
    have : Q ∈ (ofPaper r k).received s v := by rw [h]; rfl
    exact this
  · rintro ⟨P, hP, rfl⟩
    ext Q'
    constructor
    · rintro ⟨P', hP', rfl⟩
      rw [Option.some.inj (hP'.symm.trans hP)]
      rfl
    · rintro rfl
      exact ⟨P, hP, rfl⟩

omit [OrderBot B] in
theorem view_eq (s : Nat) (v : V) : one.view (ofPaper r k) v s = r.view v s := by
  ext x
  refine or_congr Iff.rfl (and_congr Iff.rfl
    ⟨?_, fun ⟨P, hP, hx⟩ => ⟨conv P, received_single.mpr ⟨P, hP, rfl⟩, hx⟩⟩)
  rintro ⟨Q, hQ, hx⟩
  obtain ⟨P, hP, rfl⟩ := received_single.mp hQ
  exact ⟨P, hP, hx⟩

theorem head {v : V} {s : Nat} {votes : Paper.Votes V B} {H : B}
    (h : r.Head k v (s + 1) votes H) : (ofPaper r k).Head unit v s votes H :=
  ⟨h.aboveLocks, h.aboveMajorities, h.isOne⟩

/-- **A run that follows the rules of `Paper` follows the rules of G1.** -/
theorem follows (h : r.Follows k) : (paper V B k).Follows (ofPaper r k) where
  tree := h.tree
  start := h.start
  genuine := h.genuine
  keeps := h.keeps
  joined := h.joined
  results := h.results
  asleep := h.asleep
  locks v s X := by
    constructor
    · rintro ⟨j, h1, h2, h3, h4⟩
      exact ⟨slow k, List.mem_singleton.mpr rfl, j, h1, h2, ⟨h3, h4⟩, True.intro⟩
    · rintro ⟨K, hK, j, h1, h2, h3, -⟩
      obtain rfl := List.mem_singleton.mp hK
      exact ⟨j, h1, h2, h3.1, h3.2⟩
  onParent s v Q := by
    rintro ⟨P, hP, rfl⟩
    exact h.onParent s v P hP
  votes s v hv := by
    obtain ⟨H, hH, hc⟩ := h.votes s v hv
    refine ⟨H, view_eq (r := r) (k := k) s v ▸ head hH, ?_⟩
    rcases hc with ⟨P, hP, h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨conv P, received_single.mpr ⟨P, hP, rfl⟩, h1, h2⟩
    · refine Or.inr ⟨fun Q hQ => ?_, h2⟩
      obtain ⟨P, hP, rfl⟩ := received_single.mp hQ
      exact h1 P hP
  proposes s q Q := by
    rintro ⟨P, hP, rfl⟩
    obtain ⟨h1, h2, h3⟩ := h.proposes s q P hP
    exact ⟨h1, h2, head h3⟩
  proposers s := by
    rintro ⟨q, Q⟩ ⟨P, hP, rfl⟩ ⟨q', Q'⟩ ⟨P', hP', rfl⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hP.symm.trans hP'))
    rfl

omit [OrderBot B] in
/-- A good slot of `Paper` is a good slot of G1. -/
theorem good {s : Nat} (h : r.Good s) : (ofPaper r k).Good unit s where
  arrive := h.arrive
  relay := h.relay
  proposal := by
    rintro ⟨⟨q, Q⟩, P, hP, rfl⟩ v hv
    have hrec := h.proposal q P hP v hv
    ext Q'
    constructor
    · rintro ⟨P', hP', rfl⟩
      exact ⟨q, P, hP, by rw [Option.some.inj (hP'.symm.trans hrec)]⟩
    · rintro ⟨q', P', hP', rfl⟩
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (hP.symm.trans hP'))
      exact ⟨P, hrec, rfl⟩
  majority := h.majority

omit [OrderBot B] in
theorem settled {g s : Nat} (h : r.Settled k g s) :
    ((paper V B k).sys (ofPaper r k)).Settled (k + k) g s :=
  ⟨fun i hi => good (h.1 i hi), h.2.1, by have := h.2.2; omega⟩

/-- **Safety of G1 gives safety of `Paper`.** -/
theorem safe_paper (hS : Safe V B k) (h : r.Follows k) : r.Safe k := fun g s v C hs hC =>
  let ⟨h1, h2, h3⟩ := hS (ofPaper r k) (follows h) g s v C (settled hs) hC
  ⟨h1, h2, fun s' v' C' hs' hC' => h3 s' v' C' (settled hs') hC'⟩

/-- **Progress of G1 gives progress of `Paper`.** -/
theorem live_paper (hL : Live V B k) (h : r.Follows k) : r.Live k := fun g s p P hs hl =>
  hL (ofPaper r k) (follows h) g s P.block (settled hs) ⟨p, conv P, ⟨P, hl, rfl⟩, rfl⟩

/-- **Survival in G1 gives survival in `Paper`.** -/
theorem survives_paper (hV : Survives V B k) (h : r.Follows k) : r.Survives k :=
  fun m e v s C O hsm hC => hV (ofPaper r k) (follows h) trivial m e v s C
    ⟨fun i hi => good (O.before i hi), fun i hi => good (O.after i hi), O.short, O.stayed⟩ hsm hC

/-- **The obligations of G1 give the three claims of `Paper`**, for every run that follows its
rules. -/
theorem paper_claims (hc : Counted V B) (hl : Lasting V B k) (hw : Written V B k)
    (hf : Followed V B) (h : r.Follows k) : r.Safe k ∧ r.Live k ∧ r.Survives k :=
  ⟨safe_paper (safe hc hl) h, live_paper (live hc hl hf) h, survives_paper (survives hc hw) h⟩

end Consensus.Slate.G1

end

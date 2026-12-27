module
public import ConsensusLeanTest.Layers.Slots.EpbsStep

public section

/-! # What one call of today's ePBS chain casts

A call casts at most one vote: a HEAD vote, or a vote of the payload committee. The node then notes
the slot (`voted`, `sampledSlot`), so it votes once per slot in each role. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks

variable {sp : Goldilocks.AC.ACParams} {k : Fin sp.n} {t : Time}

/-- **A HEAD vote**, cast by the node with key `k` that had the state `A` and then has `A'`. -/
structure CastsHead (sp : Goldilocks.AC.ACParams) (k : Fin sp.n) (t : Time) (A A' : State sp.n) (v : HeadVote sp.n) : Prop where
  signer : v.signer = k
  slot : v.slot = sp.slot t
  may : A.mayHead (sp.slot t) = true
  joined : AC.joined sp A t
  time : t ≤ sp.ts (sp.slot t) + sp.Δ
  new : A.voted ≠ (sp.slot t : Int)
  noted : A'.voted = (sp.slot t : Int)

/-- **A vote of the payload committee.** -/
structure CastsPtc (sp : Goldilocks.AC.ACParams) (k : Fin sp.n) (t : Time) (A A' : State sp.n) (v : PtcVote sp.n) : Prop where
  signer : v.signer = k
  slot : v.slot = sp.slot t
  may : A.mayPtc (sp.slot t) = true
  joined : AC.joined sp A t
  time : t = sp.ts (sp.slot t) + 2 * sp.Δ
  new : A.sampledSlot ≠ (sp.slot t : Int)
  noted : A'.sampledSlot = (sp.slot t : Int)

/-- What a call does to the notes about votes, and what it sends. -/
structure Casts (sp : Goldilocks.AC.ACParams) (k : Fin sp.n) (t : Time) (A : State sp.n) (R : State sp.n × List (AC.Em sp)) : Prop where
  voted : R.1.voted = A.voted ∨ R.1.voted = (sp.slot t : Int)
  sampled : R.1.sampledSlot = A.sampledSlot ∨ R.1.sampledSlot = (sp.slot t : Int)
  one : R.2.length ≤ 1
  casts : ∀ e ∈ R.2, (∃ v, e.msg = .head v ∧ CastsHead sp k t A R.1 v) ∨ ∃ v, e.msg = .ptc v ∧ CastsPtc sp k t A R.1 v
  up : R.1.voted ≠ A.voted → AC.joined sp A t

theorem receive_guards (A : State sp.n) (m : Message sp.n) : (AC.receive sp A t m).voted = A.voted ∧ (AC.receive sp A t m).sampledSlot = A.sampledSlot := by
  classical
  obtain ⟨hs, ps, os, es, pl, e, -⟩ := AC.receive_eq sp A t m
  rw [e]; exact ⟨rfl, rfl⟩

theorem optimistic_guards (A : State sp.n) (Φ : Frame sp.n) : (AC.optimistic sp A Φ t).voted = A.voted ∧ (AC.optimistic sp A Φ t).sampledSlot = A.sampledSlot ∧ (AC.optimistic sp A Φ t).heads = A.heads := by
  obtain ⟨lk, lc, qs, e, -⟩ := AC.optimistic_eq sp A Φ t
  rw [e]; exact ⟨rfl, rfl, rfl⟩

/-- A cast HEAD vote is received, and checked for an early confirmation. -/
private theorem after_guards (A : State sp.n) (Φ : Frame sp.n) (m : Message sp.n) :
    (AC.optimistic sp (AC.receive sp A t m) Φ t).voted = A.voted ∧ (AC.optimistic sp (AC.receive sp A t m) Φ t).sampledSlot = A.sampledSlot :=
  ⟨(optimistic_guards _ Φ).1.trans (receive_guards A m).1, (optimistic_guards _ Φ).2.1.trans (receive_guards A m).2⟩

theorem tryHead_casts (A : State sp.n) (Φ : Frame sp.n) : Casts sp k t A (AC.tryHead sp A Φ t k) := by
  classical
  have same : Casts sp k t A (A, []) := ⟨.inl rfl, .inl rfl, Nat.zero_le _, fun _ h => (List.not_mem_nil h).elim, fun h => (h rfl).elim⟩
  by_cases hg : ¬ AC.joined sp A t ∨ A.voted = (sp.slot t : Int) ∨ sp.ts (sp.slot t) + sp.Δ < t
  · have e : AC.tryHead sp A Φ t k = (A, []) := by
      unfold AC.tryHead
      exact ite_eq_left hg
    rw [e]; exact same
  have facts : AC.joined sp A t ∧ A.voted ≠ (sp.slot t : Int) ∧ t ≤ sp.ts (sp.slot t) + sp.Δ :=
    ⟨not_not.1 fun h => hg (.inl h), fun h => hg (.inr (.inl h)), not_lt.1 fun h => hg (.inr (.inr h))⟩
  refine AC.tryHead_ind sp (Q := fun R => Casts sp k t A R) same (fun _ _ _ _ => ⟨.inr rfl, .inl rfl, Nat.zero_le _, fun _ h => (List.not_mem_nil h).elim, fun _ => facts.1⟩) fun hm lk q b rp dh _ h1 h2 => ?_
  have g := after_guards (t := t) { A with locks := lk, voted := sp.slot t, tallies := { q with emittedHead := some b } :: A.tallies } Φ (.head b)
  refine ⟨.inr g.1, .inl g.2, le_rfl, fun e he => .inl ?_, fun _ => facts.1⟩
  obtain rfl := List.mem_singleton.1 he
  exact ⟨b, rfl, h1, h2, hm, facts.1, facts.2.2, facts.2.1, g.1⟩

theorem tick_casts (A : State sp.n) (Φ : Frame sp.n) : Casts sp k t A (AC.tick sp A Φ t k) := by
  classical
  have same : ∀ U : State sp.n, U.voted = A.voted → U.sampledSlot = A.sampledSlot → Casts sp k t A (U, []) := fun U h1 h2 => ⟨.inl h1, .inl h2, Nat.zero_le _, fun _ h => (List.not_mem_nil h).elim, fun h => (h h1).elim⟩
  have reg : ∀ U, U = A ∨ U = AC.regular sp A Φ t (sp.slot t - 1) → U.voted = A.voted ∧ U.sampledSlot = A.sampledSlot ∧ U.mayPtc = A.mayPtc := by
    rintro U (rfl | rfl)
    · exact ⟨rfl, rfl, rfl⟩
    · exact AC.regular_ind sp (Q := fun U => U.voted = A.voted ∧ U.sampledSlot = A.sampledSlot ∧ U.mayPtc = A.mayPtc) fun _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩
  unfold AC.tick
  dsimp only
  split
  · exact same A rfl rfl
  rename_i hj
  split
  · exact tryHead_casts A Φ
  split
  · rename_i ht
    have hU := reg (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) (ite_eq_or_eq ..)
    generalize (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U at hU ⊢
    obtain ⟨u1, u2, u3⟩ := hU
    split
    · rename_i hm
      refine ⟨.inl ?_, .inr rfl, le_rfl, fun e he => .inr ?_, fun _ => not_not.1 hj⟩
      · exact (receive_guards ..).1.trans u1
      · obtain rfl := List.mem_singleton.1 he
        exact ⟨_, rfl, rfl, rfl, u3 ▸ hm.1, not_not.1 hj, ht, u2 ▸ hm.2, rfl⟩
    · exact same U u1 u2
  · exact same A rfl rfl

/-- **What a call casts.** -/
theorem step_casts (k : Fin sp.n) (A : State sp.n) (Φ : Frame sp.n) (t : Time) (c : (epbsAC sp).Call) : Casts sp k t A ((epbsAC sp).step k A Φ t c) := by
  classical
  have weaken : ∀ {A₁ : State sp.n} {R}, A₁.voted = A.voted → A₁.sampledSlot = A.sampledSlot → A₁.mayHead = A.mayHead → A₁.mayPtc = A.mayPtc → A₁.restartTime = A.restartTime → Casts sp k t A₁ R → Casts sp k t A R := by
    intro A₁ R h1 h2 h3 h4 h5 h
    refine ⟨h1 ▸ h.voted, h2 ▸ h.sampled, h.one, fun e he => (h.casts e he).imp (fun ⟨v, e1, h⟩ => ⟨v, e1, ?_⟩) fun ⟨v, e1, h⟩ => ⟨v, e1, ?_⟩, fun hn => ?_⟩
    · have := h.up fun e => hn (e.trans h1)
      unfold AC.joined at this ⊢; rwa [← h5]
    · exact ⟨h.signer, h.slot, h3 ▸ h.may, by unfold AC.joined; rw [← h5]; exact h.joined, h.time, h1 ▸ h.new, h.noted⟩
    · exact ⟨h.signer, h.slot, h4 ▸ h.may, by unfold AC.joined; rw [← h5]; exact h.joined, h.time, h2 ▸ h.new, h.noted⟩
  have voting : ∀ A₁ : State sp.n, A₁.voted = A.voted → A₁.sampledSlot = A.sampledSlot → A₁.mayHead = A.mayHead → A₁.mayPtc = A.mayPtc → A₁.restartTime = A.restartTime → ∀ Φ, Casts sp k t A (AC.tryHead sp (AC.optimistic sp A₁ Φ t) Φ t k) := by
    intro A₁ h1 h2 h3 h4 h5 Φ
    refine weaken ?_ ?_ ?_ ?_ ?_ (tryHead_casts (AC.optimistic sp A₁ Φ t) Φ)
    · exact (optimistic_guards A₁ Φ).1.trans h1
    · exact (optimistic_guards A₁ Φ).2.1.trans h2
    · exact (OwnVotes.optimistic (k := k) (t := t) (A := A₁) Φ).may.1.trans h3
    · exact (OwnVotes.optimistic (k := k) (t := t) (A := A₁) Φ).may.2.trans h4
    · exact (OwnVotes.optimistic (k := k) (t := t) (A := A₁) Φ).since.trans h5
  have quiet : ∀ U : State sp.n, U.voted = A.voted → U.sampledSlot = A.sampledSlot → Casts sp k t A (U, []) := fun U h1 h2 => ⟨.inl h1, .inl h2, Nat.zero_le _, fun _ h => (List.not_mem_nil h).elim, fun h => (h h1).elim⟩
  cases c with
  | tick =>
    change Casts sp k t A (AC.tick sp (eraseState A) (eraseFrame Φ) t k)
    exact weaken (A₁ := eraseState A) rfl rfl rfl rfl rfl (tick_casts (eraseState A) (eraseFrame Φ))
  | proposal =>
    obtain ⟨qs, e, -⟩ := AC.proposal_eq sp (A := eraseState A) (Φ := eraseFrame Φ) (t := t)
    change Casts sp k t A ((AC.proposal sp (eraseState A) (eraseFrame Φ) t).1, [])
    rw [e]; exact quiet _ rfl rfl
  | toFG | restart => exact quiet _ rfl rfl
  | message m =>
    have g := receive_guards (t := t) (eraseState A) m
    obtain ⟨hs, ps, os, es, pl, e, -⟩ := AC.receive_eq sp (eraseState A) t m
    refine voting (AC.receive sp (eraseState A) t m) g.1 g.2 ?_ ?_ ?_ _ <;> rw [e] <;> rfl
  | block B =>
    refine voting (taking A t (.block B)) ?_ ?_ ?_ ?_ ?_ _ <;> (unfold taking; dsimp only; split <;> rfl)

end Consensus.Layers.Slots.EpbsRun
end

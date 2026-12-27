module
public import ConsensusLeanTest.Layers.Slots.EpbsPath
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields

public section

/-! # What one call of today's ePBS chain adds to the state of a node

A call first takes what it brings: a message or a block (`taking`). Beside this it only adds the
node's own vote. All that it adds bears the time of the call (`step_kept`). -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks

variable {sp : Goldilocks.AC.ACParams}

/-- What `A'` has beside `A` are own votes of the node with key `k` at time `t`. -/
structure OwnVotes (sp : Goldilocks.AC.ACParams) (k : Fin sp.n) (t : Time) (A A' : State sp.n) : Prop where
  heads : A.heads ⊆ A'.heads ∧ ∀ x ∈ A'.heads, x ∈ A.heads ∨ x.2 = t ∧ x.1.signer = k ∧ x.1.slot = sp.slot t
  ptc : A.ptc ⊆ A'.ptc ∧ ∀ x ∈ A'.ptc, x ∈ A.ptc ∨ x.2 = t ∧ x.1.signer = k ∧ x.1.slot = sp.slot t
  blocks : A'.blocks = A.blocks
  envelopes : A'.envelopes = A.envelopes
  observations : A'.observations = A.observations
  declarations : A'.declarations = A.declarations
  receipts : A'.proposalReceipts = A.proposalReceipts
  since : A'.restartTime = A.restartTime
  may : A'.mayHead = A.mayHead ∧ A'.mayPtc = A.mayPtc

namespace OwnVotes

variable {k : Fin sp.n} {t : Time} {A A' A'' : State sp.n}

theorem refl : OwnVotes sp k t A A := ⟨⟨fun _ h => h, fun _ => .inl⟩, ⟨fun _ h => h, fun _ => .inl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- All that `OwnVotes` speaks of. -/
@[expose] def read {n : Nat} (A : State n) := (A.heads, A.ptc, A.blocks, A.envelopes, A.observations, A.declarations, A.proposalReceipts, A.restartTime, A.mayHead, A.mayPtc)

theorem same (h : read A' = read A) : OwnVotes sp k t A A' := by
  simp only [read, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨by rw [h1]; exact ⟨fun _ h => h, fun _ => .inl⟩, by rw [h2]; exact ⟨fun _ h => h, fun _ => .inl⟩, h3, h4, h5, h6, h7, h8, h9, h10⟩

theorem trans (h : OwnVotes sp k t A A') (h' : OwnVotes sp k t A' A'') : OwnVotes sp k t A A'' :=
  ⟨⟨fun _ hx => h'.heads.1 (h.heads.1 hx), fun x hx => (h'.heads.2 x hx).elim (h.heads.2 x) .inr⟩, ⟨fun _ hx => h'.ptc.1 (h.ptc.1 hx), fun x hx => (h'.ptc.2 x hx).elim (h.ptc.2 x) .inr⟩,
    h'.blocks.trans h.blocks, h'.envelopes.trans h.envelopes, h'.observations.trans h.observations, h'.declarations.trans h.declarations, h'.receipts.trans h.receipts, h'.since.trans h.since,
    h'.may.1.trans h.may.1, h'.may.2.trans h.may.2⟩

theorem optimistic (Φ : Frame sp.n) : OwnVotes sp k t A (AC.optimistic sp A Φ t) := by
  obtain ⟨lk, lc, qs, e, -⟩ := AC.optimistic_eq sp A Φ t
  rw [e]; exact same rfl

theorem regular (Φ : Frame sp.n) (s : Nat) : OwnVotes sp k t A (AC.regular sp A Φ t s) := AC.regular_ind sp fun _ _ _ _ _ _ => same rfl

theorem own {m : Message sp.n} (hm : (∃ v, m = .head v ∧ v.signer = k ∧ v.slot = sp.slot t) ∨ ∃ v, m = .ptc v ∧ v.signer = k ∧ v.slot = sp.slot t) : OwnVotes sp k t A (AC.receive sp A t m) := by
  classical
  rcases hm with ⟨v, rfl, h1, h2⟩ | ⟨v, rfl, h1, h2⟩
  · refine ⟨⟨(AC.receive_sub sp A t _).1, fun x hx => (AC.receive_heads sp hx).imp_right fun ⟨h3, h4, _⟩ => ?_⟩, ⟨fun _ h => h, fun _ => .inl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    cases h3
    exact ⟨h4, h1, h2⟩
  · refine ⟨⟨fun _ h => h, fun _ => .inl⟩, ⟨(AC.receive_sub sp A t _).2.1, fun x hx => ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨hs, ps, os, es, pl, e, -, h3, -⟩ := AC.receive_eq sp A t (.ptc v)
    rw [e] at hx
    refine (List.mem_append.1 hx).symm.imp_right fun hx => ?_
    obtain ⟨h4, h5, -⟩ := h3 x hx
    cases h4
    exact ⟨h5, h1, h2⟩

theorem tryHead (Φ : Frame sp.n) : OwnVotes sp k t A (AC.tryHead sp A Φ t k).1 :=
  AC.tryHead_ind sp (Q := fun r => OwnVotes sp k t A r.1) refl (fun _ _ _ _ => same rfl) fun _ _ _ b _ _ _ h1 h2 => by
    refine .trans ?_ ((own (.inl ⟨b, rfl, h1, h2⟩)).trans (optimistic Φ))
    exact same rfl

theorem tick (Φ : Frame sp.n) : OwnVotes sp k t A (AC.tick sp A Φ t k).1 := by
  have reg : ∀ U, U = A ∨ U = AC.regular sp A Φ t (sp.slot t - 1) → OwnVotes sp k t A U := by
    rintro U (rfl | rfl)
    exacts [refl, regular Φ _]
  exact AC.tick_ind sp (Q := fun r => OwnVotes sp k t A r.1) refl (fun _ => tryHead Φ) (fun _ U hU => reg U hU) fun _ U hU _ _ v _ _ _ _ hv =>
    (reg U hU).trans ((same rfl).trans ((own (.inr ⟨v, rfl, hv.1, hv.2⟩)).trans (same rfl)))

end OwnVotes

/-- No block carries payment evidence, so today's node reads each block as it is. -/
@[expose] def Plain {n : Nat} (A : State n) : Prop := ∀ x ∈ A.blocks, eraseBlock x.1 = x.1

theorem eraseState_eq {n : Nat} {A : State n} (h : Plain A) : eraseState A = A := by
  unfold eraseState
  have : A.blocks.map (Prod.map eraseBlock id) = A.blocks.map id := List.map_congr_left fun x hx => Prod.ext (h x hx) rfl
  rw [this, List.map_id]

theorem eraseFrame_eq {n : Nat} {Φ : Frame n} (h : ∀ B ∈ Φ.tree, eraseBlock B = B) (hF : Φ.F ∈ Φ.tree) (hv : Φ.viableHeads ⊆ Φ.tree) : eraseFrame Φ = Φ := by
  have key : ∀ S ⊆ Φ.tree, eraseBlock '' S = S := fun S hS => Set.ext fun B => ⟨by rintro ⟨C, hC, rfl⟩; rw [h C (hS hC)]; exact hC, fun hB => ⟨B, hB, h B (hS hB)⟩⟩
  unfold eraseFrame
  rw [key _ subset_rfl, key _ hv, h _ hF]

/-- **A call adds only the node's own vote** to what it takes. -/
theorem step_votes (k : Fin sp.n) {A : State sp.n} (Φ : Frame sp.n) (t : Time) (c : (epbsAC sp).Call) (hc : c ≠ .restart) : OwnVotes sp k t (taking A t c) ((epbsAC sp).step k A Φ t c).1 := by
  cases c with
  | tick => exact .tick _
  | proposal =>
    obtain ⟨qs, e, -⟩ := AC.proposal_eq sp (A := eraseState A) (Φ := eraseFrame Φ) (t := t)
    change OwnVotes sp k t (eraseState A) (AC.proposal sp (eraseState A) (eraseFrame Φ) t).1
    rw [e]; exact .same rfl
  | toFG => exact .refl
  | restart => exact absurd rfl hc
  | message m => exact (OwnVotes.optimistic _).trans (.tryHead _)
  | block B => exact (OwnVotes.optimistic _).trans (.tryHead _)

end Consensus.Layers.Slots.EpbsRun
end

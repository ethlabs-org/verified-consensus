module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields

/-! # What the AC emits, and the voting permissions it keeps

Every AC call keeps the node's HEAD and PTC permissions (`mayHead`, `mayPtc`), and emits only
HEAD or PTC ballots of the clock's slot that its permissions allow (`step_emits`). -/

public section

namespace Consensus.EpbsGoldilocks.Family

open Goldilocks.AC (ACParams)

variable {sp : ACParams}

/-- The permissions of an AC state. -/
def SameMay (A U : State sp.n) : Prop := U.mayHead = A.mayHead ∧ U.mayPtc = A.mayPtc

theorem sameMay_iff {A U : State sp.n} :
    SameMay A U ↔ U.mayHead = A.mayHead ∧ U.mayPtc = A.mayPtc := Iff.rfl

theorem SameMay.trans {A B U : State sp.n} (h1 : SameMay A B) (h2 : SameMay B U) :
    SameMay A U := ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem SameMay.refl (A : State sp.n) : SameMay A A := ⟨rfl, rfl⟩

theorem receive_sameMay (A : State sp.n) (t : Time) (m : Message sp.n) :
    SameMay A (AC.receive sp A t m) := by
  cases m <;> simp only [AC.receive] <;> (try split) <;> exact ⟨rfl, rfl⟩

theorem optimistic_sameMay (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    SameMay A (AC.optimistic sp A Φ t) := by
  obtain ⟨_, _, _, h, -⟩ := AC.optimistic_eq sp A Φ t
  rw [h]
  exact ⟨rfl, rfl⟩

/-- The outcome `x` of a call on `A` keeps the permissions of `A` and emits only HEAD or PTC ballots
of the clock's slot that they allow. -/
private def EmitsAllowed (A : State sp.n) (t : Time) (x : State sp.n × List (AC.Em sp)) : Prop :=
  SameMay A x.1 ∧ ∀ e ∈ x.2,
    (∃ a, e.msg = .head a ∧ a.slot = sp.slot t ∧ A.mayHead a.slot = true) ∨
    (∃ b, e.msg = .ptc b ∧ b.slot = sp.slot t ∧ A.mayPtc b.slot = true)

private theorem EmitsAllowed.quiet {A U : State sp.n} (h : SameMay A U) (t : Time) :
    EmitsAllowed A t (U, []) := ⟨h, List.forall_mem_nil _⟩

private theorem EmitsAllowed.of {A U : State sp.n} {t : Time} {x : State sp.n × List (AC.Em sp)}
    (h : SameMay A U) (hx : EmitsAllowed U t x) : EmitsAllowed A t x := by
  unfold EmitsAllowed at hx
  rw [h.1, h.2] at hx
  exact ⟨h.trans hx.1, hx.2⟩

private theorem tryHead_allowed (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    EmitsAllowed A t (AC.tryHead sp A Φ t k) :=
  AC.tryHead_ind sp (.quiet (.refl A) t) (fun _ _ _ _ => .quiet ⟨rfl, rfl⟩ t)
    fun hm _ _ b _ _ _ _ hs => ⟨⟨(optimistic_sameMay _ _ _).1.trans (receive_sameMay _ _ _).1,
      (optimistic_sameMay _ _ _).2.trans (receive_sameMay _ _ _).2⟩,
      List.forall_mem_singleton.mpr (.inl ⟨b, rfl, hs, hs ▸ hm⟩)⟩

private theorem tick_allowed (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    EmitsAllowed A t (AC.tick sp A Φ t k) := by
  have hU (U : State sp.n) (h : U = A ∨ U = AC.regular sp A Φ t (sp.slot t - 1)) :
      SameMay A U := by
    rcases h with rfl | rfl
    exacts [.refl _, AC.regular_ind sp fun _ _ _ _ _ _ => ⟨rfl, rfl⟩]
  refine AC.tick_ind sp (.quiet (.refl A) t) (fun _ => tryHead_allowed A Φ t k)
    (fun _ U h => .quiet (hU U h) t) fun _ U h hm _ v _ _ _ _ hv => .of (hU U h)
      ⟨SameMay.trans ⟨rfl, rfl⟩ (receive_sameMay _ t (.ptc v)),
        List.forall_mem_singleton.mpr (.inr ⟨v, rfl, hv.2, hv.2 ▸ hm⟩)⟩

/-- **Every AC call but a restart** keeps the permissions and emits only HEAD or PTC ballots of
the clock's slot that the permissions allow. -/
theorem step_emits (A : State sp.n) (Ψ : Frame sp.n) (t : Time) (self : Fin sp.n)
    (c : (epbsAC sp).Call) (hc : c ≠ .restart) :
    SameMay A ((epbsAC sp).step self A Ψ t c).1 ∧ ∀ e ∈ ((epbsAC sp).step self A Ψ t c).2,
      (∃ a, e.msg = .head a ∧ a.slot = sp.slot t ∧ A.mayHead a.slot = true) ∨
      (∃ b, e.msg = .ptc b ∧ b.slot = sp.slot t ∧ A.mayPtc b.slot = true) := by
  have hE : SameMay A (eraseState A) := ⟨rfl, rfl⟩
  have head (U : State sp.n) (hU : SameMay A U) : EmitsAllowed A t
      (AC.tryHead sp (AC.optimistic sp U (eraseFrame Ψ) t) (eraseFrame Ψ) t self) :=
    .of (hU.trans (optimistic_sameMay ..)) (tryHead_allowed ..)
  cases c with
  | tick => exact tick_allowed (eraseState A) (eraseFrame Ψ) t self
  | proposal =>
    obtain ⟨_, h, -⟩ := AC.proposal_eq sp (A := eraseState A) (Φ := eraseFrame Ψ) (t := t)
    exact EmitsAllowed.quiet (show SameMay A (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1 by
      rw [h]; exact ⟨rfl, rfl⟩) t
  | toFG => exact EmitsAllowed.quiet hE t
  | restart => exact absurd rfl hc
  | message m => exact head _ (hE.trans (receive_sameMay _ _ _))
  | block B => exact head _ (by split <;> exact ⟨rfl, rfl⟩)

end Consensus.EpbsGoldilocks.Family

end

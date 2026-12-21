module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.State
import Mathlib.Data.List.Induction

public section

/-! # The honest signers of old certificates

For any quorum rule. A certificate that a chain holds was tested when one of its blocks was
accepted. If the validators faulty at that acceptance did not pass the test, one signer was honest
then, and so was honest when it signed. Later faults do not matter: with a changing validator set,
validators who turned faulty since can be a quorum of an old table.

`Hon c v` is the caller's: "`v` was honest when the last block of `c` was accepted". Each theorem
gives a prefix of the chain and an attestation that this prefix holds, by a signer honest at the
prefix's acceptance:

* `left_row`: at each height the chain has left, for the entry of that height;
* `justified_row`: a target vote for the justified block;
* `finalized_row`: a finality pair for the finalized block. -/

namespace Consensus.Goldilocks.FG

variable {n : Nat}

/-! ## What the counted signers signed -/

/-- Every counted signer has its attestation in the list `A`. -/
private structure Counted (A : List (Att n)) (σ : ChainState n) : Prop where
  prog : ∀ v ∈ σ.prog, ∃ a ∈ A, a.val = v ∧ a.h = σ.h ∧ a.T = σ.Th
  target : ∀ v ∈ σ.target, ∃ a ∈ A, a.val = v ∧ a.h = σ.h ∧ a.T = σ.Th ∧ a.timeout = false
  pending : σ.pending.length ≤ 1
  fin : ∀ p ∈ σ.pending, ∀ v ∈ σ.fin p.1, ∃ a ∈ A, a.val = v ∧ a.fin = some p

private theorem Counted.mono {A A' : List (Att n)} {σ : ChainState n} (h : Counted A σ)
    (hA : A ⊆ A') : Counted A' σ where
  prog v hv := (h.prog v hv).imp fun _ h => ⟨hA h.1, h.2⟩
  target v hv := (h.target v hv).imp fun _ h => ⟨hA h.1, h.2⟩
  pending := h.pending
  fin p hp v hv := (h.fin p hp v hv).imp fun _ h => ⟨hA h.1, h.2⟩

private theorem eq_of_mem_of_length_le_one {α : Type} {l : List α} (h : l.length ≤ 1) {p q : α}
    (hp : p ∈ l) (hq : q ∈ l) : p = q := by
  match l, h with
  | [x], _ => simp_all

/-- The fields that counting does not change. -/
private def Same (σ τ : ChainState n) : Prop :=
  τ.h = σ.h ∧ τ.Th = σ.Th ∧ τ.J = σ.J ∧ τ.hj = σ.hj ∧ τ.F = σ.F ∧ τ.hF = σ.hF ∧
    τ.chain = σ.chain

private theorem Counted.processAtt {A : List (Att n)} {σ : ChainState n} (h : Counted A σ)
    {a : Att n} (ha : a ∈ A) : Counted A (σ.processAtt a) ∧ Same σ (σ.processAtt a) := by
  have prog (he : a.h = σ.h ∧ a.T = σ.Th) :
      ∀ v ∈ insert a.val σ.prog, ∃ a ∈ A, a.val = v ∧ a.h = σ.h ∧ a.T = σ.Th := fun v hv => by
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact ⟨a, ha, rfl, he⟩
    · exact h.prog v hv
  have target (he : a.h = σ.h ∧ a.T = σ.Th) (ht : ¬ a.timeout = true) :
      ∀ v ∈ insert a.val σ.target,
        ∃ a ∈ A, a.val = v ∧ a.h = σ.h ∧ a.T = σ.Th ∧ a.timeout = false := fun v hv => by
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact ⟨a, ha, rfl, he.1, he.2, by simpa using ht⟩
    · exact h.target v hv
  have fin (q : Nat × Nat) (hf : a.fin = some q) (hq : q ∈ σ.pending) :
      ∀ p ∈ σ.pending, ∀ v ∈ Function.update σ.fin q.1 (insert a.val (σ.fin q.1)) p.1,
        ∃ a ∈ A, a.val = v ∧ a.fin = some p := fun p hp v hv => by
    obtain rfl := eq_of_mem_of_length_le_one h.pending hp hq
    rw [Function.update_self] at hv
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact ⟨a, ha, rfl, hf⟩
    · exact h.fin p hp v hv
  unfold ChainState.processAtt
  cases hf : a.fin <;> dsimp only <;> split_ifs <;>
    refine ⟨⟨?_, ?_, h.pending, ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
    first
    | exact h.prog | exact h.target | exact h.fin | exact prog ‹_› | exact target ‹_› ‹_›
    | exact fin _ hf ‹_›

private theorem Counted.foldl {A : List (Att n)} (as : List (Att n)) (has : as ⊆ A) :
    ∀ {σ : ChainState n}, Counted A σ →
      Counted A (as.foldl ChainState.processAtt σ) ∧
        Same σ (as.foldl ChainState.processAtt σ) := by
  induction as with
  | nil => exact fun h => ⟨h, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons a as ih =>
    intro σ h
    obtain ⟨h₁, s₁⟩ := h.processAtt (has List.mem_cons_self)
    obtain ⟨h₂, s₂⟩ := ih (fun _ h => has (List.mem_cons_of_mem _ h)) h₁
    unfold Same at *
    exact ⟨h₂, by simp only [List.foldl_cons, s₁, s₂, and_self]⟩

/-! ## The height events -/

private theorem bestFinal_mem (Q : Finset (Fin n) → Prop) [DecidablePred Q] (σ : ChainState n)
    {p : Nat × Nat} (h : QuorumStep.bestFinal Q σ = some p) : p ∈ σ.pending ∧ Q (σ.fin p.1) := by
  suffices key : ∀ (l : List (Nat × Nat)) (o : Option (Nat × Nat)),
      (∀ q, o = some q → q ∈ σ.pending ∧ Q (σ.fin q.1)) → l ⊆ σ.pending →
      ∀ q, l.foldl (fun acc p => if Q (σ.fin p.1) then
        match acc with
        | none => some p
        | some r => if r.1 < p.1 then some p else some r
        else acc) o = some q → q ∈ σ.pending ∧ Q (σ.fin q.1) from
    key σ.pending none (by simp) (List.Subset.refl _) p h
  intro l
  induction l with
  | nil => exact fun o ho _ q hq => ho q hq
  | cons x l ih =>
    intro o ho hl q hq
    refine ih _ (fun r hr => ?_) (fun _ h => hl (List.mem_cons_of_mem _ h)) q hq
    have hx := hl List.mem_cons_self
    dsimp only at hr
    split_ifs at hr with hQ
    · cases o with
      | none => cases hr; exact ⟨hx, hQ⟩
      | some r' =>
        dsimp only at hr
        split_ifs at hr
        · cases hr; exact ⟨hx, hQ⟩
        · exact ho r hr
    · exact ho r hr

/-- What a new certificate of a block rests on: a set that passes the test, each of whose members
has an attestation with the property `P`. -/
private def Cert (Q : Finset (Fin n) → Prop) (A : List (Att n)) (P : Att n → Prop) : Prop :=
  ∃ S, Q S ∧ ∀ v ∈ S, ∃ a ∈ A, a.val = v ∧ P a

private theorem Counted.finalizePrune {A : List (Att n)} {σ : ChainState n} (h : Counted A σ)
    (Q : Finset (Fin n) → Prop) [DecidablePred Q] : let τ := QuorumStep.finalizePrune Q σ
    Counted A τ ∧ (τ.h = σ.h ∧ τ.Th = σ.Th ∧ τ.J = σ.J ∧ τ.hj = σ.hj ∧ τ.chain = σ.chain) ∧
      ((τ.hF = σ.hF ∧ τ.F = σ.F) ∨ Cert Q A fun a => a.fin = some (τ.hF, τ.F)) := by
  unfold QuorumStep.finalizePrune
  cases hb : QuorumStep.bestFinal Q σ with
  | none =>
    exact ⟨⟨h.prog, h.target, (List.length_filter_le _ _).trans h.pending,
      fun p hp => h.fin p (List.mem_filter.1 hp).1⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩
  | some p =>
    obtain ⟨hp, hQ⟩ := bestFinal_mem Q σ hb
    exact ⟨⟨h.prog, h.target, (List.length_filter_le _ _).trans h.pending,
      fun p hp => h.fin p (List.mem_filter.1 hp).1⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩,
      .inr ⟨_, hQ, h.fin p hp⟩⟩

private theorem Counted.heightEvents {A : List (Att n)} {σ : ChainState n} (h : Counted A σ)
    (Q : Finset (Fin n) → Prop) [DecidablePred Q] (δ : Nat) :
    let τ := QuorumStep.heightEvents Q δ σ
    Counted A τ ∧ τ.chain = σ.chain ∧
      (τ.h = σ.h ∨ τ.h = σ.h + 1 ∧ Cert Q A fun a => a.h = σ.h ∧ a.T = σ.Th) ∧
      ((τ.hj = σ.hj ∧ τ.J = σ.J) ∨
        Cert Q A fun a => a.h = τ.hj ∧ a.T = τ.J ∧ a.timeout = false) ∧
      ((τ.hF = σ.hF ∧ τ.F = σ.F) ∨ Cert Q A fun a => a.fin = some (τ.hF, τ.F)) := by
  obtain ⟨h', ⟨e₁, e₂, e₃, e₄, e₅⟩, hF⟩ := h.finalizePrune Q
  unfold QuorumStep.heightEvents
  dsimp only
  split_ifs with hj ht
  · refine ⟨⟨by simp [ChainState.advance], by simp [ChainState.advance], ?_, ?_⟩, e₅,
      .inr ⟨congrArg (· + 1) e₁, _, hj.1, fun v hv => ?_⟩, .inr ⟨_, hj.1, h'.target⟩, hF⟩
    · simp [ChainState.advance, FGParams.KW]
    · intro p hp v hv
      simp only [ChainState.advance, FGParams.KW, List.length_append, List.length_singleton,
        Nat.add_sub_cancel, List.drop_left', List.mem_singleton] at hp hv
      subst hp
      simp at hv
    · obtain ⟨a, ha, h₁, h₂, h₃, -⟩ := h'.target v hv
      exact ⟨a, ha, h₁, h₂.trans e₁, h₃.trans e₂⟩
  · refine ⟨⟨by simp [ChainState.advance], by simp [ChainState.advance], h'.pending, h'.fin⟩, e₅,
      .inr ⟨congrArg (· + 1) e₁, _, ht.1, fun v hv => ?_⟩, .inl ⟨e₄, e₃⟩, hF⟩
    obtain ⟨a, ha, h₁, h₂, h₃⟩ := h'.prog v hv
    exact ⟨a, ha, h₁, h₂.trans e₁, h₃.trans e₂⟩
  · exact ⟨h', e₅, .inl e₁, .inl ⟨e₄, e₃⟩, hF⟩

/-! ## The honest signers -/

variable {gp : FGParams}

/-- At each acceptance on the chain `C`, a set that passes the test has a signer who was honest. -/
def PassHonest (gp : FGParams) (Hon : List (FGBlock gp.n) → Fin gp.n → Prop)
    (C : List (FGBlock gp.n)) : Prop :=
  ∀ c B S, c ++ [B] <+: C → gp.quorum.On c S → ∃ v ∈ S, Hon (c ++ [B]) v

/-- A prefix `c ++ [B]` of `C` holds an attestation with the property `P c`, by a signer who was
honest when `B` was accepted. -/
def HonestAtt (gp : FGParams) (Hon : List (FGBlock gp.n) → Fin gp.n → Prop)
    (C : List (FGBlock gp.n)) (P : List (FGBlock gp.n) → Att gp.n → Prop) : Prop :=
  ∃ c B, c ++ [B] <+: C ∧ ∃ a ∈ gp.chainAtts (c ++ [B]), Hon (c ++ [B]) a.val ∧ P c a

private theorem HonestAtt.mono {Hon : List (FGBlock gp.n) → Fin gp.n → Prop}
    {C D : List (FGBlock gp.n)} {P : List (FGBlock gp.n) → Att gp.n → Prop}
    (h : HonestAtt gp Hon C P) (hCD : C <+: D) : HonestAtt gp Hon D P := by
  obtain ⟨c, B, hc, h⟩ := h
  exact ⟨c, B, hc.trans hCD, h⟩

private theorem honest_rows {Hon : List (FGBlock gp.n) → Fin gp.n → Prop}
    {C : List (FGBlock gp.n)} : ∀ {σ : ChainState gp.n}, gp.chainState C = some σ →
    PassHonest gp Hon C → σ.chain = C ∧ Counted (gp.chainAtts C) σ ∧
      (∀ j, 1 ≤ j → j < σ.h → HonestAtt gp Hon C fun c a =>
        ∃ τ, gp.chainState c = some τ ∧ τ.h = j ∧ a.h = j ∧ a.T = τ.Th) ∧
      (1 ≤ σ.hj → HonestAtt gp Hon C fun _ a => a.h = σ.hj ∧ a.T = σ.J ∧ a.timeout = false) ∧
      (1 ≤ σ.hF → HonestAtt gp Hon C fun _ a => a.fin = some (σ.hF, σ.F)) := by
  induction C using List.reverseRecOn with
  | nil =>
    intro σ hσ _
    obtain rfl : ChainState.init gp = σ := Option.some.inj hσ
    refine ⟨rfl, ⟨?_, ?_, ?_, ?_⟩, fun j h₁ h₂ => ?_, fun h => ?_, fun h => ?_⟩ <;>
      simp only [ChainState.init] at * <;> first | omega | simp
  | append_singleton C B ih =>
    intro σ' hσ' hq
    obtain ⟨σ, hσ, ht⟩ : ∃ σ, gp.chainState C = some σ ∧ gp.stateTransition σ B = some σ' := by
      simpa [FGParams.chainState, Option.bind_eq_some_iff] using hσ'
    have hpre : C <+: C ++ [B] := List.prefix_append _ _
    obtain ⟨hc, hcnt, hleft, hjust, hfin⟩ := ih hσ fun c E S h => hq c E S (h.trans hpre)
    unfold FGParams.stateTransition at ht
    split_ifs at ht with hv
    obtain rfl := Option.some.inj ht
    have hA : gp.chainAtts (C ++ [B]) = gp.chainAtts C ++ B.atts := by simp [FGParams.chainAtts]
    have h₀ : Counted (gp.chainAtts (C ++ [B])) { σ with s := B.slot } := by
      have := hcnt.mono (A' := gp.chainAtts (C ++ [B])) (by simp [hA])
      exact ⟨this.prog, this.target, this.pending, this.fin⟩
    obtain ⟨h₁, s₁, s₂, s₃, s₄, s₅, s₆, s₇⟩ := h₀.foldl B.atts (by simp [hA])
    obtain ⟨h₂, e₀, eh, ej, ef⟩ := Counted.heightEvents (σ :=
      { B.atts.foldl ChainState.processAtt { σ with s := B.slot } with
        L := B.root, chain := σ.chain ++ [B] })
      ⟨h₁.prog, h₁.target, h₁.pending, h₁.fin⟩ (gp.quorum.On σ.chain) gp.δt
    -- a certificate of `B` has a signer honest at the acceptance of `B`
    have new : ∀ {P : Att gp.n → Prop} {R : List (FGBlock gp.n) → Att gp.n → Prop},
        Cert (gp.quorum.On σ.chain) (gp.chainAtts (C ++ [B])) P → (∀ a, P a → R C a) →
        HonestAtt gp Hon (C ++ [B]) R := by
      rintro P R ⟨S, hQ, hS⟩ hR
      obtain ⟨v, hvS, hvH⟩ := hq C B S (List.prefix_refl _) (hc ▸ hQ)
      obtain ⟨a, ha, rfl, hP⟩ := hS v hvS
      exact ⟨C, B, List.prefix_refl _, a, ha, hvH, hR a hP⟩
    refine ⟨e₀.trans (congrArg (· ++ [B]) hc), h₂, fun j hj hlt => ?_, fun h => ?_, fun h => ?_⟩
    · rcases eh with eh | ⟨eh, cert⟩
      · exact (hleft j hj ((eh.trans s₁) ▸ hlt)).mono hpre
      · rcases Nat.lt_succ_iff_lt_or_eq.1 ((eh.trans (congrArg (· + 1) s₁)) ▸ hlt) with hlt | rfl
        · exact (hleft j hj hlt).mono hpre
        · exact new cert fun a ha => ⟨σ, hσ, rfl, ha.1.trans s₁, ha.2.trans s₂⟩
    · rcases ej with ⟨ej, eJ⟩ | cert
      · have e₁ := ej.trans s₄
        have e₂ := eJ.trans s₃
        obtain ⟨c, E, hE, a, ha, hH, a₁, a₂, a₃⟩ := hjust (h.trans_eq e₁)
        exact ⟨c, E, hE.trans hpre, a, ha, hH, a₁.trans e₁.symm, a₂.trans e₂.symm, a₃⟩
      · exact new cert fun a ha => ha
    · rcases ef with ⟨ef, eF⟩ | cert
      · have e₁ := ef.trans s₆
        have e₂ := eF.trans s₅
        obtain ⟨c, E, hE, a, ha, hH, ha'⟩ := hfin (h.trans_eq e₁)
        exact ⟨c, E, hE.trans hpre, a, ha, hH,
          ha'.trans (congrArg some (Prod.ext e₁.symm e₂.symm))⟩
      · exact new cert fun a ha => ha

variable {Hon : List (FGBlock gp.n) → Fin gp.n → Prop} {C : List (FGBlock gp.n)}
  {σ : ChainState gp.n}

/-- **The honest signer of a crossing.** Every height that the chain has left has a height pair for
its entry, by a signer honest at the acceptance of a prefix that holds it. The parent of that
prefix is at this height. -/
theorem left_row (h : gp.chainState C = some σ) (hq : PassHonest gp Hon C) {j : Nat} (h₁ : 1 ≤ j)
    (h₂ : j < σ.h) : HonestAtt gp Hon C fun c a =>
      ∃ τ, gp.chainState c = some τ ∧ τ.h = j ∧ a.h = j ∧ a.T = τ.Th :=
  (honest_rows h hq).2.2.1 j h₁ h₂

/-- **The honest signer of a justification**: a target vote for the justified block. -/
theorem justified_row (h : gp.chainState C = some σ) (hq : PassHonest gp Hon C) (hj : 1 ≤ σ.hj) :
    HonestAtt gp Hon C fun _ a => a.h = σ.hj ∧ a.T = σ.J ∧ a.timeout = false :=
  (honest_rows h hq).2.2.2.1 hj

/-- **The honest signer of a finalization**: a finality pair for the finalized block. The chain may
have left the height before the finality votes were counted, so the test may use later tables than
the one that left it. -/
theorem finalized_row (h : gp.chainState C = some σ) (hq : PassHonest gp Hon C) (hF : 1 ≤ σ.hF) :
    HonestAtt gp Hon C fun _ a => a.fin = some (σ.hF, σ.F) :=
  (honest_rows h hq).2.2.2.2 hF

end Consensus.Goldilocks.FG

end

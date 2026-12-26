module
public import ConsensusLeanTest.Layers.Finality.Obligations
public import ConsensusLeanTest.Layers.Paper.Glue

public section

/-! # The obligations give the claims about finality -/

namespace Consensus.Layers.Finality

open Chain

variable {V B : Type} [Finite V] [PartialOrder B]

theorem accountable (h : ConflictShows) (hm : TwoThirdsMeet) : Accountable V B := by
  intro f hf hc
  obtain ⟨-, -, -, T, T', S, S', -, -, hS, hS', hsub⟩ := h V B f _ hf hc
  exact (hm V S S' hS hS').trans
    (Nat.mul_le_mul_left 3 (Set.ncard_le_ncard hsub (Set.toFinite _)))

/-- **The chains that show the conflict are evidence enough.** If they hold two finalized blocks
that are not on one chain, a third of the validators has committed the offence on them. -/
theorem accountable_on (h : ConflictShows) (hm : TwoThirdsMeet) {f : Record V B}
    (hf : f.Rules (twoThirds V B)) {A : Set B} (hA : ∀ b ∈ A, ∀ a ≤ b, a ∈ A) {b b' : B}
    (hb : b ∈ A) (hb' : b' ∈ A) {p p' : Nat × B} (hp : f.final b = some p)
    (hp' : f.final b' = some p') (hc : ¬ OneChain p.2 p'.2) :
    Nat.card V ≤ 3 * {v | ∃ c ∈ A, ∃ c' ∈ A, ∃ h T T', T ≠ T' ∧ (v, h, T) ∈ f.finalizing c ∧
      (v, h, T') ∈ f.leaving c'}.ncard := by
  classical
  -- the record of these chains only
  let g : Record V A :=
    { height := fun a => f.height a
      final := fun a => (f.final a).bind fun q =>
        if hq : q.2 ∈ A then some (q.1, ⟨q.2, hq⟩) else none
      leaving := fun a => {x | (x.1, x.2.1, x.2.2.1) ∈ f.leaving a}
      finalizing := fun a => {x | (x.1, x.2.1, x.2.2.1) ∈ f.finalizing a} }
  have hg : ∀ {a : A} {q : Nat × B} (hq : f.final a = some q),
      g.final a = some (q.1, ⟨q.2, hA _ a.2 _ (hf.finalize a q.1 q.2 hq).2.2.1⟩) := by
    intro a q hq
    change (f.final a).bind _ = _
    rw [hq, Option.bind_some, dite_eq_left (hA _ a.2 _ (hf.finalize a q.1 q.2 hq).2.2.1)]
  have rules : g.Rules (twoThirds V A) := by
    refine ⟨fun a b c h1 h2 => hf.tree a b c h1 h2, fun a h h1 h2 => ?_, fun a h T hT => ?_⟩
    · obtain ⟨T, h3, h4, h5⟩ := hf.leave a h h1 h2
      exact ⟨⟨T, hA _ a.2 _ h3⟩, h3, h4, h5⟩
    · cases hq : f.final a with
      | none =>
        have hT : (f.final a).bind _ = some (h, T) := hT
        rw [hq] at hT
        cases hT
      | some q =>
        obtain rfl : _ = T := congrArg Prod.snd (Option.some.inj ((hg hq).symm.trans hT))
        obtain rfl : q.1 = h := congrArg Prod.fst (Option.some.inj ((hg hq).symm.trans hT))
        exact hf.finalize a q.1 q.2 hq
  refine (accountable h hm g rules ⟨⟨b, hb⟩, ⟨b', hb'⟩, _, _, hg hp, hg hp', hc⟩).trans
    (Nat.mul_le_mul_left 3 (Set.ncard_le_ncard ?_ (Set.toFinite _)))
  rintro v ⟨c, c', h, T, T', hne, h1, h2⟩
  exact ⟨c, c.2, c', c'.2, h, T, T', fun e => hne (Subtype.ext e), h1, h2⟩

omit [Finite V] in
/-- If a lock on every block that honest validators vote for is on one chain with `C`, so is every
finalized block, as long as no set without them is enough. -/
theorem stays {f : Record V B} {enough : B → Set V → Prop} (hf : f.Rules enough) {honest : Set V}
    {locks : V → Nat → Set B} (hl : f.FromLocks locks honest)
    (hq : ∀ T S, enough T S → (S ∩ honest).Nonempty) {C : B}
    (hC : ∀ u t, ∀ X ∈ locks u t, OneChain C X) : f.StaysWith C := by
  intro b p hb
  obtain ⟨u, hu, huh⟩ := hq _ _ (hf.finalize b p.1 p.2 hb).2.2.2.1
  obtain ⟨t, ht⟩ := hl b p.1 p.2 u huh hu
  exact hC u t _ ht

theorem agrees [OrderBot B] (h : ChainWorks) (hn : Paper.NumbersCount) (hl : Paper.SlowLocks)
    (hF : Paper.SlowFair) (ho : Paper.OneProposal) (k : Nat) : Agrees V B k := by
  intro r f honest n hr hf hlock hcard m e v s C O hs hC hg
  refine stays hf hlock (fun T S hS => ?_) fun u t X hX => ?_
  swap
  · obtain ⟨hX, ht⟩ := hX
    cases t with
    | zero => exact hX.elim
    | succ t =>
      exact Paper.slowStay h hl hF (hn V) (ho V B).1 r hr m e v s C O hs hC n hg u t (by omega) X
        (Or.inr (Or.inl ⟨_, hX⟩))
  by_contra hn
  have := Set.ncard_le_ncard (s := S) (t := honestᶜ) (fun x hx hh => hn ⟨x, hx, hh⟩)
    (Set.toFinite _)
  unfold twoThirds at hS
  omega

end Consensus.Layers.Finality
end

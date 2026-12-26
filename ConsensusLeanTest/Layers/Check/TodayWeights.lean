module
public import ConsensusLeanTest.Layers.Check.Small
public import ConsensusLeanTest.Layers.Combined.TodayWeightsObligations
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card

public section

/-! # The obligations of today's Goldilocks with weights hold

Not part of the design and not measured. -/

set_option linter.style.longLine false

namespace Consensus.Layers.TodayWeights
open Chain Finality Framed ValidatorSet

/-- With weight 1 a set weighs its number. -/
theorem weight_one {V : Type} [Finite V] (A : Set V) : weight (fun _ => 1) A = A.ncard := by
  simp [weight_eq, Set.ncard_eq_toFinset_card A]

theorem noDispute : NoDispute := by
  intro V B _ _ f sets hf ho hF h
  induction h using Nat.strong_induction_on with
  | _ h ih =>
  intro i hi b b' T T' hT hT'
  by_contra hne
  obtain ⟨-, -, -, h1, h2⟩ := hf.finalize b i T hT
  obtain ⟨u, hu, hu'⟩ := ho b b' i T T' (ih i hi) h1 hT'
  have := weightsMeet V u _ _ {v | f.Offends v} (h2.2 u hu) (hT'.2 u hu') fun x hx => ⟨b, b', i, T, T', hne, hx.1, hx.2⟩
  have := hF T u hu
  omega

theorem fixedOverlap : FixedOverlap := fun _ _ _ _ u _ _ _ _ _ _ _ _ => ⟨u, rfl, rfl⟩

theorem weightOne : WeightOne := by
  intro V B _ _ _ k c one sets
  have hs : (fun (_ : Nat) => weight one) = fun (_ : Nat) (A : Set V) => A.ncard := funext fun _ => funext weight_one
  have hp : ∀ committee rank Φ dom, goldilocks (B := B) k c (fun _ => one) committee rank Φ dom = Today.goldilocks k c committee rank Φ dom := by
    intros; unfold goldilocks Today.goldilocks; dsimp only; rw [hs]
  have he : twoThirdsOfEach sets = twoThirds V B := by
    funext T S
    refine propext ⟨fun h => ?_, fun h => ⟨⟨_, rfl⟩, ?_⟩⟩
    · have := h.2 one rfl; rwa [weight_one, weight_one, Set.ncard_univ] at this
    · rintro _ rfl; rw [weight_one, weight_one, Set.ncard_univ]; exact h
  have hr : ∀ committee rank r f justified K honest,
      Runs k c (fun _ => one) sets committee rank r f justified K honest ↔ Today.Runs k c committee rank r f justified K honest := by
    intro committee rank r f justified K honest
    constructor
    · rintro ⟨a1, a2, a3, a4, a5⟩
      rw [hp] at a2 a4; rw [he] at a3 a4
      obtain ⟨_, rfl, a5⟩ := a5 ⊥ ⟨_, rfl⟩
      rw [weight_one, weight_one, Set.ncard_univ] at a5
      exact ⟨a1, a2, a3, a4, a5⟩
    · rintro ⟨a1, a2, a3, a4, a5⟩
      refine ⟨a1, by rwa [hp], by rwa [he], by rwa [hp, he], fun T _ => ⟨_, rfl, ?_⟩⟩
      rwa [weight_one, weight_one, Set.ncard_univ]
  have hf : ∀ (committee : Nat → Set V) (r : Run V B), FewOthers (fun _ => one) committee r ↔ Today.FewOthers committee r := by
    intro committee r; unfold FewOthers Today.FewOthers; simp only [one, weight_one]
  have ho : ∀ f : Record V B, (Overlap f sets ∧ FewOffend f sets) ↔ 3 * {v | f.Offends v}.ncard < Nat.card V := by
    intro f
    constructor
    · rintro ⟨-, h⟩; have := h ⊥ _ rfl; rwa [weight_one, weight_one, Set.ncard_univ] at this
    · intro h; refine ⟨fixedOverlap V B f one, ?_⟩; rintro T _ rfl; rwa [weight_one, weight_one, Set.ncard_univ]
  refine ⟨hp, hr, hf, ho, fun h committee rank r f justified K honest R => ?_⟩
  have g := h _ sets committee rank r f justified K honest ((hr ..).2 R)
  rw [hp] at g
  exact ⟨g.safe, fun x => g.survives ((hf ..).2 x), fun x => g.final ((hf ..).2 x), fun x => by
    have := g.all ((ho f).2 x)
    rwa [show FewOthers (fun _ => one) committee r = Today.FewOthers committee r from propext (hf ..)] at this⟩

/-- Two branches with two blocks each. -/
structure Branches where
  side : Bool
  top : Bool

instance : PartialOrder Branches where
  le a b := a.side = b.side ∧ (a.top = true → b.top = true)
  le_refl _ := ⟨rfl, id⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h'.2 ∘ h.2⟩
  le_antisymm a b h h' := by
    obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
    obtain ⟨h1, h2⟩ := h; obtain ⟨-, h3⟩ := h'
    dsimp only at h1 h2 h3; subst h1
    cases a2 <;> cases b2 <;> simp_all

/-- Validator `i` has all the weight on branch `i`, and finalizes the lower block there. -/
theorem overlapNeeded : OverlapNeeded := by
  classical
  let u : Bool → Bool → Nat := fun i v => if v = i then 1 else 0
  have hu : ∀ i, weight (u i) Set.univ = 1 ∧ weight (u i) {i} = 1 := by
    intro i
    constructor
    · rw [weight_eq, Set.toFinite_toFinset]; cases i <;> simp [u]
    · simp [weight_eq, u]
  let f : Record Bool Branches := {
    height := fun b => if b.top then 2 else 1
    final := fun b => if b.top then some (1, ⟨b.side, false⟩) else none
    leaving := fun b => {x | x = (b.side, 1, ⟨b.side, false⟩)}
    finalizing := fun b => {x | x = (b.side, 1, ⟨b.side, false⟩)} }
  refine ⟨Bool, Branches, inferInstance, inferInstance, f, fun T => {u T.side}, ⟨?_, ?_, ?_⟩, ?_, ?_, fun T => ⟨_, rfl, by rw [(hu _).1]; exact Nat.one_pos⟩⟩
  · rintro ⟨a, a'⟩ ⟨b, b'⟩ ⟨c, c'⟩ ⟨h1, h2⟩ ⟨h3, h4⟩
    dsimp only at *; subst h1 h3
    cases a' <;> cases b'
    · exact .inl ⟨rfl, id⟩
    · exact .inl ⟨rfl, fun h => rfl⟩
    · exact .inr ⟨rfl, fun h => rfl⟩
    · exact .inl ⟨rfl, id⟩
  · rintro ⟨a, a'⟩ h h1 h2
    cases a'
    · simp [f] at h2; omega
    obtain rfl : h = 1 := by simp [f] at h2; omega
    refine ⟨⟨a, false⟩, ⟨rfl, nofun⟩, rfl, ⟨_, rfl⟩, ?_⟩
    rintro _ rfl
    rw [show {v | (v, (1, (⟨a, false⟩ : Branches))) ∈ f.leaving ⟨a, true⟩} = {a} by ext v; simp [f], (hu a).1, (hu a).2]; omega
  · rintro ⟨a, a'⟩ h T hT
    cases a'
    · simp [f] at hT
    simp only [f, ite_true, Option.some.injEq, Prod.mk.injEq] at hT
    obtain ⟨rfl, rfl⟩ := hT
    have key : ∀ g : Branches → Set (Bool × Nat × Branches), g ⟨a, true⟩ = {x | x = (a, 1, ⟨a, false⟩)} →
        Record.Passed (twoThirdsOfEach fun T : Branches => {u T.side}) (g ⟨a, true⟩) (1, ⟨a, false⟩) := by
      intro g hg
      refine ⟨⟨_, rfl⟩, ?_⟩
      rintro _ rfl
      rw [hg, show {v | (v, (1, (⟨a, false⟩ : Branches))) ∈ {x : Bool × Nat × Branches | x = (a, 1, ⟨a, false⟩)}} = {a} by ext v; simp, (hu a).1, (hu a).2]; omega
    exact ⟨le_rfl, by simp [f], ⟨rfl, nofun⟩, key f.leaving rfl, key f.finalizing rfl⟩
  · exact ⟨⟨true, true⟩, ⟨false, true⟩, _, _, rfl, rfl, fun h => h.elim (fun h => absurd h.1 (by decide)) fun h => absurd h.1 (by decide)⟩
  · rintro v ⟨b, b', h, T, T', hne, h1, h2⟩
    simp only [f, Set.mem_ofPred_eq, Prod.mk.injEq] at h1 h2
    exact hne (h1.2.2.trans ((congrArg (fun s => (⟨s, false⟩ : Branches)) (h1.1.symm.trans h2.1)).trans h2.2.2.symm))

end Consensus.Layers.TodayWeights
end

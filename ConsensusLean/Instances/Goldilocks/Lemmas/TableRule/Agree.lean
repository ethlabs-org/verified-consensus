module
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Policy
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Certificates
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Certificates agree when each table is charged only when it is used

`f` and `g` give the faulty validators at the acceptance of each block of two chains. Each table is
charged with the faults of the blocks that it tested, and nobody is excused who was still honest at
the later of two acceptances. No fault at the end of a run occurs here: a validator that is
compromised after its tables tested their last block costs nothing. -/

namespace Consensus.Goldilocks.TableRule
open FG

variable {M : Mechanism} {gp : FGParams}

/-- What the acceptance times of two chains `C` and `D` give. `f c` is the set of validators faulty
when the last block of the prefix `c` of `C` was accepted, `g` the same for `D`. -/
structure InUse (M : Mechanism) (gp : FGParams) (C D : List (FGBlock gp.n))
    (f g : List (FGBlock gp.n) → Finset (Fin gp.n)) : Prop where
  left : ∀ c B, c ++ [B] <+: C → ∀ T ∈ M.tables gp c,
    Valset.Below (Valset.weightsOf gp.n T) (f (c ++ [B])) (1 / 3)
  right : ∀ d B, d ++ [B] <+: D → ∀ T ∈ M.tables gp d,
    Valset.Below (Valset.weightsOf gp.n T) (g (d ++ [B])) (1 / 3)
  later : ∀ c d, c <+: C → d <+: D → f c ⊆ g d ∨ g d ⊆ f c
  honest : ∀ c d, c <+: C → d <+: D → ∀ a ∈ c.flatMap (·.atts), ∀ b ∈ d.flatMap (·.atts),
    slashable a b → a.val ∈ f c ∪ g d

theorem InUse.symm {C D : List (FGBlock gp.n)} {f g} (h : InUse M gp C D f g) :
    InUse M gp D C g f where
  left := h.right
  right := h.left
  later c d hc hd := (h.later d c hd hc).symm
  honest c d hc hd a ha b hb hs := by
    have := h.honest d c hd hc b hb a ha (slashable_symm hs)
    rw [Finset.union_comm, hs.1]; exact this

/-- Quorums of one height on two chains that agree below share a signer who was honest at the later
of the two acceptances. -/
private theorem share {C D c d : List (FGBlock gp.n)} {B E : FGBlock gp.n}
    {f g : List (FGBlock gp.n) → Finset (Fin gp.n)} {j : Nat} {p r : ChainState gp.n × M.State}
    {S T : Finset (Fin gp.n)} (hM : M.HandsOver) (hu : Unforked gp.genesis C D)
    (h : InUse M gp C D f g) (pc : c ++ [B] <+: C) (pd : d ++ [E] <+: D) (hp : M.run gp c = some p)
    (hr : M.run gp d = some r) (h1 : p.1.hF < j) (h2 : j ≤ p.1.h) (h3 : r.1.hF < j) (h4 : j ≤ r.1.h)
    (hS : (M.quorum gp).On (c ++ [B]) S) (hT : (M.quorum gp).On (d ++ [E]) T)
    (ih : ∀ i < j, AgreeAt M gp C D i) (ih' : ∀ i < j, AgreeAt M gp D C i) :
    ∃ v ∈ S ∩ T, v ∉ f (c ++ [B]) ∪ g (d ++ [E]) := by
  have pc' := (List.prefix_append c [B]).trans pc
  have pd' := (List.prefix_append d [E]).trans pd
  obtain ⟨H, m⟩ := hM.shared gp c d p r j (hu.mono pc' pd') hp hr h1 h2 h3 h4
    (fun i hi => (ih i hi).mono pc' pd') fun i hi => (ih' i hi).mono pd' pc'
  have m1 := m c p (Or.inl List.prefix_rfl) hp (by omega)
  have m2 := m d r (Or.inr List.prefix_rfl) hr (by omega)
  have b1 := h.left c B pc H m1
  have b2 := h.right d E pd H m2
  have b3 : Valset.Below (Valset.weightsOf gp.n H) (f (c ++ [B]) ∪ g (d ++ [E])) (1 / 3) := by
    rcases h.later _ _ pc pd with hs | hs
    · rwa [Finset.union_eq_right.mpr hs]
    · rwa [Finset.union_eq_left.mpr hs]
  have q := third_shared (((quorum_on c B S).mp hS).2 H m1).2 (((quorum_on d E T).mp hT).2 H m2).2
  by_contra hn
  push Not at hn
  have hsub : mass (Valset.weightsOf gp.n H) (S ∩ T) ≤ mass (Valset.weightsOf gp.n H)
    (f (c ++ [B]) ∪ g (d ++ [E])) :=
    Finset.sum_le_sum_of_subset_of_nonneg hn fun _ _ _ => Nat.zero_le _
  have h3 : 3 * mass (Valset.weightsOf gp.n H) (f (c ++ [B]) ∪ g (d ++ [E])) < total
    (Valset.weightsOf gp.n H) := by
    have : (3 : ℚ) * mass (Valset.weightsOf gp.n H) (f (c ++ [B]) ∪ g (d ++ [E])) <
      total (Valset.weightsOf gp.n H) := by linarith [b3.2]
    exact_mod_cast this
  omega

private theorem agree (hM : M.HandsOver) (gp : FGParams) : ∀ j, ∀ {C D : List (FGBlock gp.n)}
    {f g : List (FGBlock gp.n) → Finset (Fin gp.n)}, Unforked gp.genesis C D → InUse M gp C D f g →
    AgreeAt M gp C D j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro C D f g hu h
    rw [agreeAt_iff]
    intro c B d E x x' S T pc pd hS hT
    obtain ⟨p, hp, h1, h2, hQ, -⟩ := finalizes_run hS
    obtain ⟨r, -, hr, -, h3, -, -, -, hQ', -⟩ := leaves_run hT
    obtain ⟨v, hv, hF⟩ := share hM hu h pc pd hp hr h1 h2.le
      (by have := hF_lt hr; omega) h3.ge hQ hQ'
      (fun i hi => ih i hi hu h) fun i hi => ih i hi hu.symm h.symm
    by_contra hx
    obtain ⟨a, ha, b, hb, rfl, hs⟩ := hS.slashable_of_leavesBy hT hx v hv
    exact hF (h.honest _ _ pc pd a ha b hb hs)

/-- **A finality count agrees with a crossing** (`CertsAgree.final`), when every table is charged
only at the acceptances of the blocks that it tested. -/
theorem final_agrees_inUse (hM : M.HandsOver) (gp : FGParams) {C D c d : List (FGBlock gp.n)}
    {B E : FGBlock gp.n}
    {f g : List (FGBlock gp.n) → Finset (Fin gp.n)} {j x x' : Nat} {S T : Finset (Fin gp.n)}
    (hu : Unforked gp.genesis C D) (h : InUse M gp C D f g) (pc : c ++ [B] <+: C)
    (pd : d ++ [E] <+: D) (hS : (counting M gp).FinalizesBy c B j x S)
    (hT : (counting M gp).LeavesBy d E j x' T) : x = x' :=
  agreeAt_iff.mp (agree hM gp j hu h) c B d E x x' S T pc pd hS hT

/-- **Two justifications of one height agree** (`CertsAgree.justified`), under the same charge. -/
theorem justified_agrees_inUse (hM : M.HandsOver) (gp : FGParams) {C D c d : List (FGBlock gp.n)}
    {B E : FGBlock gp.n}
    {f g : List (FGBlock gp.n) → Finset (Fin gp.n)} {j x x' : Nat} {S T : Finset (Fin gp.n)}
    (hu : Unforked gp.genesis C D) (h : InUse M gp C D f g) (pc : c ++ [B] <+: C)
    (pd : d ++ [E] <+: D) (hS : (counting M gp).JustifiesBy c B j x S)
    (hT : (counting M gp).JustifiesBy d E j x' T) : x = x' := by
  obtain ⟨p, -, hp, -, h1, -, -, -, hQ, -⟩ := leaves_run (Or.inl hS)
  obtain ⟨r, -, hr, -, h3, -, -, -, hQ', -⟩ := leaves_run (Or.inl hT)
  obtain ⟨v, hv, hF⟩ := share hM hu h pc pd hp hr (by have := hF_lt hp; omega) h1.ge
    (by have := hF_lt hr; omega) h3.ge hQ hQ' (fun i _ => agree hM gp i hu h)
    fun i _ => agree hM gp i hu.symm h.symm
  by_contra hx
  obtain ⟨a, ha, b, hb, rfl, hs⟩ := hS.slashable_of_justifiesBy hT hx v hv
  exact hF (h.honest _ _ pc pd a ha b hb hs)

end Consensus.Goldilocks.TableRule
end

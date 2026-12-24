module
public import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Held
public import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Counted
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section

/-! # Accountability of a run with dynasties, at any host

`shared_accountable`: a run needs only the facts of `HeldRun`. Honest nodes hold reachable stores
without root collisions, reads follow the finalized chain, and a slashable pair in held blocks
convicts its signer from the two views. -/

namespace Consensus.Goldilocks.DynastyRule
noncomputable section
open Model FG TableRule Consensus.Goldilocks.Store

variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V}

/-- What accountability uses about the stores of honest nodes. -/
structure HeldRun (N : Host F (pubOf E)) (rho : Run F E) (g : O.Id) (acp₀ : N.A.Payload)
    (hn : N.P.n = Fintype.card V) : Prop where
  reachable : ∀ v i, HonestCut rho v i → (nodeAt N rho v i).fg.Reachable acp₀
  coherent : ∃ U : Set (NodeBlock N.P N.A.Payload), Set.InjOn Block.root U ∧
    ∀ v i, HonestCut rho v i → (nodeAt N rho v i).fg.tree ⊆ U
  reads : ∀ u i v j, HonestCut rho u i → HonestCut rho v j →
    Consensus.Compatible (finalChain (nodeAt N rho u i)) (finalChain (nodeAt N rho v j)) →
      Consensus.Compatible (rho.readIdx g u i) (rho.readIdx g v j)
  convicts : ∀ u i v j, HonestCut rho u i → HonestCut rho v j → ∀ x y,
    (∃ Y ∈ (nodeAt N rho u i).fg.tree, x ∈ Y.fgPayload) →
    (∃ Y ∈ (nodeAt N rho v j).fg.tree, y ∈ Y.fgPayload) → slashable x y →
      rho.key (Fin.cast hn x.val) ∈ convicted rho.Slashable (rho.ViewIdx u i ∪ rho.ViewIdx v j)

omit [DecidableEq V] in
/-- The weight of all keys is the weight of all validators. -/
theorem weightIn_total (rho : Run F E) {n : Nat} (hn : n = Fintype.card V) (H : List Tx) :
    total (Valset.weightsOf n H) = weightIn rho H Finset.univ := by
  subst hn
  exact (Equiv.sum_comp rho.key.symm (Valset.weightsOf (Fintype.card V) H)).symm

omit [DecidableEq V] in
/-- The weight of some keys is at most that of a set with their validators. -/
theorem weightIn_mass (rho : Run F E) {n : Nat} (hn : n = Fintype.card V) (H : List Tx)
    {S : Finset (Fin n)} {X : Finset V} (h : ∀ v ∈ S, rho.key (Fin.cast hn v) ∈ X) :
    mass (Valset.weightsOf n H) S ≤ weightIn rho H X := by
  subst hn
  have e : mass (Valset.weightsOf (Fintype.card V) H) S =
      weightIn rho H (S.map rho.key.toEmbedding) := by
    unfold weightIn mass Valset.pull
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun v _ => by simp
  rw [e]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) fun _ _ _ => Nat.zero_le _
  obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hv
  exact h k hk

/-- **Conflicting final reads convict a third of the weight of one table used on both sides.** -/
theorem shared_accountable {K : Advert} {N : Host F (pubOf E)} {rho : Run F E} {g : O.Id}
    {acp₀ : N.A.Payload} {hn : N.P.n = Fintype.card V} (hα : K.params.α ≤ 1 / 3)
    (hQ : N.P.fg.quorum = dynasty.quorum N.P.fg) (R : HeldRun N rho g acp₀ hn) :
    SharedAccountable K dynasty N rho g := by
  intro u i v j hu hv
  by_cases hc : Consensus.Compatible (finalChain (nodeAt N rho u i)) (finalChain (nodeAt N rho v j))
  · exact Or.inl (R.reads u i v j hu hv hc)
  right
  obtain ⟨U, hU, hsub⟩ := R.coherent
  obtain ⟨H, S, c₁, b, c₂, d₁, e, d₂, p, q, a1, a2, a3, a4, a5, a6, a7, a8, ⟨T, hT, rfl⟩,
    ⟨T', hT', hTT⟩, b1, b2, b3⟩ := held_conflict (hQ.trans (dynasty_quorum _))
      (R.reachable u i hu) (R.reachable v j hv) hU (hsub u i hu) (hsub v j hv) hc
  obtain ⟨t, ht, htP, htT⟩ := dynasty_run_of a3
  obtain ⟨t', ht', htP', htT'⟩ := dynasty_run_of a4
  have test : ∀ {c : List (FGBlock N.P.n)} {x : FGBlock N.P.n} {p : ChainState N.P.n × Tables} {t},
      dynasty.run N.P.fg c = some (p.1, t) →
      (∀ A : Finset (Fin N.P.n), Passes (dynasty.tables N.P.fg c) A ↔ p.2.Passes A) → Tested p x →
      PassingTest dynasty N.P c x := by
    intro c x p t h hP hx
    refine ⟨_, h, ?_⟩
    rw [tested_iff, tally_eq] at hx
    exact hx.imp (fun ⟨q, hq, h⟩ => ⟨q, hq, (hP _).mpr h⟩)
      fun hx => hx.imp (fun h => (hP _).mpr h) fun h => (hP _).mpr h
  have mem := htT' T' hT'
  rw [hTT] at mem
  have hw := weightsOf_filter N.P.n T.requests
  have tot := weightIn_total rho hn (T.requests.filter fun x =>
    (Valset.Request.decode N.P.n x).isSome)
  have mas := weightIn_mass rho hn (T.requests.filter fun x =>
    (Valset.Request.decode N.P.n x).isSome)
    (S := S) (X := convicted rho.Slashable (rho.ViewIdx u i ∪ rho.ViewIdx v j)) fun k hk => by
      obtain ⟨x, hx, y, hy, rfl, hxy⟩ := b3 k hk
      exact R.convicts u i v j hu hv x y hx hy hxy
  rw [hw] at tot mas
  have pos := tot ▸ b1
  have third : K.params.α * (weightIn rho (T.requests.filter fun x =>
      (Valset.Request.decode N.P.n x).isSome) Finset.univ : ℚ) ≤
      weightIn rho (T.requests.filter fun x => (Valset.Request.decode N.P.n x).isSome)
        (convicted rho.Slashable (rho.ViewIdx u i ∪ rho.ViewIdx v j)) := by
    have h3 : weightIn rho (T.requests.filter fun x =>
        (Valset.Request.decode N.P.n x).isSome) Finset.univ ≤ 3 * weightIn rho
          (T.requests.filter fun x => (Valset.Request.decode N.P.n x).isSome)
          (convicted rho.Slashable (rho.ViewIdx u i ∪ rho.ViewIdx v j)) := by
      rw [← tot]; exact b2.trans (Nat.mul_le_mul_left 3 mas)
    have h3' : ((weightIn rho (T.requests.filter fun x =>
        (Valset.Request.decode N.P.n x).isSome) Finset.univ : Nat) : ℚ) ≤ 3 * (weightIn rho
          (T.requests.filter fun x => (Valset.Request.decode N.P.n x).isSome)
          (convicted rho.Slashable (rho.ViewIdx u i ∪ rho.ViewIdx v j)) : ℚ) := by
      exact_mod_cast h3
    have := mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg (α := ℚ) (weightIn rho
      (T.requests.filter fun x => (Valset.Request.decode N.P.n x).isSome) Finset.univ))
    linarith
  exact ⟨_, _, c₁, b, c₂, d₁, e, d₂, rfl, a1, a2, a5, a6, test ht htP a7, test ht' htP' a8,
    htT T hT, mem, pos, pos, third, third⟩

end
end Consensus.Goldilocks.DynastyRule
end

module
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Policy
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Certificates
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants

public section

/-! # Conflicting finalized chains share a table

`conflict_shares`: two finalized chains that conflict each have, past their fork, a block that
passed a test, one table is used in both tests, and a third of its weight signed a slashable pair.
The two chains disagree at some height; at the lowest one, both certificates use a common table, and
so do the tests one height below, which open the entry blocks of that height past the fork.
-/

namespace Consensus.Goldilocks.TableRule
open FG

variable {M : Mechanism} {gp : FGParams}

/-- The child `b` of the chain `c` contains a passing test: `PassingTest`, for parameters alone. -/
def Tested (M : Mechanism) (gp : FGParams) (c : List (FGBlock gp.n)) (b : FGBlock gp.n) : Prop :=
  ∃ s, M.run gp c = some s ∧
    let μ := b.atts.foldl ChainState.processAtt { s.1 with s := b.slot }
    ((∃ p ∈ μ.pending, Passes (M.tables gp c) (μ.fin p.1)) ∨ Passes (M.tables gp c) μ.target ∨
      Passes (M.tables gp c) μ.prog)

theorem passingTest_iff {P : Params} {c : List (FGBlock P.n)} {b : FGBlock P.n} :
    PassingTest M P c b ↔ Tested M P.fg c b := Iff.rfl

/-- The least height at which two chains disagree: one table is used in both certificates of that
height, and in every test one height below on both chains. -/
private theorem table_of_conflict {C D c d : List (FGBlock gp.n)} {B E : FGBlock gp.n}
    {j x x' : Nat} {S T : Finset (Fin gp.n)} (hM : M.HandsOver) (hu : Unforked gp.genesis C D)
    (pc : c ++ [B] <+: C) (pd : d ++ [E] <+: D) (hS : (counting M gp).FinalizesBy c B j x S)
    (hT : (counting M gp).LeavesBy d E j x' T) (hx : x ≠ x')
    (ih : ∀ i < j, AgreeAt M gp C D i) (ih' : ∀ i < j, AgreeAt M gp D C i) :
    2 ≤ j ∧ ∃ H, 0 < total (Valset.weightsOf gp.n H) ∧
      total (Valset.weightsOf gp.n H) ≤ 3 * mass (Valset.weightsOf gp.n H) (S ∩ T) ∧
      ∀ e r, (e <+: C ∨ e <+: D) → M.run gp e = some r → r.1.h + 1 = j → H ∈ M.tables gp e := by
  have pc' : c <+: C := (List.prefix_append _ _).trans pc
  have pd' : d <+: D := (List.prefix_append _ _).trans pd
  obtain ⟨p, hp, hF, hj, hQ, -, -, a, u, ha, hu', a1, a2⟩ := finalizes_run hS
  obtain ⟨r, -, hr, -, r1, r2, -, -, hQ', -⟩ := leaves_run hT
  have hj1 := (chain_invariants (counting M gp) a _ (run_counted hu')).1
  have run_nil : M.run gp [] = some (ChainState.init gp, M.start) := rfl
  have h2 : 2 ≤ j := by
    by_contra h
    have g1 := entry_unique (C := a) List.nil_prefix List.prefix_rfl run_nil hu'
      (by change 1 = _; omega)
    have g2 := entry_unique (C := d) List.nil_prefix List.prefix_rfl run_nil hr
      (by change 1 = _; omega)
    exact hx (a2.symm.trans (g1.symm.trans (g2.trans r2)))
  obtain ⟨H, use⟩ := hM.shared gp c d p r j (hu.mono pc' pd') hp hr hF hj.le
    (by have := hF_lt hr; omega) r1.ge (fun i hi => (ih i hi).mono pc' pd')
    fun i hi => (ih' i hi).mono pd' pc'
  have pS := ((quorum_on c B S).mp hQ).2 H (use c p (Or.inl List.prefix_rfl) hp (by omega))
  have pT := ((quorum_on d E T).mp hQ').2 H (use d r (Or.inr List.prefix_rfl) hr (by omega))
  refine ⟨h2, H, pS.1, third_shared pS.2 pT.2, ?_⟩
  -- a chain one height below stops before `c` or `d` does
  have low : ∀ {e a A : List (FGBlock gp.n)} {t v}, e <+: A → a <+: A → M.run gp e = some t →
      M.run gp a = some v → t.1.h < v.1.h → e <+: a := fun he ha ht hv hh =>
    (List.prefix_or_prefix_of_prefix he ha).resolve_right fun h => by
      have := (run_between h hv ht).1; omega
  rintro e t (hb | hb) ht hh
  · exact use e t (Or.inl (low hb pc' ht hp (by omega))) ht hh.ge
  · exact use e t (Or.inr (low hb pd' ht hr (by omega))) ht hh.ge

/-- The block of `c` that enters height `j`, with the test that it passed. -/
private theorem opening {c : List (FGBlock gp.n)} {l : ChainState gp.n × M.State} {j : Nat}
    (hc : M.run gp c = some l) (h2 : 2 ≤ j) (hj : j ≤ l.1.h) :
    ∃ c₁ b c₂ p p', c = c₁ ++ b :: c₂ ∧ M.run gp c₁ = some p ∧ M.run gp (c₁ ++ [b]) = some p' ∧
      p.1.h + 1 = j ∧ p'.1.h = j ∧ Tested M gp c₁ b := by
  obtain ⟨c₁, b, x, S, ⟨c₂, h⟩, hS, -⟩ :=
    ((counting M gp).certified (run_counted hc)).leaves (j - 1) (by omega) (by omega)
  obtain ⟨p, p', hp, hp', h1, -, h3, -, hQ, hS⟩ := leaves_run hS
  refine ⟨c₁, b, c₂, p, p', by rw [← h]; simp, hp, hp', by omega, by omega, p, hp,
    Or.inr ?_⟩
  rcases hS with rfl | rfl
  · exact Or.inl ((quorum_on (gp := gp) c₁ _ _).mp hQ)
  · exact Or.inr ((quorum_on (gp := gp) c₁ _ _).mp hQ)

private theorem disagree {C D c d : List (FGBlock gp.n)} {s t l : ChainState gp.n × M.State}
    (hu : Unforked gp.genesis C D) (hC : M.run gp C = some s) (hD : M.run gp D = some t)
    (hc : M.run gp c = some l) (pc : c <+: C) (pd : d <+: D) (fc : s.1.F = l.1.L)
    (hn : ¬ Consensus.Compatible c d) (hle : s.1.hF ≤ t.1.hF) : ¬ AgreeAt M gp C D s.1.hF := by
  intro h
  have is := chain_invariants (counting M gp) C _ (run_counted hC)
  have it := chain_invariants (counting M gp) D _ (run_counted hD)
  obtain ⟨c', B, rfl⟩ := (List.eq_nil_or_concat c).resolve_left fun h =>
    hn (Or.inl (h ▸ List.nil_prefix))
  rw [List.concat_eq_append] at *
  have hE : Ends gp (c' ++ [B]) s.1.F := by
    rw [fc, (run_latest hc).1]; exact ends_snoc c' B
  have h1 : 1 ≤ s.1.hF := by
    by_contra h0
    have hg := is.2.2.2.2.1 (by dsimp only; omega)
    refine ((unforked_iff _ _ _).mp hu).1 B (List.mem_append_left _ (pc.subset (by simp))) ?_
    exact (run_latest hc).1.symm.trans (fc.symm.trans hg)
  obtain ⟨c₀, B₀, S, h₀, hS, -⟩ := ((counting M gp).certified (run_counted hC)).final h1
  obtain ⟨d₀, E₀, x', T, h₀', hT, hx', -⟩ :=
    ((counting M gp).certified (run_counted hD)).leaves _ h1
    (by have := it.2.1; have := it.2.2.1; dsimp only at *; omega)
  obtain rfl := agreeAt_iff.mp h _ _ _ _ _ _ _ _ h₀ h₀' hS hT
  obtain ⟨e, he, hE'⟩ := ends_of_mem (gp := gp) hx'
  obtain rfl := hE.eq hu hE' (Or.inl pc) (Or.inr he)
  exact hn (List.prefix_or_prefix_of_prefix he pd)

/-- What `conflict_shares` says, without its premises. -/
private def Shares (M : Mechanism) (gp : FGParams) (C D c d : List (FGBlock gp.n)) : Prop :=
    ∃ H E c₁ b c₂ d₁ e d₂, c = c₁ ++ b :: c₂ ∧ d = d₁ ++ e :: d₂ ∧ ¬ c₁ ++ [b] <+: d ∧
      ¬ d₁ ++ [e] <+: c ∧ Tested M gp c₁ b ∧ Tested M gp d₁ e ∧ H ∈ M.tables gp c₁ ∧
      H ∈ M.tables gp d₁ ∧ 0 < total (Valset.weightsOf gp.n H) ∧
      total (Valset.weightsOf gp.n H) ≤ 3 * mass (Valset.weightsOf gp.n H) E ∧
      ∀ v ∈ E, ∃ x ∈ C.flatMap (·.atts), ∃ y ∈ D.flatMap (·.atts), x.val = v ∧ slashable x y

private theorem Shares.symm {C D c d : List (FGBlock gp.n)} (h : Shares M gp C D c d) :
    Shares M gp D C d c := by
  obtain ⟨H, E, c₁, b, c₂, d₁, e, d₂, a1, a2, a5, a6, a7, a8, a9, b1, b2, b3, b4⟩ := h
  refine ⟨H, E, d₁, e, d₂, c₁, b, c₂, a2, a1, a6, a5, a8, a7, b1, a9, b2, b3, fun v hv => ?_⟩
  obtain ⟨x, hx, y, hy, h1, h2⟩ := b4 v hv
  exact ⟨y, hy, x, hx, h2.1.symm.trans h1, slashable_symm h2⟩

private theorem shares {C D c d : List (FGBlock gp.n)} {l r : ChainState gp.n × M.State} {j : Nat}
    (hM : M.HandsOver) (hu : Unforked gp.genesis C D) (hc : M.run gp c = some l)
    (hd : M.run gp d = some r) (pc : c <+: C) (pd : d <+: D) (jc : j ≤ l.1.h) (jd : j ≤ r.1.h)
    (h : ¬ AgreeAt M gp C D j)
    (ih : ∀ i < j, AgreeAt M gp C D i)
    (ih' : ∀ i < j, AgreeAt M gp D C i) : Shares M gp C D c d := by
  rw [agreeAt_iff] at h
  push Not at h
  obtain ⟨c₀, B, d₀, E, x, x', S, T, qc, qd, hS, hT, hx⟩ := h
  obtain ⟨h2, H, h0, h3, use⟩ := table_of_conflict hM hu qc qd hS hT hx ih ih'
  obtain ⟨c₁, b, c₂, p, p', rfl, hp, hp', p1, p2, tp⟩ := opening hc h2 jc
  obtain ⟨d₁, e, d₂, q, q', rfl, hq, hq', q1, q2, tq⟩ := opening hd h2 jd
  have b1 : c₁ ++ [b] <+: c₁ ++ b :: c₂ := ⟨c₂, by simp⟩
  have b2 : d₁ ++ [e] <+: d₁ ++ e :: d₂ := ⟨d₂, by simp⟩
  obtain ⟨-, -, -, -, -, -, -, a, u, ha, hu', a1, a2⟩ := finalizes_run hS
  obtain ⟨w, -, hw, -, w1, w2, -⟩ := leaves_run hT
  have onC : ∀ {e t}, e <+: C → M.run gp e = some t → t.1.h = j → t.1.Th = x := fun he ht hh =>
    (entry_unique he ((ha.trans (List.prefix_append _ _)).trans qc) ht hu'
      (hh.trans a1.symm)).trans a2
  have onD : ∀ {e t}, e <+: D → M.run gp e = some t → t.1.h = j → t.1.Th = x' := fun he ht hh =>
    (entry_unique he ((List.prefix_append _ _).trans qd) ht hw (hh.trans w1.symm)).trans w2
  refine ⟨H, S ∩ T, c₁, b, c₂, d₁, e, d₂, rfl, rfl,
    fun h => hx ((onC (b1.trans pc) hp' p2).symm.trans (onD (h.trans pd) hp' p2)),
    fun h => hx ((onC (h.trans pc) hq' q2).symm.trans (onD (b2.trans pd) hq' q2)), tp, tq,
    use _ _ (Or.inl (((List.prefix_append _ _).trans b1).trans pc)) hp p1,
    use _ _ (Or.inr (((List.prefix_append _ _).trans b2).trans pd)) hq q1, h0, h3, ?_⟩
  intro v hv
  obtain ⟨y, hy, z, hz, h⟩ := hS.slashable_of_leavesBy hT hx v hv
  have up : ∀ {c C : List (FGBlock gp.n)} {a}, c <+: C → a ∈ c.flatMap (·.atts) →
      a ∈ C.flatMap (·.atts) := fun h ha => by
    obtain ⟨B, hB, ha⟩ := List.mem_flatMap.mp ha
    exact List.mem_flatMap.mpr ⟨B, h.subset hB, ha⟩
  exact ⟨y, up qc hy, z, up qd hz, h⟩

/-- **Conflicting finalized chains share a table.** The chains `C` and `D` finalize the tips of
their prefixes `c` and `d`, and these conflict. Then each prefix has, past the fork, a block with a
passing test, one table is used in both tests, and a third of its weight signed a slashable pair. -/
theorem conflict_shares (hM : M.HandsOver) (gp : FGParams) {C D c d : List (FGBlock gp.n)}
    {s t l r : ChainState gp.n × M.State} (hC : M.run gp C = some s) (hD : M.run gp D = some t)
    (hc : M.run gp c = some l) (hd : M.run gp d = some r) (pc : c <+: C) (pd : d <+: D)
    (hu : Unforked gp.genesis C D) (fc : s.1.F = l.1.L) (fd : t.1.F = r.1.L)
    (jc : s.1.hF ≤ l.1.h) (jd : t.1.hF ≤ r.1.h) (hn : ¬ Consensus.Compatible c d) :
    ∃ H E c₁ b c₂ d₁ e d₂, c = c₁ ++ b :: c₂ ∧ d = d₁ ++ e :: d₂ ∧ ¬ c₁ ++ [b] <+: d ∧
      ¬ d₁ ++ [e] <+: c ∧ Tested M gp c₁ b ∧ Tested M gp d₁ e ∧ H ∈ M.tables gp c₁ ∧
      H ∈ M.tables gp d₁ ∧ 0 < total (Valset.weightsOf gp.n H) ∧
      total (Valset.weightsOf gp.n H) ≤ 3 * mass (Valset.weightsOf gp.n H) E ∧
      ∀ v ∈ E, ∃ x ∈ C.flatMap (·.atts), ∃ y ∈ D.flatMap (·.atts), x.val = v ∧ slashable x y := by
  classical
  have h0 : ∃ j, j ≤ s.1.hF ∧ j ≤ t.1.hF ∧ ¬ (AgreeAt M gp C D j ∧ AgreeAt M gp D C j) := by
    rcases Nat.le_total s.1.hF t.1.hF with hle | hle
    · exact ⟨_, le_rfl, hle, fun h => disagree hu hC hD hc pc pd fc hn hle h.1⟩
    · exact ⟨_, hle, le_rfl, fun h =>
        disagree hu.symm hD hC hd pd pc fd (fun h => hn h.symm) hle h.2⟩
  obtain ⟨j₀, j1, j2, hj⟩ := h0
  have hex : ∃ j, ¬ (AgreeAt M gp C D j ∧ AgreeAt M gp D C j) := ⟨j₀, hj⟩
  have hle := Nat.find_min' hex hj
  have ih : ∀ i < Nat.find hex, AgreeAt M gp C D i ∧ AgreeAt M gp D C i := fun i hi =>
    not_not.mp (Nat.find_min hex hi)
  rcases not_and_or.mp (Nat.find_spec hex) with h | h
  · exact shares hM hu hc hd pc pd (by omega) (by omega) h (fun i hi => (ih i hi).1)
      fun i hi => (ih i hi).2
  · exact (shares hM hu.symm hd hc pd pc (by omega) (by omega) h (fun i hi => (ih i hi).2)
      fun i hi => (ih i hi).1).symm

end Consensus.Goldilocks.TableRule
end

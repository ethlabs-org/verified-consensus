module
public import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.SharedTable
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Certificates
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants

public section

/-! # Conflicting finalized chains share a table

`conflict_shares`: two finalized chains that conflict each have, past their fork, a block that
passed a test, one table is used in both tests, and a third of its weight signed a slashable pair.
The two chains disagree at some height; at the lowest one, both certificates use a common table, and
so do the tests one height below, which open the entry blocks of that height past the fork.
-/

namespace Consensus.Goldilocks.DynastyRule
open FG TableRule

variable {n : Nat} {gp : FGParams}

/-- The child `b` of a chain with state and tables `p` contains a passing test. -/
def Tested (p : ChainState n × Tables) (b : FGBlock n) : Prop :=
  (∃ q ∈ (tally p.1 b).pending, p.2.Passes ((tally p.1 b).fin q.1)) ∨
    p.2.Passes (tally p.1 b).target ∨ p.2.Passes (tally p.1 b).prog

theorem tested_iff (p : ChainState n × Tables) (b : FGBlock n) : Tested p b ↔
    (∃ q ∈ (tally p.1 b).pending, p.2.Passes ((tally p.1 b).fin q.1)) ∨
      p.2.Passes (tally p.1 b).target ∨ p.2.Passes (tally p.1 b).prog := Iff.rfl

/-- The least height at which two chains disagree: one table is used in both certificates of that
height, and in every test one height below on both chains. -/
private theorem table_of_conflict {C D c d : List (FGBlock gp.n)} {B E : FGBlock gp.n}
    {j x x' : Nat} {S T : Finset (Fin gp.n)} (hu : Unforked gp.genesis C D) (pc : c ++ [B] <+: C)
    (pd : d ++ [E] <+: D) (hS : (counting gp).FinalizesBy c B j x S)
    (hT : (counting gp).LeavesBy d E j x' T) (hx : x ≠ x')
    (ih : ∀ i < j, AgreeAt gp C D i) (ih' : ∀ i < j, AgreeAt gp D C i) :
    2 ≤ j ∧ ∃ H : Capture, 0 < total (H.weights gp.n) ∧
      total (H.weights gp.n) ≤ 3 * mass (H.weights gp.n) (S ∩ T) ∧
      ∀ e r, (e <+: C ∨ e <+: D) → run gp e = some r → r.1.h + 1 = j → H ∈ r.2.installed := by
  have pc' : c <+: C := (List.prefix_append _ _).trans pc
  have pd' : d <+: D := (List.prefix_append _ _).trans pd
  obtain ⟨p, hp, hF, hj, hQ, -, -, a, u, ha, hu', a1, a2⟩ := finalizes_run hS
  obtain ⟨r, -, hr, -, r1, r2, -, -, hQ', -⟩ := leaves_run hT
  have hj1 := (chain_invariants (counting gp) a _ (run_counted hu')).1
  have h2 : 2 ≤ j := by
    by_contra h
    have g1 := entry_unique (C := a) List.nil_prefix List.prefix_rfl (run_nil gp) hu'
      (by change 1 = _; omega)
    have g2 := entry_unique (C := d) List.nil_prefix List.prefix_rfl (run_nil gp) hr
      (by change 1 = _; omega)
    exact hx (a2.symm.trans (g1.symm.trans (g2.trans r2)))
  obtain ⟨e, q, e1, e2, hq, hqj, i1, i2⟩ := shared_prefix hu pc' pd' hp hr hF
    hj.le (by have := hF_lt hr; omega) r1.ge ih ih'
  have hqj' : q.1.h + 1 ≤ j := by omega
  have pS := Tables.passes_iff.mp ((quorum_on gp hp S).mp hQ) _
    (current_installed e1 List.prefix_rfl hq hp (by omega) i1)
  have pT := Tables.passes_iff.mp ((quorum_on gp hr T).mp hQ') _
    (current_installed e2 List.prefix_rfl hq hr (by omega) i2)
  refine ⟨h2, q.2.current, pS.1, third_shared pS.2 pT.2, ?_⟩
  rintro b t (hb | hb) ht hh
  · refine current_installed (e1.trans pc') hb hq ht (by omega) ?_
    rcases List.prefix_or_prefix_of_prefix hb pc' with h | h
    · exact (run_between h ht hp).2.2.2.2.1.trans i1
    · have := (run_between h hp ht).1; omega
  · refine current_installed (e2.trans pd') hb hq ht (by omega) ?_
    rcases List.prefix_or_prefix_of_prefix hb pd' with h | h
    · exact (run_between h ht hr).2.2.2.2.1.trans i2
    · have := (run_between h hr ht).1; omega

/-- The block of `c` that enters height `j`, with the test that it passed. -/
private theorem opening {c : List (FGBlock gp.n)} {l : ChainState gp.n × Tables} {j : Nat}
    (hc : run gp c = some l) (h2 : 2 ≤ j) (hj : j ≤ l.1.h) :
    ∃ c₁ b c₂ p p', c = c₁ ++ b :: c₂ ∧ run gp c₁ = some p ∧ run gp (c₁ ++ [b]) = some p' ∧
      p.1.h + 1 = j ∧ p'.1.h = j ∧ Tested p b := by
  obtain ⟨c₁, b, x, S, ⟨c₂, h⟩, hS, -⟩ :=
    ((counting gp).certified (run_counted hc)).leaves (j - 1) (by omega) (by omega)
  obtain ⟨p, p', hp, hp', h1, -, h3, -, hQ, hS⟩ := leaves_run hS
  refine ⟨c₁, b, c₂, p, p', by rw [← h]; simp, hp, hp', by omega, by omega,
    Or.inr ?_⟩
  rcases hS with rfl | rfl
  · exact Or.inl ((quorum_on gp hp _).mp (by rw [tally_eq]; exact hQ))
  · exact Or.inr ((quorum_on gp hp _).mp (by rw [tally_eq]; exact hQ))

private theorem disagree {C D c d : List (FGBlock gp.n)} {s t l : ChainState gp.n × Tables}
    (hu : Unforked gp.genesis C D) (hC : run gp C = some s) (hD : run gp D = some t)
    (hc : run gp c = some l) (pc : c <+: C) (pd : d <+: D) (fc : s.1.F = l.1.L)
    (hn : ¬ Consensus.Compatible c d) (hle : s.1.hF ≤ t.1.hF) : ¬ AgreeAt gp C D s.1.hF := by
  intro h
  have is := chain_invariants (counting gp) C _ (run_counted hC)
  have it := chain_invariants (counting gp) D _ (run_counted hD)
  obtain ⟨c', B, rfl⟩ := (List.eq_nil_or_concat c).resolve_left fun h =>
    hn (Or.inl (h ▸ List.nil_prefix))
  rw [List.concat_eq_append] at *
  have hE : Ends gp (c' ++ [B]) s.1.F := by
    rw [fc, latest gp hc]; exact ends_snoc c' B
  have h1 : 1 ≤ s.1.hF := by
    by_contra h0
    have hg := is.2.2.2.2.1 (by dsimp only; omega)
    refine ((unforked_iff _ _ _).mp hu).1 B (List.mem_append_left _ (pc.subset (by simp))) ?_
    exact (latest gp hc).symm.trans (fc.symm.trans hg)
  obtain ⟨c₀, B₀, S, h₀, hS, -⟩ := ((counting gp).certified (run_counted hC)).final h1
  obtain ⟨d₀, E₀, x', T, h₀', hT, hx', -⟩ := ((counting gp).certified (run_counted hD)).leaves _ h1
    (by have := it.2.1; have := it.2.2.1; dsimp only at *; omega)
  obtain rfl := agreeAt_iff.mp h _ _ _ _ _ _ _ _ h₀ h₀' hS hT
  obtain ⟨e, he, hE'⟩ := ends_of_mem (gp := gp) hx'
  obtain rfl := hE.eq hu hE' (Or.inl pc) (Or.inr he)
  exact hn (List.prefix_or_prefix_of_prefix he pd)

/-- What `conflict_shares` says, without its premises. -/
private def Shares (gp : FGParams) (C D c d : List (FGBlock gp.n)) : Prop :=
    ∃ H E c₁ b c₂ d₁ e d₂ p q, c = c₁ ++ b :: c₂ ∧ d = d₁ ++ e :: d₂ ∧
      run gp c₁ = some p ∧ run gp d₁ = some q ∧ ¬ c₁ ++ [b] <+: d ∧ ¬ d₁ ++ [e] <+: c ∧
      Tested p b ∧ Tested q e ∧ (∃ T ∈ p.2.installed, T.requests = H) ∧
      (∃ T ∈ q.2.installed, T.requests = H) ∧ 0 < total (Valset.weightsOf gp.n H) ∧
      total (Valset.weightsOf gp.n H) ≤ 3 * mass (Valset.weightsOf gp.n H) E ∧
      ∀ v ∈ E, ∃ x ∈ C.flatMap (·.atts), ∃ y ∈ D.flatMap (·.atts), x.val = v ∧ slashable x y

private theorem Shares.symm {C D c d : List (FGBlock gp.n)} (h : Shares gp C D c d) :
    Shares gp D C d c := by
  obtain ⟨H, E, c₁, b, c₂, d₁, e, d₂, p, q, a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4⟩ := h
  refine ⟨H, E, d₁, e, d₂, c₁, b, c₂, q, p, a2, a1, a4, a3, a6, a5, a8, a7, b1, a9, b2, b3,
    fun v hv => ?_⟩
  obtain ⟨x, hx, y, hy, h1, h2⟩ := b4 v hv
  exact ⟨y, hy, x, hx, h2.1.symm.trans h1, slashable_symm h2⟩

private theorem shares {C D c d : List (FGBlock gp.n)} {l r : ChainState gp.n × Tables} {j : Nat}
    (hu : Unforked gp.genesis C D) (hc : run gp c = some l) (hd : run gp d = some r)
    (pc : c <+: C) (pd : d <+: D) (jc : j ≤ l.1.h) (jd : j ≤ r.1.h) (h : ¬ AgreeAt gp C D j)
    (ih : ∀ i < j, AgreeAt gp C D i) (ih' : ∀ i < j, AgreeAt gp D C i) : Shares gp C D c d := by
  rw [agreeAt_iff] at h
  push Not at h
  obtain ⟨c₀, B, d₀, E, x, x', S, T, qc, qd, hS, hT, hx⟩ := h
  obtain ⟨h2, H, h0, h3, use⟩ := table_of_conflict hu qc qd hS hT hx ih ih'
  obtain ⟨c₁, b, c₂, p, p', rfl, hp, hp', p1, p2, tp⟩ := opening hc h2 jc
  obtain ⟨d₁, e, d₂, q, q', rfl, hq, hq', q1, q2, tq⟩ := opening hd h2 jd
  have b1 : c₁ ++ [b] <+: c₁ ++ b :: c₂ := ⟨c₂, by simp⟩
  have b2 : d₁ ++ [e] <+: d₁ ++ e :: d₂ := ⟨d₂, by simp⟩
  obtain ⟨-, -, -, -, -, -, -, a, u, ha, hu', a1, a2⟩ := finalizes_run hS
  obtain ⟨w, -, hw, -, w1, w2, -⟩ := leaves_run hT
  have onC : ∀ {e t}, e <+: C → run gp e = some t → t.1.h = j → t.1.Th = x := fun he ht hh =>
    (entry_unique he ((ha.trans (List.prefix_append _ _)).trans qc) ht hu'
      (hh.trans a1.symm)).trans a2
  have onD : ∀ {e t}, e <+: D → run gp e = some t → t.1.h = j → t.1.Th = x' := fun he ht hh =>
    (entry_unique he ((List.prefix_append _ _).trans qd) ht hw (hh.trans w1.symm)).trans w2
  refine ⟨H.requests, S ∩ T, c₁, b, c₂, d₁, e, d₂, p, q, rfl, rfl, hp, hq,
    fun h => hx ((onC (b1.trans pc) hp' p2).symm.trans (onD (h.trans pd) hp' p2)),
    fun h => hx ((onC (h.trans pc) hq' q2).symm.trans (onD (b2.trans pd) hq' q2)), tp, tq,
    ⟨H, use _ _ (Or.inl (((List.prefix_append _ _).trans b1).trans pc)) hp p1, rfl⟩,
    ⟨H, use _ _ (Or.inr (((List.prefix_append _ _).trans b2).trans pd)) hq q1, rfl⟩, h0, h3, ?_⟩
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
theorem conflict_shares (gp : FGParams) {C D c d : List (FGBlock gp.n)}
    {s t l r : ChainState gp.n × Tables} (hC : run gp C = some s) (hD : run gp D = some t)
    (hc : run gp c = some l) (hd : run gp d = some r) (pc : c <+: C) (pd : d <+: D)
    (hu : Unforked gp.genesis C D) (fc : s.1.F = l.1.L) (fd : t.1.F = r.1.L)
    (jc : s.1.hF ≤ l.1.h) (jd : t.1.hF ≤ r.1.h) (hn : ¬ Consensus.Compatible c d) :
    ∃ H E c₁ b c₂ d₁ e d₂ p q, c = c₁ ++ b :: c₂ ∧ d = d₁ ++ e :: d₂ ∧
      run gp c₁ = some p ∧ run gp d₁ = some q ∧ ¬ c₁ ++ [b] <+: d ∧ ¬ d₁ ++ [e] <+: c ∧
      Tested p b ∧ Tested q e ∧ (∃ T ∈ p.2.installed, T.requests = H) ∧
      (∃ T ∈ q.2.installed, T.requests = H) ∧ 0 < total (Valset.weightsOf gp.n H) ∧
      total (Valset.weightsOf gp.n H) ≤ 3 * mass (Valset.weightsOf gp.n H) E ∧
      ∀ v ∈ E, ∃ x ∈ C.flatMap (·.atts), ∃ y ∈ D.flatMap (·.atts), x.val = v ∧ slashable x y := by
  classical
  have h0 : ∃ j, j ≤ s.1.hF ∧ j ≤ t.1.hF ∧ ¬ (AgreeAt gp C D j ∧ AgreeAt gp D C j) := by
    rcases Nat.le_total s.1.hF t.1.hF with hle | hle
    · exact ⟨_, le_rfl, hle, fun h => disagree hu hC hD hc pc pd fc hn hle h.1⟩
    · exact ⟨_, hle, le_rfl, fun h =>
        disagree hu.symm hD hC hd pd pc fd (fun h => hn h.symm) hle h.2⟩
  obtain ⟨j₀, j1, j2, hj⟩ := h0
  have hex : ∃ j, ¬ (AgreeAt gp C D j ∧ AgreeAt gp D C j) := ⟨j₀, hj⟩
  have hle := Nat.find_min' hex hj
  have ih : ∀ i < Nat.find hex, AgreeAt gp C D i ∧ AgreeAt gp D C i := fun i hi =>
    not_not.mp (Nat.find_min hex hi)
  rcases not_and_or.mp (Nat.find_spec hex) with h | h
  · exact shares hu hc hd pc pd (by omega) (by omega) h (fun i hi => (ih i hi).1)
      fun i hi => (ih i hi).2
  · exact (shares hu.symm hd hc pd pc (by omega) (by omega) h (fun i hi => (ih i hi).2)
      fun i hi => (ih i hi).1).symm

end Consensus.Goldilocks.DynastyRule
end

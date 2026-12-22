module
public import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Captures
public import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Today
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Runs

public section

/-! # The mechanism `dynasty` counts with the dynasty rule

`dynasty_quorum`: the rule of the mechanism, whose tables are counts, is the rule of the written-out
tables, so every fact proved for `DynastyRule.quorum` holds for it. -/

namespace Consensus.Goldilocks.DynastyRule
open FG TableRule

variable {n : Nat}

/-- The requests among some transactions. -/
private def reqs (n : Nat) (H : List Tx) : List Tx :=
  H.filter fun x => (Valset.Request.decode n x).isSome

private theorem weightsOf_reqs (n : Nat) (H : List Tx) :
    Valset.weightsOf n (reqs n H) = Valset.weightsOf n H := by
  unfold Valset.weightsOf reqs
  rw [List.foldl_filter]
  congr 2
  funext s x
  cases Valset.Request.decode n x <;> rfl

/-- The count `k` stands for the table `C` on the chain `c`. -/
private def Stands (c : List (FGBlock n)) (C : Capture) (k : Nat) : Prop :=
  C.requests <+: txs c ∧ k = (reqs n C.requests).length

private theorem Stands.take {c : List (FGBlock n)} {C : Capture} {k : Nat} (h : Stands c C k) :
    (requests c).take k = reqs n C.requests := by
  rw [h.2]
  exact (List.prefix_iff_eq_take.mp (h.1.filter _)).symm

private theorem Stands.snoc {c : List (FGBlock n)} {C : Capture} {k : Nat} (h : Stands c C k)
    (B : FGBlock n) : Stands (c ++ [B]) C k :=
  ⟨h.1.trans (by unfold txs; rw [List.flatMap_append]; exact List.prefix_append _ _), h.2⟩

private structure Rel (c : List (FGBlock n)) (T : Tables) (t : Counts) : Prop where
  previous : Stands c T.previous t.previous
  current : Stands c T.current t.current
  next : Stands c T.next t.next
  start : T.start = t.start
  mono : t.previous ≤ t.current ∧ t.current ≤ t.next

private theorem Rel.tables {c : List (FGBlock n)} {T : Tables} {t : Counts} (h : Rel c T t) :
    dynasty.tablesAt t c = [reqs n T.previous.requests, reqs n T.current.requests] := by
  rw [← h.previous.take, ← h.current.take]; rfl

private theorem Rel.passes {c : List (FGBlock n)} {T : Tables} {t : Counts} (h : Rel c T t)
    (A : Finset (Fin n)) : Passes (dynasty.tablesAt t c) A ↔ T.Passes A := by
  rw [h.tables]
  rw [Tables.passes_iff]
  unfold Passes Tables.installed Capture.weights
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, weightsOf_reqs,
    ne_eq, List.cons_ne_nil, not_false_eq_true, true_and]

private theorem rotate_cases (T : Tables) (t : Counts) (h : T.start = t.start)
    (σ σ' : ChainState n) :
    (T.rotate σ σ' = ⟨T.current, T.next, ⟨T.next.index + 1, σ'.L, txs σ'.chain⟩, σ'.s⟩ ∧
      t.rotate σ σ' = ⟨t.current, t.next, (requests σ'.chain).length, σ'.s⟩) ∨
    (T.rotate σ σ' = T ∧ t.rotate σ σ' = t) := by
  rw [Tables.rotate_eq]
  unfold Counts.rotate
  rw [h]
  by_cases hc : σ.h < σ'.h ∧ 0 < σ'.hF ∧ t.start ≤ slotOf σ'.chain σ'.F
  · rw [ite_eq_left hc, ite_eq_left hc]; exact Or.inl ⟨rfl, rfl⟩
  · rw [ite_eq_right hc, ite_eq_right hc]; exact Or.inr ⟨rfl, rfl⟩

private theorem run_rel (gp : FGParams) (c : List (FGBlock gp.n)) :
    (∃ σ T t, run gp c = some (σ, T) ∧ dynasty.run gp c = some (σ, t) ∧ Rel c T t) ∨
      (run gp c = none ∧ dynasty.run gp c = none) := by
  induction c using List.reverseRecOn with
  | nil =>
    have z : Stands ([] : List (FGBlock gp.n)) ⟨0, gp.genesis, []⟩ 0 := ⟨List.nil_prefix, rfl⟩
    exact Or.inl ⟨_, _, _, run_nil gp, rfl, z, z, z, rfl, le_rfl, le_rfl⟩
  | append_singleton c B ih =>
    have hd := dynasty.run_append gp c B
    rcases ih with ⟨σ, T, t, h1, h2, R⟩ | ⟨h1, h2⟩
    · have hch := run_chain gp h1
      dsimp only at hch
      have hq : ({ gp with quorum := dynasty.rule t } : FGParams).stateTransition σ B =
          ({ gp with quorum := T.rule } : FGParams).stateTransition σ B := by
        unfold FGParams.stateTransition
        split
        · refine congrArg some (QuorumStep.heightEvents_test_congr (funext fun A => propext ?_) _ _)
          rw [hch]
          exact decide_eq_true_iff.trans ((R.passes A).trans (T.rule_on c A).symm)
        · rfl
      have h1' := run_append gp c B
      rw [h1, Option.bind_some] at h1'
      rw [h2, Option.bind_some] at hd
      dsimp only at hd h1'
      rw [hq] at hd
      cases hs : ({ gp with quorum := T.rule } : FGParams).stateTransition σ B with
      | none => rw [hs] at hd h1'; exact Or.inr ⟨h1', hd⟩
      | some σ' =>
        rw [hs] at hd h1'
        refine Or.inl ⟨σ', _, _, h1', hd, ?_⟩
        have hch' := run_chain gp h1'
        dsimp only at hch'
        change Rel _ (T.rotate σ σ') (t.rotate σ σ')
        rcases rotate_cases T t R.start σ σ' with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
        · refine ⟨R.current.snoc B, R.next.snoc B, ?_, rfl, R.mono.2, ?_⟩
          · rw [hch']; exact ⟨List.prefix_rfl, rfl⟩
          · dsimp only
            rw [hch', (R.next.snoc B).2]
            exact ((R.next.snoc B).1.filter _).length_le
        · exact ⟨R.previous.snoc B, R.current.snoc B, R.next.snoc B, R.start, R.mono⟩
    · refine Or.inr ⟨?_, ?_⟩
      · rw [run_append, h1]; rfl
      · rw [hd, h2]; rfl

private theorem rule_ext {Q R : QuorumRule n} (h : Q.pass = R.pass) : Q = R := by
  cases Q; cases R; cases h; rfl

/-- **The mechanism `dynasty` counts with the dynasty rule.** -/
theorem dynasty_quorum (gp : FGParams) : dynasty.quorum gp = quorum gp := by
  refine rule_ext (funext fun c => funext fun A => ?_)
  rw [quorum_pass]
  unfold Mechanism.quorum Mechanism.tables
  dsimp only
  rcases run_rel gp c with ⟨σ, T, t, h1, h2, R⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; exact decide_eq_decide.mpr (R.passes A)
  · rw [h1, h2]; exact decide_eq_false fun hp => hp.1 rfl

/-- The tables of the mechanism weigh what the written-out tables weigh. -/
theorem dynasty_weights (gp : FGParams) (c : List (FGBlock gp.n)) :
    (dynasty.tables gp c).map (Valset.weightsOf gp.n) =
      match run gp c with
      | some p => p.2.installed.map (Capture.weights gp.n)
      | none => [] := by
  unfold Mechanism.tables
  rcases run_rel gp c with ⟨σ, T, t, h1, h2, R⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
    dsimp only
    rw [R.tables]
    simp only [List.map_cons, List.map_nil, weightsOf_reqs, Tables.installed, Capture.weights]
  · rw [h1, h2]; rfl

/-- What the mechanism's run and tables are on a chain that is not refused. -/
theorem dynasty_run_of {gp : FGParams} {c : List (FGBlock gp.n)} {p : ChainState gp.n × Tables}
    (h : run gp c = some p) : ∃ t, dynasty.run gp c = some (p.1, t) ∧
      (∀ A : Finset (Fin gp.n), Passes (dynasty.tables gp c) A ↔ p.2.Passes A) ∧
      ∀ T ∈ p.2.installed, (T.requests.filter fun x => (Valset.Request.decode gp.n x).isSome) ∈
        dynasty.tables gp c := by
  rcases run_rel gp c with ⟨σ, T, t, h1, h2, R⟩ | ⟨h1, -⟩
  · obtain rfl := Option.some.inj (h.symm.trans h1)
    have ht : dynasty.tables gp c = dynasty.tablesAt t c := by
      unfold Mechanism.tables; rw [h2]
    refine ⟨t, h2, fun A => ht ▸ R.passes A, fun C hC => ?_⟩
    rw [ht, R.tables]
    simp only [Tables.installed, List.mem_cons, List.not_mem_nil, or_false] at hC ⊢
    rcases hC with rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl]
  · rw [h] at h1; exact absurd h1 (by simp)

/-- The written-out tables accept what the mechanism accepts. -/
theorem run_of_dynasty {gp : FGParams} {c : List (FGBlock gp.n)} (h : dynasty.run gp c ≠ none) :
    ∃ p, run gp c = some p := by
  rcases run_rel gp c with ⟨σ, T, t, h1, -, -⟩ | ⟨-, h2⟩
  · exact ⟨_, h1⟩
  · exact absurd h2 h

/-- The tables of the mechanism are the requests of the installed tables. -/
theorem dynasty_tables_of {gp : FGParams} {c : List (FGBlock gp.n)} {p : ChainState gp.n × Tables}
    (h : run gp c = some p) : dynasty.tables gp c = p.2.installed.map fun T =>
      T.requests.filter fun x => (Valset.Request.decode gp.n x).isSome := by
  rcases run_rel gp c with ⟨σ, T, t, h1, h2, R⟩ | ⟨h1, -⟩
  · obtain rfl := Option.some.inj (h.symm.trans h1)
    unfold Mechanism.tables
    rw [h2]
    exact R.tables
  · rw [h] at h1; exact absurd h1 (by simp)

/-- Transactions that are not requests do not change weights. -/
theorem weightsOf_filter (n : Nat) (H : List Tx) :
    Valset.weightsOf n (H.filter fun x => (Valset.Request.decode n x).isSome) =
      Valset.weightsOf n H := weightsOf_reqs n H

/-- **Dynasties take nothing back.** -/
theorem dynasty_forward : dynasty.Forward := by
  intro gp c s hs
  refine ⟨by simp [dynasty], fun B s' hs' k' hk' => ?_⟩
  rcases run_rel gp c with ⟨σ, T, t, -, h2, R⟩ | ⟨-, h2⟩
  · obtain rfl := Option.some.inj (h2.symm.trans hs)
    unfold Mechanism.run at hs' h2
    rw [List.foldl_append, h2] at hs'
    obtain ⟨σ', -, rfl⟩ := Option.map_eq_some_iff.mp hs'
    change k' ∈ [(t.rotate σ σ').previous, (t.rotate σ σ').current] at hk'
    change ∃ k ∈ [t.previous, t.current], k ≤ k'
    have := R.mono
    rcases rotate_cases T t R.start σ σ' with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at hk' <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk' <;>
      exact ⟨t.previous, by simp, by omega⟩
  · rw [h2] at hs; exact absurd hs (by simp)

end Consensus.Goldilocks.DynastyRule

namespace Consensus.Goldilocks.TableRule
open Model

/-- One table for both sides is more than one table on each side. -/
theorem SharedAccountable.weight {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V]
    [DecidableEq V] {E : Env V} {K : Advert} {M : Mechanism} {N : Host F (pubOf E)} {rho : Run F E}
    {g : O.Id} (h : SharedAccountable K M N rho g) : WeightAccountable K M N rho g :=
  fun u i v j hu hv => (h u i v j hu hv).imp_right fun ⟨H, H', c₁, b, c₂, d₁, e, d₂, _, h⟩ =>
    ⟨H, H', c₁, b, c₂, d₁, e, d₂, trivial, h⟩

end Consensus.Goldilocks.TableRule
end

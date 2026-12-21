module
public import ConsensusLean.Instances.Goldilocks.DynastyRule.Statement
public import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Transition

public section

/-! # Dynasty tables: the rule in the parameters, and three rotations -/

namespace Consensus.Goldilocks.DynastyRule
open FG

variable (gp : FGParams)

/-- Block by block. -/
theorem run_append (c : List (FGBlock gp.n)) (B : FGBlock gp.n) :
    run gp (c ++ [B]) = (run gp c).bind fun s =>
      (({ gp with quorum := s.2.rule } : FGParams).stateTransition s.1 B).map
        fun σ' => (σ', s.2.rotate s.1 σ') := by
  unfold run
  rw [List.foldl_append]
  rfl

/-- The tables do not depend on the rule already in the parameters. -/
theorem run_rule (Q : QuorumRule gp.n) (c : List (FGBlock gp.n)) :
    run { gp with quorum := Q } c = run gp c := by
  induction c using List.reverseRecOn with
  | nil => rfl
  | append_singleton c B ih =>
    have h := run_append { gp with quorum := Q } c B
    rw [ih] at h
    exact h.trans (run_append gp c B).symm

/-- **Parameters that count with their own dynasty rule exist.** -/
theorem quorum_rule (Q : QuorumRule gp.n) : quorum { gp with quorum := Q } = quorum gp := by
  have h : (quorum { gp with quorum := Q }).pass = (quorum gp).pass := by
    funext c A
    unfold quorum
    dsimp only
    have hr := run_rule gp Q c
    rw [hr]
    cases run gp c <;> rfl
  cases h1 : quorum { gp with quorum := Q }
  cases h2 : quorum gp
  simp only [h1, h2] at h
  subst h
  rfl

private theorem run_some_snoc {c : List (FGBlock gp.n)} {B : FGBlock gp.n}
    {p : ChainState gp.n × Tables} (h : run gp (c ++ [B]) = some p) :
    ∃ q : ChainState gp.n × Tables, run gp c = some q ∧
      ({ gp with quorum := q.2.rule } : FGParams).stateTransition q.1 B = some p.1 ∧
      p.2 = q.2.rotate q.1 p.1 := by
  rw [run_append] at h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨q, hq, hσ, rfl⟩

private theorem transition_chain {gp : FGParams} {σ σ' : ChainState gp.n} {B : FGBlock gp.n}
    (h : gp.stateTransition σ B = some σ') : σ'.chain = σ.chain ++ [B] := by
  obtain ⟨-, rfl⟩ := gp.stateTransition_eq_some.mp h
  obtain ⟨F, hF, σ₁, rfl, -, hc⟩ := QuorumStep.heightEvents_cases (gp.quorum.On σ.chain) gp.δt
    { B.atts.foldl ChainState.processAtt { σ with s := B.slot } with
      L := B.root, chain := σ.chain ++ [B] }
  rcases hc with ⟨-, he⟩ | ⟨-, -, he⟩ | ⟨-, -, he⟩ <;> rw [he] <;> rfl

/-- The state of a chain records the chain. -/
theorem run_chain {c : List (FGBlock gp.n)} {p : ChainState gp.n × Tables}
    (h : run gp c = some p) : p.1.chain = c := by
  induction c using List.reverseRecOn generalizing p with
  | nil => cases h; rfl
  | append_singleton c B ih =>
    obtain ⟨q, hq, ht, -⟩ := run_some_snoc gp h
    rw [transition_chain ht, ih hq]

private theorem rotate_cases (T : Tables) {n : Nat} (σ σ' : ChainState n) :
    T.rotate σ σ' = T ∨ T.rotate σ σ' =
      ⟨T.current, T.next, ⟨T.next.index + 1, σ'.L, requests σ'.chain⟩, σ'.s⟩ := by
  unfold Tables.rotate
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- **A table applies a prefix of the chain's requests**, never a selection of them: a replayed
deposit cannot be applied without the exit before it. -/
theorem capture_prefix {c : List (FGBlock gp.n)} {p : ChainState gp.n × Tables}
    (h : run gp c = some p) : p.2.previous.requests <+: requests c ∧
      p.2.current.requests <+: requests c ∧ p.2.next.requests <+: requests c := by
  induction c using List.reverseRecOn generalizing p with
  | nil => cases h; exact ⟨List.nil_prefix, List.nil_prefix, List.nil_prefix⟩
  | append_singleton c B ih =>
    obtain ⟨q, hq, -, hT⟩ := run_some_snoc gp h
    obtain ⟨h1, h2, h3⟩ := ih hq
    have hc : requests c <+: requests (c ++ [B]) := by
      unfold requests; rw [List.flatMap_append]; exact List.prefix_append _ _
    rcases rotate_cases q.2 q.1 p.1 with he | he
    · rw [hT, he]; exact ⟨h1.trans hc, h2.trans hc, h3.trans hc⟩
    · rw [hT, he]
      exact ⟨h2.trans hc, h3.trans hc, (congrArg requests (run_chain gp h)).symm ▸ List.prefix_rfl⟩

/-- **Three rotations install a prefix.** If a chain rotates three times from its block `x` on, both its tables start with every request up to and including `x`, in order. No clock
is involved: this is why three handoff intervals suffice for the deadline. -/
theorem installed_of_three_rotations {a b : List (FGBlock gp.n)} {x : FGBlock gp.n}
    {p q : ChainState gp.n × Tables} (ha : run gp a = some p)
    (hb : run gp (a ++ x :: b) = some q) (h3 : p.2.next.index + 3 ≤ q.2.next.index) :
    ∀ C ∈ q.2.installed, requests (a ++ [x]) <+: C.requests := by
  suffices H : ∀ (b : List (FGBlock gp.n)) (q : ChainState gp.n × Tables),
      run gp (a ++ x :: b) = some q → p.2.next.index ≤ q.2.next.index ∧
      (p.2.next.index + 1 ≤ q.2.next.index → requests (a ++ [x]) <+: q.2.next.requests) ∧
      (p.2.next.index + 2 ≤ q.2.next.index → requests (a ++ [x]) <+: q.2.current.requests) ∧
      (p.2.next.index + 3 ≤ q.2.next.index → requests (a ++ [x]) <+: q.2.previous.requests) by
    obtain ⟨-, -, h2, h1⟩ := H b q hb
    intro C hC
    simp only [Tables.installed, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact h1 h3
    · exact h2 (by omega)
  have step : ∀ (c : List (FGBlock gp.n)) (r q : ChainState gp.n × Tables), run gp c = some q →
      q.2 = r.2 ∨ q.2 = ⟨r.2.current, r.2.next, ⟨r.2.next.index + 1, q.1.L, requests q.1.chain⟩,
        q.1.s⟩ → q.2 = r.2 ∨ (q.2.next.index = r.2.next.index + 1 ∧
          q.2.next.requests = requests c ∧ q.2.current = r.2.next ∧ q.2.previous = r.2.current) := by
    rintro c r q hq (h | h)
    · exact Or.inl h
    · right
      rw [h]
      exact ⟨rfl, congrArg requests (run_chain gp hq), rfl, rfl⟩
  intro b
  induction b using List.reverseRecOn with
  | nil =>
    intro q hq
    obtain ⟨r, hr, -, hT⟩ := run_some_snoc gp hq
    obtain rfl := Option.some.inj (ha.symm.trans hr)
    rcases step _ p q hq (hT ▸ rotate_cases p.2 p.1 q.1) with h | ⟨h1, h2, -, -⟩
    · rw [h]; exact ⟨le_rfl, fun h => by omega, fun h => by omega, fun h => by omega⟩
    · exact ⟨by omega, fun _ => h2 ▸ List.prefix_rfl, fun h => by omega, fun h => by omega⟩
  | append_singleton b y ih =>
    intro q hq
    have he : a ++ x :: (b ++ [y]) = (a ++ x :: b) ++ [y] := by simp
    rw [he] at hq
    obtain ⟨r, hr, -, hT⟩ := run_some_snoc gp hq
    obtain ⟨i0, i1, i2, i3⟩ := ih r hr
    rcases step _ r q hq (hT ▸ rotate_cases r.2 r.1 q.1) with h | ⟨h1, h2, h3, h4⟩
    · rw [h]; exact ⟨i0, i1, i2, i3⟩
    · refine ⟨by omega, fun _ => ?_, fun h => ?_, fun h => ?_⟩
      · rw [h2]
        refine ⟨requests (b ++ [y]), ?_⟩
        unfold requests
        rw [← List.flatMap_append]
        congr 1
        simp
      · rw [h3]; exact i1 (by omega)
      · rw [h4]; exact i2 (by omega)

end Consensus.Goldilocks.DynastyRule
end

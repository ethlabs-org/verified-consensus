module
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Runs
public import ConsensusLean.Instances.Goldilocks.Milestones.TableRule.Statement
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Certificates
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Certificates
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Transition
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section

/-! # Chains that count with a mechanism, whatever the mechanism

`chainState_eq`: the stock machine at the rule of a mechanism computes the chain state of the
mechanism's `run`, so the certificates of any rule apply to it. The rest is what the proofs use of
such a chain and of the tables that test its next block. Blocks do not carry parent links here;
`Unforked` says what the links give: one root names one block on one chain. -/

namespace Consensus.Goldilocks.TableRule
open FG

variable {n : Nat}

/-! ## Quorums -/

section Quorum
variable {M : Mechanism} {gp : FGParams}

/-- A quorum passes every table that tests the next block. After a refused chain there is none. -/
theorem quorum_on (c : List (FGBlock gp.n)) (B : FGBlock gp.n) (A : Finset (Fin gp.n)) :
    (M.quorum gp).On (c ++ [B]) A ↔ Passes (M.tables gp c) A := by
  simp [QuorumRule.On, Mechanism.quorum]

theorem tables_of_run {c : List (FGBlock gp.n)} {p : ChainState gp.n × M.State}
    (h : M.run gp c = some p) : M.tables gp c = M.tablesAt p.2 c := by
  unfold Mechanism.tables; rw [h]

/-- An accepted chain has tables. -/
theorem tables_ne_nil (hM : M.Forward) {c : List (FGBlock gp.n)} (h : M.run gp c ≠ none) :
    M.tables gp c ≠ [] := by
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp h
  rw [tables_of_run hp]
  exact fun h => (hM gp c p hp).1 (List.map_eq_nil_iff.mp h)

/-- Two quorums of one table share a third of its weight. -/
theorem third_shared {w : Weight (Fin n)} {A B : Finset (Fin n)}
    (hA : 2 * total w ≤ 3 * mass w A) (hB : 2 * total w ≤ 3 * mass w B) :
    total w ≤ 3 * mass w (A ∩ B) := by
  have hu : mass w (A ∪ B) + mass w (A ∩ B) = mass w A + mass w B := Finset.sum_union_inter
  have hle : mass w (A ∪ B) ≤ total w :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
  omega

/-- **Healthy**: with less than a third of every table in `F`, everybody else is a quorum. -/
theorem honest_pass {c : List (FGBlock gp.n)} (B : FGBlock gp.n) (h0 : M.tables gp c ≠ [])
    {F : Finset (Fin gp.n)}
    (hF : ∀ H ∈ M.tables gp c, Valset.Below (Valset.weightsOf gp.n H) F (1 / 3)) :
    (M.quorum gp).On (c ++ [B]) (Finset.univ \ F) := by
  refine (quorum_on c B _).mpr ⟨h0, fun H hH => ?_⟩
  obtain ⟨h0, hb⟩ := hF H hH
  have he : mass (Valset.weightsOf gp.n H) (Finset.univ \ F) + mass (Valset.weightsOf gp.n H) F =
      total (Valset.weightsOf gp.n H) := Finset.sum_sdiff (Finset.subset_univ F)
  have h3 : 3 * mass (Valset.weightsOf gp.n H) F < total (Valset.weightsOf gp.n H) := by
    have : (3 : ℚ) * mass (Valset.weightsOf gp.n H) F < total (Valset.weightsOf gp.n H) := by
      linarith
    exact_mod_cast this
  exact ⟨h0, by omega⟩

/-- **Sleepy and outage**: if there is no table, or `F` is short of two thirds in one of them, or
that table has no weight, then `F` is not a quorum. -/
theorem faulty_fail {c : List (FGBlock gp.n)} (B : FGBlock gp.n) {F : Finset (Fin gp.n)}
    (hF : M.tables gp c = [] ∨ ∃ H ∈ M.tables gp c, total (Valset.weightsOf gp.n H) = 0 ∨
      3 * mass (Valset.weightsOf gp.n H) F < 2 * total (Valset.weightsOf gp.n H)) :
    ¬ (M.quorum gp).On (c ++ [B]) F := by
  intro hq
  obtain ⟨h0, h⟩ := (quorum_on c B F).mp hq
  obtain hF | ⟨H, hH, hF⟩ := hF
  · exact h0 hF
  · have := h H hH
    omega

end Quorum

/-! ## Unforked chains -/

/-- On `c` and `d`, a root names one block with one history, and no block has the genesis root. -/
def Unforked (g : Nat) (c d : List (FGBlock n)) : Prop :=
  (∀ B ∈ c ++ d, B.root ≠ g) ∧
  ∀ p B p' B', (p ++ [B] <+: c ∨ p ++ [B] <+: d) → (p' ++ [B'] <+: c ∨ p' ++ [B'] <+: d) →
    B.root = B'.root → p = p' ∧ B = B'

theorem unforked_iff (g : Nat) (c d : List (FGBlock n)) : Unforked g c d ↔
    (∀ B ∈ c ++ d, B.root ≠ g) ∧
    ∀ p B p' B', (p ++ [B] <+: c ∨ p ++ [B] <+: d) → (p' ++ [B'] <+: c ∨ p' ++ [B'] <+: d) →
      B.root = B'.root → p = p' ∧ B = B' := Iff.rfl

theorem Unforked.symm {g : Nat} {c d : List (FGBlock n)} (h : Unforked g c d) : Unforked g d c := by
  rw [unforked_iff] at h ⊢
  exact ⟨fun B hB => h.1 B (by simpa [or_comm] using hB),
    fun p B p' B' hp hp' => h.2 p B p' B' hp.symm hp'.symm⟩

/-- A prefix of one of the chains is unforked with itself. -/
theorem Unforked.left {g : Nat} {c C D : List (FGBlock n)} (h : Unforked g C D) (hc : c <+: C) :
    Unforked g c c := by
  rw [unforked_iff] at h ⊢
  exact ⟨fun B hB => h.1 B (List.mem_append_left _ (hc.subset (by simpa using hB))),
    fun p B p' B' hp hp' => h.2 p B p' B' (Or.inl ((or_self_iff.mp hp).trans hc))
      (Or.inl ((or_self_iff.mp hp').trans hc))⟩

theorem slashable_symm {a b : Att n} (h : slashable a b) : slashable b a := by
  obtain ⟨hv, h₁ | h₂ | h₃⟩ := h
  · exact ⟨hv.symm, Or.inr (Or.inl h₁)⟩
  · exact ⟨hv.symm, Or.inl h₂⟩
  · exact ⟨hv.symm, Or.inr (Or.inr ⟨h₃.1.symm, h₃.2.2.1, h₃.2.1, h₃.2.2.2.symm⟩)⟩

/-- Prefixes of unforked chains are unforked. -/
theorem Unforked.mono {g : Nat} {c d C D : List (FGBlock n)} (h : Unforked g C D) (hc : c <+: C)
    (hd : d <+: D) : Unforked g c d :=
  ⟨fun B hB => h.1 B (List.mem_append.mpr ((List.mem_append.mp hB).imp (hc.subset ·)
      (hd.subset ·))),
    fun p B p' B' hp hp' => h.2 p B p' B' (hp.imp (·.trans hc) (·.trans hd))
      (hp'.imp (·.trans hc) (·.trans hd))⟩

/-! ## The certificates of a chain -/

/-- The parameters that count with the rule of `M`. -/
abbrev counting (M : Mechanism) (gp : FGParams) : FGParams := { gp with quorum := M.quorum gp }

private theorem transition_congr (gp : FGParams) (Q R : QuorumRule gp.n) (σ : ChainState gp.n)
    (B : FGBlock gp.n) (h : Q.On (σ.chain ++ [B]) = R.On (σ.chain ++ [B])) :
    ({ gp with quorum := Q } : FGParams).stateTransition σ B =
      ({ gp with quorum := R } : FGParams).stateTransition σ B := by
  unfold FGParams.stateTransition
  split
  · exact congrArg some (QuorumStep.heightEvents_test_congr h _ _)
  · rfl

variable {M : Mechanism} {gp : FGParams}

/-- The stock machine at the rule of `M` computes the chain state of its run. -/
theorem chainState_eq (M : Mechanism) (gp : FGParams) (c : List (FGBlock gp.n)) :
    (counting M gp).chainState c = (M.run gp c).map (·.1) := by
  induction c using List.reverseRecOn with
  | nil => rfl
  | append_singleton c B ih =>
    unfold FGParams.chainState at ih ⊢
    rw [List.foldl_append, ih, M.run_append]
    cases h : M.run gp c with
    | none => rfl
    | some p =>
      simp only [Option.map_some, List.foldl_cons, List.foldl_nil, Option.bind_some,
        Option.map_map]
      refine (transition_congr gp (M.quorum gp) (M.rule p.2) p.1 B ?_).trans ?_
      · funext A
        rw [M.run_chain gp c p h]
        refine propext ((quorum_on c B A).trans ?_)
        rw [tables_of_run h]
        simp [QuorumRule.On, Mechanism.rule]
      · cases ({ gp with quorum := M.rule p.2 } : FGParams).stateTransition p.1 B <;> rfl

theorem run_counted {c : List (FGBlock gp.n)} {p : ChainState gp.n × M.State}
    (h : M.run gp c = some p) : (counting M gp).chainState c = some p.1 := by
  rw [chainState_eq, h]; rfl

theorem run_of_counted {c : List (FGBlock gp.n)} {σ : ChainState gp.n}
    (h : (counting M gp).chainState c = some σ) : ∃ p, M.run gp c = some p ∧ p.1 = σ := by
  rw [chainState_eq] at h; exact Option.map_eq_some_iff.mp h

/-- One block: the state of the chain without it, and the mechanism's state after it. -/
theorem run_snoc {c : List (FGBlock gp.n)} {B : FGBlock gp.n} {p : ChainState gp.n × M.State}
    (h : M.run gp (c ++ [B]) = some p) : ∃ q, M.run gp c = some q ∧
      (counting M gp).stateTransition q.1 B = some p.1 ∧ p.2 = M.step q.2 q.1 p.1 := by
  have h' := run_counted h
  rw [M.run_append] at h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨σ, -, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [(counting M gp).chainState_append, run_counted hq] at h'
  exact ⟨q, hq, h', rfl⟩

theorem run_slot {c : List (FGBlock gp.n)} {B : FGBlock gp.n} {q p : ChainState gp.n × M.State}
    (hq : M.run gp c = some q) (hp : M.run gp (c ++ [B]) = some p) : q.1.s < p.1.s := by
  obtain ⟨q', hq', hB, -⟩ := run_snoc hp
  obtain rfl := Option.some.inj (hq.symm.trans hq')
  obtain ⟨-, h, h'⟩ := (counting M gp).stateTransition_L_s hB
  omega

theorem requests_concat (c d : List (FGBlock n)) :
    requests (c ++ d) = requests c ++ requests d := by
  unfold requests txs
  rw [List.flatMap_append, List.filter_append]

theorem requests_prefix {c d : List (FGBlock n)} (h : c <+: d) : requests c <+: requests d := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨_, (requests_concat c t).symm⟩

/-- A prefix of an accepted chain is accepted. -/
theorem run_prefix {c d : List (FGBlock gp.n)} {p : ChainState gp.n × M.State} (hc : c <+: d)
    (hp : M.run gp d = some p) : ∃ q, M.run gp c = some q := by
  obtain ⟨t, rfl⟩ := hc
  induction t using List.reverseRecOn generalizing p with
  | nil => exact ⟨p, by rwa [List.append_nil] at hp⟩
  | append_singleton t B ih =>
    rw [← List.append_assoc] at hp
    obtain ⟨r, hr, -⟩ := run_snoc hp
    exact ih hr

/-- The last block of an accepted chain. -/
theorem run_latest {c : List (FGBlock gp.n)} {B : FGBlock gp.n} {p : ChainState gp.n × M.State}
    (h : M.run gp (c ++ [B]) = some p) : p.1.L = B.root ∧ p.1.s = B.slot := by
  obtain ⟨q, -, hB, -⟩ := run_snoc h
  obtain ⟨h1, h2, -⟩ := (counting M gp).stateTransition_L_s hB
  exact ⟨h1, h2⟩

/-- **What a longer chain keeps.** The height, the finalized height and the slot do not fall, and
while the height stays its entry stays. -/
theorem run_between {c d : List (FGBlock gp.n)} {q p : ChainState gp.n × M.State} (hc : c <+: d)
    (hq : M.run gp c = some q) (hp : M.run gp d = some p) :
    q.1.h ≤ p.1.h ∧ q.1.hF ≤ p.1.hF ∧ q.1.s ≤ p.1.s ∧ (q.1.h = p.1.h → q.1.Th = p.1.Th) := by
  obtain ⟨t, rfl⟩ := hc
  induction t using List.reverseRecOn generalizing p with
  | nil =>
    rw [List.append_nil, hq] at hp
    obtain rfl := Option.some.inj hp
    exact ⟨le_rfl, le_rfl, le_rfl, fun _ => rfl⟩
  | append_singleton t B ih =>
    rw [← List.append_assoc] at hp
    obtain ⟨r, hr, hB, -⟩ := run_snoc hp
    obtain ⟨i1, i2, i3, i4⟩ := ih hr
    obtain ⟨h1, -, h3, h4, -⟩ := height_step (counting M gp) _ _ _ B (run_counted hr) hB
    obtain ⟨-, hs, hs'⟩ := (counting M gp).stateTransition_L_s hB
    exact ⟨by omega, by omega, by omega, fun h =>
      (i4 (by omega)).trans (h4 (by omega)).1.symm⟩

/-- Every block of a chain is at most as late as the chain's state. -/
theorem slots_le {c : List (FGBlock gp.n)} {p : ChainState gp.n × M.State}
    (h : M.run gp c = some p) : ∀ B ∈ c, B.slot ≤ p.1.s := by
  intro B hB
  obtain ⟨a, d, rfl⟩ := List.append_of_mem hB
  have ha : a ++ [B] <+: a ++ B :: d := ⟨d, by simp⟩
  obtain ⟨q, hq⟩ := run_prefix ha h
  exact (run_latest hq).2 ▸ (run_between ha hq h).2.2.1

/-- A chain has one entry block for each height. -/
theorem entry_unique {C c e : List (FGBlock gp.n)} {q r : ChainState gp.n × M.State}
    (hc : c <+: C) (he : e <+: C) (hq : M.run gp c = some q) (hr : M.run gp e = some r)
    (hh : q.1.h = r.1.h) : q.1.Th = r.1.Th := by
  rcases List.prefix_or_prefix_of_prefix hc he with h | h
  · exact (run_between h hq hr).2.2.2 hh
  · exact ((run_between h hr hq).2.2.2 hh.symm).symm

/-- `x` is genesis for the chain without blocks, else the root of its last block. -/
def Ends (gp : FGParams) (c : List (FGBlock gp.n)) (x : Nat) : Prop :=
  (c = [] ∧ x = gp.genesis) ∨ ∃ e B, c = e ++ [B] ∧ B.root = x

/-- The prefix whose last block entered the current height. -/
theorem entry_prefix {c : List (FGBlock gp.n)} {p : ChainState gp.n × M.State}
    (h : M.run gp c = some p) : ∃ e q, e <+: c ∧ M.run gp e = some q ∧ q.1.h = p.1.h ∧
      q.1.Th = p.1.Th ∧ Ends gp e p.1.Th := by
  obtain ⟨e, he, σ, hσ, h1, h2, h3⟩ := (counting M gp).exists_entry_prefix (run_counted h)
  obtain ⟨q, hq, rfl⟩ := run_of_counted hσ
  refine ⟨e, q, he, hq, h1, h2, ?_⟩
  rcases List.eq_nil_or_concat e with rfl | ⟨e', B, rfl⟩
  · exact Or.inl ⟨rfl, by simpa [FGParams.roots] using h3.symm⟩
  · refine Or.inr ⟨e', B, by simp, ?_⟩
    simp only [FGParams.roots, List.concat_eq_append, List.map_append, List.map_cons,
      List.map_nil, ← List.cons_append,      List.getLast?_concat] at h3
    exact Option.some.inj h3

theorem ends_snoc (c : List (FGBlock gp.n)) (B : FGBlock gp.n) : Ends gp (c ++ [B]) B.root :=
  Or.inr ⟨c, B, rfl, rfl⟩

/-- A root ends one prefix of two unforked chains. -/
theorem Ends.eq {c d C D : List (FGBlock gp.n)} {x : Nat} (hu : Unforked gp.genesis C D)
    (hc : Ends gp c x) (hd : Ends gp d x) (pc : c <+: C ∨ c <+: D) (pd : d <+: C ∨ d <+: D) :
    c = d := by
  have ng : ∀ {e : List (FGBlock gp.n)} {B : FGBlock gp.n}, (e ++ [B] <+: C ∨ e ++ [B] <+: D) →
      B.root ≠ gp.genesis := fun h => ((unforked_iff _ _ _).mp hu).1 _ (by
    rcases h with h | h
    · exact List.mem_append_left _ (h.subset (by simp))
    · exact List.mem_append_right _ (h.subset (by simp)))
  rcases hc with ⟨rfl, hx⟩ | ⟨e, B, rfl, hB⟩ <;> rcases hd with ⟨rfl, hx'⟩ | ⟨e', B', rfl, hB'⟩
  · rfl
  · exact absurd (hB'.trans hx) (ng pd)
  · exact absurd (hB.trans hx') (ng pc)
  · obtain ⟨rfl, rfl⟩ := ((unforked_iff _ _ _).mp hu).2 _ _ _ _ pc pd (hB.trans hB'.symm); rfl

/-- A root of a chain ends a prefix of it. -/
theorem ends_of_mem {c : List (FGBlock gp.n)} {x : Nat} (h : x ∈ gp.roots c) :
    ∃ e, e <+: c ∧ Ends gp e x := by
  simp only [FGParams.roots, List.mem_cons, List.mem_map] at h
  rcases h with rfl | ⟨B, hB, rfl⟩
  · exact ⟨[], List.nil_prefix, Or.inl ⟨rfl, rfl⟩⟩
  · obtain ⟨p, s, rfl⟩ := List.append_of_mem hB
    exact ⟨p ++ [B], ⟨s, by simp⟩, Or.inr ⟨p, B, rfl, rfl⟩⟩

/-- A finality count on `C` for height `j` and a crossing of height `j` on `D` name one entry. -/
def AgreeAt (M : Mechanism) (gp : FGParams) (C D : List (FGBlock gp.n)) (j : Nat) : Prop :=
  ∀ c B d E x x' S T, c ++ [B] <+: C → d ++ [E] <+: D →
    (counting M gp).FinalizesBy c B j x S → (counting M gp).LeavesBy d E j x' T → x = x'

theorem agreeAt_iff {C D : List (FGBlock gp.n)} {j : Nat} : AgreeAt M gp C D j ↔
    ∀ c B d E x x' S T, c ++ [B] <+: C → d ++ [E] <+: D →
      (counting M gp).FinalizesBy c B j x S → (counting M gp).LeavesBy d E j x' T →
        x = x' := Iff.rfl

theorem AgreeAt.mono {C D c d : List (FGBlock gp.n)} {j : Nat} (h : AgreeAt M gp C D j)
    (hc : c <+: C) (hd : d <+: D) : AgreeAt M gp c d j :=
  fun _ _ _ _ _ _ _ _ h1 h2 => h _ _ _ _ _ _ _ _ (h1.trans hc) (h2.trans hd)

/-- A block that leaves height `j`: the states before and after it, and its quorum. -/
theorem leaves_run {c : List (FGBlock gp.n)} {B : FGBlock gp.n} {j x : Nat}
    {S : Finset (Fin gp.n)} (h : (counting M gp).LeavesBy c B j x S) :
    ∃ p p', M.run gp c = some p ∧ M.run gp (c ++ [B]) = some p' ∧ p.1.h = j ∧ p.1.Th = x ∧
      p'.1.h = j + 1 ∧ p'.1.Th = B.root ∧ (M.quorum gp).On (c ++ [B]) S ∧
      (S = ((counting M gp).counting p.1 B).target ∨
        S = ((counting M gp).counting p.1 B).prog) := by
  have key : ∀ σ σ', (counting M gp).chainState c = some σ →
      (counting M gp).stateTransition σ B = some σ' → σ.h = j → σ'.h = j + 1 → σ.Th = x →
      (M.quorum gp).On (c ++ [B]) S →
      (S = ((counting M gp).counting σ B).target ∨ S = ((counting M gp).counting σ B).prog) →
      ∃ p p', M.run gp c = some p ∧ M.run gp (c ++ [B]) = some p' ∧ p.1.h = j ∧ p.1.Th = x ∧
      p'.1.h = j + 1 ∧ p'.1.Th = B.root ∧ (M.quorum gp).On (c ++ [B]) S ∧
      (S = ((counting M gp).counting p.1 B).target ∨
        S = ((counting M gp).counting p.1 B).prog) := by
    intro σ σ' hσ hσ' hh hh' hT hQ hS
    have h' : (counting M gp).chainState (c ++ [B]) = some σ' := by
      rw [(counting M gp).chainState_append, hσ]; exact hσ'
    obtain ⟨p, hp, rfl⟩ := run_of_counted hσ
    obtain ⟨p', hp', rfl⟩ := run_of_counted h'
    have hs := height_step (counting M gp) _ _ _ B hσ hσ'
    exact ⟨p, p', hp, hp', hh, hT, hh', (hs.2.2.2.2 (by omega)).1, hQ, hS⟩
  rcases h with ⟨σ, σ', hσ, hσ', hQ, hh, hT, hj, hS⟩ | ⟨σ, σ', hσ, hσ', hQ, hh, hT, hh', -, hS⟩
  · refine key σ σ' hσ hσ' hh ?_ hT hQ (Or.inl hS)
    have hs := height_step (counting M gp) _ _ _ B hσ hσ'
    have hi := (chain_invariants (counting M gp) c _ hσ).2.2.1
    rcases hs.1 with h | h
    · have := (hs.2.2.2.1 h).2.2; omega
    · omega
  · exact key σ σ' hσ hσ' hh hh' hT hQ (Or.inr hS)

/-- A block that finalizes `(j, x)`: the state before it, its quorum, and a prefix at height `j`
with the entry `x`. -/
theorem finalizes_run {c : List (FGBlock gp.n)} {B : FGBlock gp.n} {j x : Nat}
    {S : Finset (Fin gp.n)} (h : (counting M gp).FinalizesBy c B j x S) :
    ∃ p, M.run gp c = some p ∧ p.1.hF < j ∧ j < p.1.h ∧ (M.quorum gp).On (c ++ [B]) S ∧
      (j, x) ∈ p.1.pending ∧ S = ((counting M gp).counting p.1 B).fin j ∧
      ∃ e q, e <+: c ∧ M.run gp e = some q ∧ q.1.h = j ∧ q.1.Th = x := by
  obtain ⟨σ, σ', hσ, -, hQ, hp, hS, -, -⟩ := h
  obtain ⟨p, hp', rfl⟩ := run_of_counted hσ
  have hi := chain_invariants (counting M gp) c _ hσ
  have := hi.2.2.2.2.2.2.2.1 _ hp
  obtain ⟨d, D, S', hd, ⟨τ, τ', hτ, -, -, h1, h2, -⟩, -⟩ :=
    ((counting M gp).certified hσ).pending _ hp
  obtain ⟨q, hq, rfl⟩ := run_of_counted hτ
  have h3 := hi.2.2.1
  exact ⟨p, hp', this.1, by dsimp only at this; omega, hQ, hp, hS, d, q,
    (List.prefix_append _ _).trans hd, hq, h1, h2⟩

/-- Finality is below the height. -/
theorem hF_lt {c : List (FGBlock gp.n)} {p : ChainState gp.n × M.State} (h : M.run gp c = some p) :
    p.1.hF < p.1.h :=
  have h := chain_invariants (counting M gp) c _ (run_counted h)
  h.2.1.trans_lt h.2.2.1

end Consensus.Goldilocks.TableRule
end

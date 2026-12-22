module
public import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Certs
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Certificates
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Entry
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Invariants
import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section

/-! # Two chains that agree below a height share a table

A rotation needs a block `x` that the chain finalized since the rotation before
(`rotation_base`). If another chain contains `x` too, both have the same history up to `x`, hence
the same tables there. The table that was current at `x` is still in use on both, if neither has
rotated more than once since (`current_installed`). So two certificates of one height use a common
table if the chains agree on every lower height (`shared_of_agree`). `same_entry`: chains with one
entry block use one rule. -/

namespace Consensus.Goldilocks.DynastyRule
open FG TableRule

variable {n : Nat} {gp : FGParams}

/-- The state of `run`, from the machine that counts with the dynasty rule. -/
theorem run_counted {c : List (FGBlock gp.n)} {p : ChainState gp.n × Tables}
    (h : run gp c = some p) : (counting gp).chainState c = some p.1 := by
  rw [chainState_eq, h]; rfl

theorem run_of_counted {c : List (FGBlock gp.n)} {σ : ChainState gp.n}
    (h : (counting gp).chainState c = some σ) : ∃ p, run gp c = some p ∧ p.1 = σ := by
  rw [chainState_eq] at h; exact Option.map_eq_some_iff.mp h

/-- One block: the state of the chain without it, and the tables after it. -/
theorem run_snoc {c : List (FGBlock gp.n)} {B : FGBlock gp.n} {p : ChainState gp.n × Tables}
    (h : run gp (c ++ [B]) = some p) : ∃ q, run gp c = some q ∧
      (counting gp).stateTransition q.1 B = some p.1 ∧ p.2 = q.2.rotate q.1 p.1 := by
  have h' := run_counted h
  rw [run_append] at h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨σ, -, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [(counting gp).chainState_append, run_counted hq] at h'
  exact ⟨q, hq, h', rfl⟩

/-- **What a longer chain `d` keeps of the tables of its prefix `c`.** The height does not fall, and
while it stays its entry and the tables stay. A rotation starts after the slot of `c`. After one
rotation, the table that was current is the previous one, and the captured one is current. -/
theorem run_between {c d : List (FGBlock gp.n)} {q p : ChainState gp.n × Tables} (hc : c <+: d)
    (hq : run gp c = some q) (hp : run gp d = some p) :
    q.1.h ≤ p.1.h ∧ q.1.hF ≤ p.1.hF ∧ q.1.s ≤ p.1.s ∧
      (q.1.h = p.1.h → q.1.Th = p.1.Th ∧ q.2 = p.2) ∧
      q.2.next.index ≤ p.2.next.index ∧ (q.2 = p.2 ∨ q.1.s < p.2.start) ∧
      (p.2.next.index = q.2.next.index → p.2 = q.2) ∧
      (p.2.next.index = q.2.next.index + 1 →
        p.2.previous = q.2.current ∧ p.2.current = q.2.next) := by
  obtain ⟨t, rfl⟩ := hc
  induction t using List.reverseRecOn generalizing p with
  | nil =>
    rw [List.append_nil, hq] at hp
    obtain rfl := Option.some.inj hp
    exact ⟨le_rfl, le_rfl, le_rfl, fun _ => ⟨rfl, rfl⟩, le_rfl, Or.inl rfl, fun _ => rfl,
      fun h => by omega⟩
  | append_singleton t B ih =>
    rw [← List.append_assoc] at hp
    obtain ⟨r, hr, hB, hT⟩ := run_snoc hp
    obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := ih hr
    obtain ⟨h1, -, h3, h4, -⟩ := height_step (counting gp) _ _ _ B (run_counted hr) hB
    obtain ⟨-, hs, hs'⟩ := (counting gp).stateTransition_L_s hB
    rw [Tables.rotate_eq] at hT
    split_ifs at hT with hrot
    · rw [hT]
      refine ⟨by omega, by omega, by omega, fun h => by omega, by dsimp only; omega,
        Or.inr (by dsimp only; omega),
        fun h => by dsimp only at h; omega, fun h => ?_⟩
      have := i7 (by dsimp only at h; omega)
      rw [this]; exact ⟨rfl, rfl⟩
    · rw [hT]
      refine ⟨by omega, by omega, by omega, fun h => ?_, i5, i6, i7, i8⟩
      have hh := h4 (by omega)
      exact ⟨(i4 (by omega)).1.trans hh.1.symm, (i4 (by omega)).2⟩

/-- The shared table: the table that is current at `c` is still in use on every chain through `c`,
or on the way to `c` at the same height, that has rotated at most once more. -/
theorem current_installed {C c e : List (FGBlock gp.n)} {q r : ChainState gp.n × Tables}
    (hc : c <+: C) (he : e <+: C) (hq : run gp c = some q) (hr : run gp e = some r)
    (hh : q.1.h ≤ r.1.h) (hi : r.2.next.index ≤ q.2.next.index + 1) :
    q.2.current ∈ r.2.installed := by
  rcases List.prefix_or_prefix_of_prefix hc he with h | h
  · obtain ⟨-, -, -, -, h5, -, h7, h8⟩ := run_between h hq hr
    rcases Nat.lt_or_ge q.2.next.index r.2.next.index with hlt | hge
    · rw [← (h8 (by omega)).1]; simp [Tables.installed]
    · rw [h7 (by omega)]; simp [Tables.installed]
  · obtain ⟨h1, -, -, h4, -⟩ := run_between h hr hq
    rw [(h4 (by omega)).2]; simp [Tables.installed]

/-- A chain has one entry block for each height. -/
theorem entry_unique {C c e : List (FGBlock gp.n)} {q r : ChainState gp.n × Tables}
    (hc : c <+: C) (he : e <+: C) (hq : run gp c = some q) (hr : run gp e = some r)
    (hh : q.1.h = r.1.h) : q.1.Th = r.1.Th := by
  rcases List.prefix_or_prefix_of_prefix hc he with h | h
  · exact ((run_between h hq hr).2.2.2.1 hh).1
  · exact ((run_between h hr hq).2.2.2.1 hh.symm).1.symm

/-- `x` is genesis for the chain without blocks, else the root of its last block. -/
def Ends (gp : FGParams) (c : List (FGBlock gp.n)) (x : Nat) : Prop :=
  (c = [] ∧ x = gp.genesis) ∨ ∃ e B, c = e ++ [B] ∧ B.root = x

/-- The prefix whose last block entered the current height. -/
theorem entry_prefix {c : List (FGBlock gp.n)} {p : ChainState gp.n × Tables}
    (h : run gp c = some p) : ∃ e q, e <+: c ∧ run gp e = some q ∧ q.1.h = p.1.h ∧
      q.1.Th = p.1.Th ∧ q.2 = p.2 ∧ Ends gp e p.1.Th := by
  obtain ⟨e, he, σ, hσ, h1, h2, h3⟩ := (counting gp).exists_entry_prefix (run_counted h)
  obtain ⟨q, hq, rfl⟩ := run_of_counted hσ
  refine ⟨e, q, he, hq, h1, h2, ((run_between (gp := gp) he hq h).2.2.2.1 h1).2, ?_⟩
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

private theorem slotOf_ends {c e : List (FGBlock gp.n)} {q : ChainState gp.n × Tables} {x : Nat}
    (hu : Unforked gp.genesis c c) (he : e <+: c) (hx : Ends gp e x) (hq : run gp e = some q) :
    slotOf c x ≤ q.1.s := by
  unfold slotOf
  cases h : c.reverse.find? fun B => B.root = x with
  | none => simp
  | some B =>
    have hB := List.mem_reverse.mp (List.mem_of_find?_eq_some h)
    have hr : B.root = x := by simpa using List.find?_some h
    obtain ⟨p, s, rfl⟩ := List.append_of_mem hB
    have hp : p ++ [B] <+: p ++ B :: s := ⟨s, by simp⟩
    obtain rfl := hx.eq hu (Or.inr ⟨p, B, rfl, hr⟩) (Or.inl he) (Or.inl hp)
    obtain ⟨r, -, hB', -⟩ := run_snoc hq
    exact ((counting gp).stateTransition_L_s hB').2.1.ge

/-- **What a rotation rests on.** Unless a chain never rotated, it finalized a block `x` such that
the chain up to `x` had made one rotation fewer. That is the prefix `e`; without a rotation it is
the empty chain. -/
theorem rotation_base {c : List (FGBlock gp.n)} {p : ChainState gp.n × Tables}
    (h : run gp c = some p) (hu : Unforked gp.genesis c c) :
    ∃ e q, e <+: c ∧ run gp e = some q ∧ p.2.next.index ≤ q.2.next.index + 1 ∧
      (e = [] ∨ ∃ d D S, d ++ [D] <+: c ∧ (counting gp).FinalizesBy d D q.1.h q.1.Th S ∧
        Ends gp e q.1.Th ∧ q.1.h ≤ p.1.hF) := by
  induction c using List.reverseRecOn generalizing p with
  | nil => exact ⟨[], p, List.prefix_rfl, h, by omega, Or.inl rfl⟩
  | append_singleton c B ih =>
    obtain ⟨r, hr, hB, hT⟩ := run_snoc h
    have hcc : c <+: c ++ [B] := List.prefix_append _ _
    rw [Tables.rotate_eq] at hT
    split_ifs at hT with hrot
    · have C := (counting gp).certified (run_counted h)
      obtain ⟨d, D, S, hd, hS, -⟩ := C.final hrot.2.1
      obtain ⟨d', D', S', hd', ⟨σ, σ', hσ, -, -, hh, hTh, -⟩, -⟩ := C.final_justified hrot.2.1
      obtain ⟨u, hu', rfl⟩ := run_of_counted hσ
      obtain ⟨e, q, he, hq, q1, q2, -, q4⟩ := entry_prefix hu'
      have hd'' : d' <+: c := by
        obtain ⟨t, ht⟩ := hd'
        rcases List.eq_nil_or_concat t with rfl | ⟨t, X, rfl⟩
        · rw [List.append_nil] at ht; exact (List.append_inj' ht rfl).1 ▸ List.prefix_rfl
        · refine ⟨D' :: t, ?_⟩
          rw [List.concat_eq_append, ← List.append_assoc] at ht
          have := (List.append_inj' ht rfl).1
          simpa using this
      have hec := he.trans hd''
      have hs := slotOf_ends hu (hec.trans hcc) q4 hq
      rw [run_chain gp h] at hrot
      rw [hTh] at hs
      have hE := (run_between hec hq hr).2.2.2.2.2.1.resolve_right (by omega)
      refine ⟨e, q, hec.trans hcc, hq, by rw [hT, hE], Or.inr ⟨d, D, S, hd, ?_, ?_, ?_⟩⟩
      · rw [q1, q2, hh, hTh]; exact hS
      · rw [q2]; exact q4
      · omega
    · obtain ⟨e, q, he, hq, hi, hx⟩ := ih hr (hu.left hcc)
      refine ⟨e, q, he.trans hcc, hq, by rw [hT]; exact hi, hx.imp_right ?_⟩
      rintro ⟨d, D, S, hd, hS, hE, hF⟩
      exact ⟨d, D, S, hd.trans hcc, hS, hE, hF.trans (run_between hcc hr h).2.1⟩

/-- A finality count on `C` for height `j` and a crossing of height `j` on `D` name one entry. -/
def AgreeAt (gp : FGParams) (C D : List (FGBlock gp.n)) (j : Nat) : Prop :=
  ∀ c B d E x x' S T, c ++ [B] <+: C → d ++ [E] <+: D →
    (counting gp).FinalizesBy c B j x S → (counting gp).LeavesBy d E j x' T → x = x'

theorem agreeAt_iff {C D : List (FGBlock gp.n)} {j : Nat} : AgreeAt gp C D j ↔
    ∀ c B d E x x' S T, c ++ [B] <+: C → d ++ [E] <+: D →
      (counting gp).FinalizesBy c B j x S → (counting gp).LeavesBy d E j x' T → x = x' := Iff.rfl

/-- **Two chains share a table** as long as they agree below. `c` has rotated at least as often as
`d`, and what `C` finalizes below height `j` is the entry that `D` leaves. Then the chain up to one
block is a prefix of both, and the table that was current there is still in use on both. -/
theorem shared_table {C D c d : List (FGBlock gp.n)} {p r : ChainState gp.n × Tables} {j : Nat}
    (hu : Unforked gp.genesis C D) (pc : c <+: C) (pd : d <+: D) (hc : run gp c = some p)
    (hd : run gp d = some r) (hF : p.1.hF < j) (hj : j ≤ r.1.h)
    (ih : ∀ i < j, AgreeAt gp C D i) :
    ∃ e q, e <+: c ∧ e <+: d ∧ run gp e = some q ∧ (q.1.h < j ∨ q.1.h = 1) ∧
      p.2.next.index ≤ q.2.next.index + 1 := by
  obtain ⟨e, q, he, hq, hi, hx⟩ := rotation_base hc (hu.left pc)
  rcases hx with rfl | ⟨c₀, B₀, S, h₀, hS, hE, hh⟩
  · refine ⟨[], q, he, List.nil_prefix, hq, Or.inr ?_, hi⟩
    rw [run_nil] at hq; cases hq; rfl
  · have h1 := (chain_invariants (counting gp) e _ (run_counted hq)).1
    obtain ⟨d₀, E₀, x', T, h₀', hT, hx', -⟩ :=
      ((counting gp).certified (run_counted hd)).leaves q.1.h h1 (by omega)
    obtain rfl := ih _ (by omega) _ _ _ _ _ _ _ _ (h₀.trans pc) (h₀'.trans pd) hS hT
    obtain ⟨e', he', hE'⟩ := ends_of_mem hx'
    obtain rfl := hE.eq hu hE' (Or.inl (he.trans pc)) (Or.inr (he'.trans pd))
    exact ⟨e, q, he, he', hq, Or.inl (by omega), hi⟩

/-- A block that leaves height `j`: the states before and after it, and its quorum. -/
theorem leaves_run {c : List (FGBlock gp.n)} {B : FGBlock gp.n} {j x : Nat}
    {S : Finset (Fin gp.n)} (h : (counting gp).LeavesBy c B j x S) :
    ∃ p p', run gp c = some p ∧ run gp (c ++ [B]) = some p' ∧ p.1.h = j ∧ p.1.Th = x ∧
      p'.1.h = j + 1 ∧ p'.1.Th = B.root ∧ (quorum gp).On c S ∧
      (S = ((counting gp).counting p.1 B).target ∨ S = ((counting gp).counting p.1 B).prog) := by
  have key : ∀ σ σ', (counting gp).chainState c = some σ →
      (counting gp).stateTransition σ B = some σ' → σ.h = j → σ'.h = j + 1 → σ.Th = x →
      (quorum gp).On c S →
      (S = ((counting gp).counting σ B).target ∨ S = ((counting gp).counting σ B).prog) →
      ∃ p p', run gp c = some p ∧ run gp (c ++ [B]) = some p' ∧ p.1.h = j ∧ p.1.Th = x ∧
      p'.1.h = j + 1 ∧ p'.1.Th = B.root ∧ (quorum gp).On c S ∧
      (S = ((counting gp).counting p.1 B).target ∨ S = ((counting gp).counting p.1 B).prog) := by
    intro σ σ' hσ hσ' hh hh' hT hQ hS
    have h' : (counting gp).chainState (c ++ [B]) = some σ' := by
      rw [(counting gp).chainState_append, hσ]; exact hσ'
    obtain ⟨p, hp, rfl⟩ := run_of_counted hσ
    obtain ⟨p', hp', rfl⟩ := run_of_counted h'
    have hs := height_step (counting gp) _ _ _ B hσ hσ'
    exact ⟨p, p', hp, hp', hh, hT, hh', (hs.2.2.2.2 (by omega)).1, hQ, hS⟩
  rcases h with ⟨σ, σ', hσ, hσ', hQ, hh, hT, hj, hS⟩ | ⟨σ, σ', hσ, hσ', hQ, hh, hT, hh', -, hS⟩
  · refine key σ σ' hσ hσ' hh ?_ hT hQ (Or.inl hS)
    have hs := height_step (counting gp) _ _ _ B hσ hσ'
    have hi := (chain_invariants (counting gp) c _ hσ).2.2.1
    rcases hs.1 with h | h
    · have := (hs.2.2.2.1 h).2.2; omega
    · omega
  · exact key σ σ' hσ hσ' hh hh' hT hQ (Or.inr hS)

/-- A block that finalizes `(j, x)`: the state before it, its quorum, and a prefix at height `j`
with the entry `x`. -/
theorem finalizes_run {c : List (FGBlock gp.n)} {B : FGBlock gp.n} {j x : Nat}
    {S : Finset (Fin gp.n)} (h : (counting gp).FinalizesBy c B j x S) :
    ∃ p, run gp c = some p ∧ p.1.hF < j ∧ j < p.1.h ∧ (quorum gp).On c S ∧
      (j, x) ∈ p.1.pending ∧ S = ((counting gp).counting p.1 B).fin j ∧
      ∃ e q, e <+: c ∧ run gp e = some q ∧ q.1.h = j ∧ q.1.Th = x := by
  obtain ⟨σ, σ', hσ, -, hQ, hp, hS, -, -⟩ := h
  obtain ⟨p, hp', rfl⟩ := run_of_counted hσ
  have hi := chain_invariants (counting gp) c _ hσ
  have := hi.2.2.2.2.2.2.2.1 _ hp
  obtain ⟨d, D, S', hd, ⟨τ, τ', hτ, -, -, h1, h2, -⟩, -⟩ :=
    ((counting gp).certified hσ).pending _ hp
  obtain ⟨q, hq, rfl⟩ := run_of_counted hτ
  have h3 := hi.2.2.1
  exact ⟨p, hp', this.1, by dsimp only at this; omega, hQ, hp, hS, d, q,
    (List.prefix_append _ _).trans hd, hq, h1, h2⟩

/-- Finality is below the height. -/
theorem hF_lt {c : List (FGBlock gp.n)} {p : ChainState gp.n × Tables} (h : run gp c = some p) :
    p.1.hF < p.1.h :=
  have h := chain_invariants (counting gp) c _ (run_counted h)
  h.2.1.trans_lt h.2.2.1

/-- `shared_table`, whichever chain has rotated further. -/
theorem shared_prefix {C D c d : List (FGBlock gp.n)} {p r : ChainState gp.n × Tables} {j : Nat}
    (hu : Unforked gp.genesis C D) (pc : c <+: C) (pd : d <+: D) (hc : run gp c = some p)
    (hd : run gp d = some r) (h1 : p.1.hF < j) (h2 : j ≤ p.1.h) (h3 : r.1.hF < j) (h4 : j ≤ r.1.h)
    (ih : ∀ i < j, AgreeAt gp C D i) (ih' : ∀ i < j, AgreeAt gp D C i) :
    ∃ e q, e <+: c ∧ e <+: d ∧ run gp e = some q ∧ (q.1.h < j ∨ q.1.h = 1) ∧
      p.2.next.index ≤ q.2.next.index + 1 ∧ r.2.next.index ≤ q.2.next.index + 1 := by
  rcases Nat.le_total r.2.next.index p.2.next.index with hle | hle
  · obtain ⟨e, q, e1, e2, hq, h, hi⟩ := shared_table hu pc pd hc hd h1 h4 ih
    exact ⟨e, q, e1, e2, hq, h, hi, hle.trans hi⟩
  · obtain ⟨e, q, e1, e2, hq, h, hi⟩ := shared_table hu.symm pd pc hd hc h3 h2 ih'
    exact ⟨e, q, e2, e1, hq, h, hle.trans hi, hi⟩

/-- **Two certificates of one height use one table**, if the chains agree below. -/
theorem shared_of_agree {C D c d : List (FGBlock gp.n)} {p r : ChainState gp.n × Tables} {j : Nat}
    (hu : Unforked gp.genesis C D) (pc : c <+: C) (pd : d <+: D) (hc : run gp c = some p)
    (hd : run gp d = some r) (h1 : p.1.hF < j) (h2 : j ≤ p.1.h) (h3 : r.1.hF < j) (h4 : j ≤ r.1.h)
    (ih : ∀ i < j, AgreeAt gp C D i) (ih' : ∀ i < j, AgreeAt gp D C i) :
    ∃ H, H ∈ p.2.installed ∧ H ∈ r.2.installed := by
  obtain ⟨e, q, e1, e2, hq, -, i1, i2⟩ := shared_prefix hu pc pd hc hd h1 h2 h3 h4 ih ih'
  exact ⟨_, current_installed e1 List.prefix_rfl hq hc (run_between e1 hq hc).1 i1,
    current_installed e2 List.prefix_rfl hq hd (run_between e2 hq hd).1 i2⟩

/-- **One entry, one test** (`SameEntry`): chains at one height whose height was entered by the
same block are tested with the same tables. A block that keeps the height is a special case. -/
theorem same_entry (gp : FGParams) {c d : List (FGBlock gp.n)} {p q : ChainState gp.n × Tables}
    (hc : run gp c = some p) (hd : run gp d = some q) (hu : Unforked gp.genesis c d)
    (_hh : p.1.h = q.1.h) (hT : p.1.Th = q.1.Th) (A : Finset (Fin gp.n)) :
    (quorum gp).On c A ↔ (quorum gp).On d A := by
  obtain ⟨e, u, he, h1, -, -, h2, hE⟩ := entry_prefix hc
  obtain ⟨e', u', he', h1', -, -, h2', hE'⟩ := entry_prefix hd
  obtain rfl := hE.eq hu (hT ▸ hE') (Or.inl he) (Or.inr he')
  obtain rfl := Option.some.inj (h1.symm.trans h1')
  rw [quorum_on gp hc, quorum_on gp hd, ← h2, ← h2']

end Consensus.Goldilocks.DynastyRule
end

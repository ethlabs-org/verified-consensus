module
public import ConsensusLean.Instances.Goldilocks.DynastyRule.Spec
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Chains
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Certificates
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants

public section

/-! # What the proofs ask of a policy

A policy is a `Mechanism`: a way in which the validator set changes. Two properties, both about
chains alone, give every guarantee of `Spec/Dynamic` for a protocol that hosts a Goldilocks node:

* `Mechanism.HandsOver`: a policy takes nothing back, its tables change only with the height, and
  two chains that agree below a height share a table there;
* `Mechanism.Settles k`: after `k` rounds of fresh finality every table applies a request.

`Mechanism.Marked` helps to prove both. It is about policies whose state remembers the slot of its
last change. -/

namespace Consensus.Goldilocks.TableRule
open FG DynastyRule

/-- **A policy hands over**: this is all that accountability and the regimes use of it. -/
structure Mechanism.HandsOver (M : Mechanism) : Prop where
  forward : M.Forward
  /-- The tables stay while the height does. -/
  steady : ∀ (gp : FGParams) (c : List (FGBlock gp.n)) B p q, M.run gp c = some p →
    M.run gp (c ++ [B]) = some q → p.1.h = q.1.h → M.tables gp (c ++ [B]) = M.tables gp c
  /-- Two chains that have both reached height `j`, have finalized nothing there and agree on every
  lower height share a table. Both use it from height `j - 1` on. -/
  shared : ∀ (gp : FGParams) (c d : List (FGBlock gp.n)) p r j, Unforked gp.genesis c d →
    M.run gp c = some p → M.run gp d = some r → p.1.hF < j → j ≤ p.1.h → r.1.hF < j → j ≤ r.1.h →
    (∀ i < j, AgreeAt M gp c d i) → (∀ i < j, AgreeAt M gp d c i) →
    ∃ H, ∀ e t, (e <+: c ∨ e <+: d) → M.run gp e = some t → j ≤ t.1.h + 1 → H ∈ M.tables gp e

/-- `Handoffs M gp c k d`: the chain `d` extends `c` by `k` rounds of fresh finality. A round ends
with a block that advances the height, at which the chain has finalized a block proposed after the
round before ended. -/
inductive Handoffs (M : Mechanism) (gp : FGParams) (c : List (FGBlock gp.n)) :
    Nat → List (FGBlock gp.n) → Prop
  | zero : Handoffs M gp c 0 c
  | round {k d a Z s p q} : Handoffs M gp c k d → M.run gp d = some s → d <+: a →
      M.run gp a = some p → M.run gp (a ++ [Z]) = some q → p.1.h < q.1.h → 0 < q.1.hF →
      s.1.s < slotOf (a ++ [Z]) q.1.F → Handoffs M gp c (k + 1) (a ++ [Z])

theorem Handoffs.prefix {M : Mechanism} {gp : FGParams} {c d : List (FGBlock gp.n)} {k : Nat}
    (h : Handoffs M gp c k d) : c <+: d := by
  induction h with
  | zero => exact List.prefix_rfl
  | round _ _ h1 _ _ _ _ _ ih => exact (ih.trans h1).trans (List.prefix_append _ _)

/-- **A policy settles in `k` rounds**: then every table applies all requests of the chain on which
the rounds began, in order and before any other. -/
def Mechanism.Settles (M : Mechanism) (k : Nat) : Prop :=
  ∀ (gp : FGParams) (c d h : List (FGBlock gp.n)), Handoffs M gp c k d → d <+: h →
    M.run gp h ≠ none → ∀ H ∈ M.tables gp h, requests c <+: H

theorem Mechanism.settles_iff {M : Mechanism} {k : Nat} : M.Settles k ↔
    ∀ (gp : FGParams) (c d h : List (FGBlock gp.n)), Handoffs M gp c k d → d <+: h →
      M.run gp h ≠ none → ∀ H ∈ M.tables gp h, requests c <+: H := Iff.rfl

/-! ## The tables of a policy that hands over -/

section HandsOver
variable {M : Mechanism} {gp : FGParams}

theorem tables_eq_of_height (steady : ∀ (c : List (FGBlock gp.n)) B p q, M.run gp c = some p →
      M.run gp (c ++ [B]) = some q → p.1.h = q.1.h → M.tables gp (c ++ [B]) = M.tables gp c)
    {c d : List (FGBlock gp.n)} {q p : ChainState gp.n × M.State} (hc : c <+: d)
    (hq : M.run gp c = some q) (hp : M.run gp d = some p) (hh : q.1.h = p.1.h) :
    M.tables gp c = M.tables gp d := by
  obtain ⟨t, rfl⟩ := hc
  induction t using List.reverseRecOn generalizing p with
  | nil => rw [List.append_nil]
  | append_singleton t B ih =>
    rw [← List.append_assoc] at hp ⊢
    obtain ⟨r, hr, -⟩ := run_snoc hp
    have h1 := (run_between (List.prefix_append c t) hq hr).1
    have h2 := (run_between (List.prefix_append (c ++ t) [B]) hr hp).1
    rw [steady _ B r p hr hp (by omega)]
    exact ih (by omega) hr

theorem Mechanism.HandsOver.tables_eq (hM : M.HandsOver) {c d : List (FGBlock gp.n)}
    {q p : ChainState gp.n × M.State} (hc : c <+: d) (hq : M.run gp c = some q)
    (hp : M.run gp d = some p) (hh : q.1.h = p.1.h) : M.tables gp c = M.tables gp d :=
  tables_eq_of_height (hM.steady gp) hc hq hp hh

/-- **One entry, one test** (`SameEntry`): chains at one height whose height was entered by the
same block are tested with the same tables. A block that keeps the height is a special case. -/
theorem Mechanism.HandsOver.same_entry (hM : M.HandsOver) {c d : List (FGBlock gp.n)}
    {p q : ChainState gp.n × M.State} (hc : M.run gp c = some p) (hd : M.run gp d = some q)
    (hu : Unforked gp.genesis c d) (hT : p.1.Th = q.1.Th) (A : Finset (Fin gp.n))
    (B B' : FGBlock gp.n) : (M.quorum gp).On (c ++ [B]) A ↔ (M.quorum gp).On (d ++ [B']) A := by
  obtain ⟨e, u, he, h1, h2, -, hE⟩ := entry_prefix hc
  obtain ⟨e', u', he', h1', h2', -, hE'⟩ := entry_prefix hd
  obtain rfl := hE.eq hu (hT ▸ hE') (Or.inl he) (Or.inr he')
  rw [quorum_on, quorum_on, ← hM.tables_eq he h1 hc h2, ← hM.tables_eq he' h1' hd h2']

end HandsOver

/-! ## Policies that remember the slot of their last change -/

/-- The state of a policy changes only with the height, and `mark` is the slot of the block at which
it last changed. -/
structure Mechanism.Marked (M : Mechanism) (mark : M.State → Nat) : Prop where
  start : mark M.start = 0
  step : ∀ {n} s (σ σ' : ChainState n), M.step s σ σ' = s ∨
    σ.h < σ'.h ∧ mark (M.step s σ σ') = σ'.s

section Marked
variable {M : Mechanism} {mark : M.State → Nat} {gp : FGParams}

/-- One block changes nothing, or it advances the height and marks its slot. -/
theorem Mechanism.Marked.snoc (hM : M.Marked mark) {c : List (FGBlock gp.n)} {B : FGBlock gp.n}
    {q : ChainState gp.n × M.State} (h : M.run gp (c ++ [B]) = some q) : ∃ p, M.run gp c = some p ∧
      q.2 = M.step p.2 p.1 q.1 ∧ p.1.s < q.1.s ∧
      (q.2 = p.2 ∨ p.1.h < q.1.h ∧ mark q.2 = q.1.s) := by
  obtain ⟨p, hp, -, he⟩ := run_snoc h
  exact ⟨p, hp, he, run_slot hp h, he ▸ hM.step p.2 p.1 q.1⟩

theorem Mechanism.Marked.mark_le (hM : M.Marked mark) {c : List (FGBlock gp.n)} :
    ∀ {p : ChainState gp.n × M.State}, M.run gp c = some p → mark p.2 ≤ p.1.s := by
  induction c using List.reverseRecOn with
  | nil => intro p h; cases h; exact hM.start.le
  | append_singleton c B ih =>
    intro q h
    obtain ⟨p, hp, -, hs, he | he⟩ := hM.snoc h
    · rw [he]; exact (ih hp).trans hs.le
    · exact he.2.le

/-- How often the state changed along a chain. -/
noncomputable def turns (M : Mechanism) (gp : FGParams) (c : List (FGBlock gp.n)) : Nat :=
  open Classical in (List.range c.length).countP fun i =>
    (M.run gp (c.take i)).map (·.2) ≠ (M.run gp (c.take (i + 1))).map (·.2)

private theorem turns_concat {c : List (FGBlock gp.n)} {B : FGBlock gp.n}
    {p q : ChainState gp.n × M.State} (hp : M.run gp c = some p)
    (hq : M.run gp (c ++ [B]) = some q) :
    (q.2 = p.2 → turns M gp (c ++ [B]) = turns M gp c) ∧
      (q.2 ≠ p.2 → turns M gp (c ++ [B]) = turns M gp c + 1) := by
  classical
  have e : turns M gp (c ++ [B]) = turns M gp c + if p.2 ≠ q.2 then 1 else 0 := by
    unfold turns
    rw [List.length_append, List.length_singleton, List.range_succ, List.countP_append]
    congr 1
    · refine List.countP_congr fun i hi => ?_
      have := List.mem_range.mp hi
      rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
    · rw [List.countP_singleton, List.take_left' rfl,
        List.take_of_length_le (by simp), hp, hq]
      simp
  exact ⟨fun h => by rw [e, h]; simp, fun h => by rw [e, ite_eq_left (Ne.symm h)]⟩

theorem turns_mono {c d : List (FGBlock gp.n)} (hc : c <+: d) (hd : M.run gp d ≠ none) :
    turns M gp c ≤ turns M gp d := by
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hd
  obtain ⟨t, rfl⟩ := hc
  induction t using List.reverseRecOn generalizing p with
  | nil => rw [List.append_nil]
  | append_singleton t B ih =>
    rw [← List.append_assoc] at hd hp ⊢
    obtain ⟨r, hr, -⟩ := run_snoc hp
    refine (ih r (by rw [hr]; exact Option.some_ne_none _) hr).trans ?_
    by_cases h : p.2 = r.2
    · exact ((turns_concat hr hp).1 h).ge
    · rw [(turns_concat hr hp).2 h]; exact Nat.le_succ _

/-- Between two chains the state stays, or it last changed after the shorter one, at a block that
advanced the height. -/
theorem Mechanism.Marked.between (hM : M.Marked mark) {c d : List (FGBlock gp.n)}
    {p q : ChainState gp.n × M.State} (hc : c <+: d) (hp : M.run gp c = some p)
    (hq : M.run gp d = some q) : turns M gp d = turns M gp c ∧ q.2 = p.2 ∨
      p.1.s < mark q.2 ∧ ∃ a B r t, c <+: a ∧ a ++ [B] <+: d ∧ M.run gp a = some r ∧
        M.run gp (a ++ [B]) = some t ∧ t.2 = q.2 ∧ t.2 = M.step r.2 r.1 t.1 ∧ t.2 ≠ r.2 ∧
        turns M gp d = turns M gp a + 1 := by
  obtain ⟨t, rfl⟩ := hc
  induction t using List.reverseRecOn generalizing q with
  | nil =>
    rw [List.append_nil, hp] at hq
    exact Or.inl ⟨by rw [List.append_nil], (congrArg Prod.snd (Option.some.inj hq)).symm⟩
  | append_singleton t B ih =>
    rw [← List.append_assoc] at hq ⊢
    obtain ⟨r, hr, he, hs, hk⟩ := hM.snoc hq
    have hle := run_between (List.prefix_append c t) hp hr
    by_cases hsame : q.2 = r.2
    · rw [hsame, (turns_concat hr hq).1 hsame]
      exact (ih hr).imp_right fun ⟨h2, a, D, u, v, h4, h5, h⟩ => ⟨h2, a, D, u, v,
        h4, h5.trans (List.prefix_append _ _), h⟩
    · obtain ⟨h1, h2⟩ := hk.resolve_left hsame
      exact Or.inr ⟨by omega, _, B, r, q, List.prefix_append _ _, List.prefix_rfl, hr, hq,
        rfl, he, hsame, (turns_concat hr hq).2 hsame⟩

/-- After at most one change the state is the same, or one step away. -/
theorem Mechanism.Marked.within_one (hM : M.Marked mark) {c d : List (FGBlock gp.n)}
    {p q : ChainState gp.n × M.State} (hc : c <+: d) (hp : M.run gp c = some p)
    (hq : M.run gp d = some q) (h : turns M gp d ≤ turns M gp c + 1) :
    q.2 = p.2 ∨ ∃ σ σ' : ChainState gp.n, q.2 = M.step p.2 σ σ' ∧ q.2 ≠ p.2 := by
  rcases hM.between hc hp hq with h1 | ⟨-, a, B, r, t, ha, -, hr, -, h2, h3, h4, h5⟩
  · exact Or.inl h1.2
  have h6 := ((hM.between ha hp hr).resolve_right fun ⟨_, a', _, _, _, h', _, hx, _, _, _, _, h7⟩ =>
    by have := turns_mono h' (M := M) (gp := gp) (by rw [hx]; exact Option.some_ne_none _)
       omega).2
  rw [← h2, ← h6]
  exact Or.inr ⟨_, _, h3, h4⟩

/-- After at most two changes the state is the same, or one or two steps away. -/
theorem Mechanism.Marked.within_two (hM : M.Marked mark) {c d : List (FGBlock gp.n)}
    {p q : ChainState gp.n × M.State} (hc : c <+: d) (hp : M.run gp c = some p)
    (hq : M.run gp d = some q) (h : turns M gp d ≤ turns M gp c + 2) :
    q.2 = p.2 ∨ ∃ (s : M.State) (σ σ' : ChainState gp.n), q.2 = M.step s σ σ' ∧ q.2 ≠ s ∧
      (s = p.2 ∨ ∃ τ τ' : ChainState gp.n, s = M.step p.2 τ τ' ∧ s ≠ p.2) := by
  rcases hM.between hc hp hq with h1 | ⟨-, a, B, r, t, ha, -, hr, -, h2, h3, h4, h5⟩
  · exact Or.inl h1.2
  exact Or.inr ⟨r.2, _, _, h2 ▸ h3, h2 ▸ h4, hM.within_one ha hp hr (by omega)⟩

/-- The counts of a policy never exceed the requests of the chain. -/
def Mechanism.Counts (M : Mechanism) : Prop := ∀ (gp : FGParams) (c : List (FGBlock gp.n)) p,
  M.run gp c = some p → ∀ k ∈ M.applied p.2, k ≤ (requests c).length

theorem Mechanism.counts_iff : M.Counts ↔ ∀ (gp : FGParams) (c : List (FGBlock gp.n)) p,
    M.run gp c = some p → ∀ k ∈ M.applied p.2, k ≤ (requests c).length := Iff.rfl

/-- A table of a prefix is a table of the chain that still applies as many requests. -/
theorem table_mem {e d : List (FGBlock gp.n)} {p : ChainState gp.n × M.State} (he : e <+: d)
    (hp : M.run gp d = some p) {k : Nat} (hk : k ∈ M.applied p.2) (hl : k ≤ (requests e).length) :
    (requests e).take k ∈ M.tables gp d := by
  obtain ⟨t, rfl⟩ := he
  rw [tables_of_run hp]
  refine List.mem_map.mpr ⟨k, hk, ?_⟩
  rw [requests_concat, List.take_append_of_le_length hl]

theorem Mechanism.Marked.steady (hM : M.Marked mark) (hK : M.Counts)
    (gp : FGParams) (c : List (FGBlock gp.n)) (B) (p q) (hp : M.run gp c = some p)
    (hq : M.run gp (c ++ [B]) = some q) (hh : p.1.h = q.1.h) :
    M.tables gp (c ++ [B]) = M.tables gp c := by
  obtain ⟨p', hp', -, -, h⟩ := hM.snoc hq
  obtain rfl := Option.some.inj (hp.symm.trans hp')
  have he : q.2 = p.2 := h.resolve_right fun h => by omega
  rw [tables_of_run hp, tables_of_run hq, he]
  refine List.map_congr_left fun k hk => ?_
  rw [requests_concat, List.take_append_of_le_length (hK gp c p hp k hk)]

private theorem slotOf_ends {c e : List (FGBlock gp.n)} {q : ChainState gp.n × M.State} {x : Nat}
    (hu : Unforked gp.genesis c c) (he : e <+: c) (hx : Ends gp e x) (hq : M.run gp e = some q) :
    slotOf c x ≤ q.1.s := by
  unfold slotOf
  cases h : c.reverse.find? fun B => B.root = x with
  | none => simp
  | some B =>
    have hB := List.mem_reverse.mp (List.mem_of_find?_eq_some h)
    have hr : B.root = x := by simpa using List.find?_some h
    obtain ⟨p, s, rfl⟩ := List.append_of_mem hB
    have hp : p ++ [B] <+: p ++ B :: s := ⟨s, by simp⟩
    obtain rfl := hx.eq hu (hr ▸ ends_snoc p B) (Or.inl he) (Or.inl hp)
    exact (run_latest hq).2.ge

/-- `e` ends with a block that a prefix of `c` finalized below height `j`. -/
def FinalIn (M : Mechanism) (gp : FGParams) (c e : List (FGBlock gp.n)) (j : Nat) : Prop :=
  ∃ q d D S, M.run gp e = some q ∧ d ++ [D] <+: c ∧
    (counting M gp).FinalizesBy d D q.1.h q.1.Th S ∧ Ends gp e q.1.Th ∧ q.1.h < j

theorem FinalIn.mono {c d e : List (FGBlock gp.n)} {i j : Nat} (h : FinalIn M gp c e i)
    (hc : c <+: d) (hj : i ≤ j) : FinalIn M gp d e j := by
  obtain ⟨q, a, D, S, h1, h2, h3, h4, h5⟩ := h
  exact ⟨q, a, D, S, h1, h2.trans hc, h3, h4, by omega⟩

/-- **What a gated change rests on.** If a block advances the height and the chain has then
finalized a block no earlier than the last change, then it finalized a block at which the policy was
already in its present state. -/
theorem Mechanism.Marked.gate (hM : M.Marked mark) {c : List (FGBlock gp.n)} {B : FGBlock gp.n}
    {p r : ChainState gp.n × M.State} (hu : Unforked gp.genesis (c ++ [B]) (c ++ [B]))
    (h : M.run gp (c ++ [B]) = some p) (hr : M.run gp c = some r) (hF : 0 < p.1.hF)
    (hs : mark r.2 ≤ slotOf (c ++ [B]) p.1.F) :
    ∃ e q, e <+: c ∧ M.run gp e = some q ∧ q.2 = r.2 ∧ turns M gp c = turns M gp e ∧
      FinalIn M gp (c ++ [B]) e (p.1.hF + 1) := by
  have C := (counting M gp).certified (run_counted h)
  obtain ⟨d, D, S, hd, hS, -⟩ := C.final hF
  obtain ⟨d', D', S', hd', ⟨σ, σ', hσ, -, -, hh, hTh, -⟩, -⟩ := C.final_justified hF
  obtain ⟨u, hu', rfl⟩ := run_of_counted hσ
  obtain ⟨e, q, he, hq, q1, q2, q4⟩ := entry_prefix hu'
  have hcc : c <+: c ++ [B] := List.prefix_append _ _
  have hd'' : d' <+: c := by
    obtain ⟨t, ht⟩ := hd'
    rcases List.eq_nil_or_concat t with rfl | ⟨t, X, rfl⟩
    · rw [List.append_nil] at ht; exact (List.append_inj' ht rfl).1 ▸ List.prefix_rfl
    · refine ⟨D' :: t, ?_⟩
      rw [List.concat_eq_append, ← List.append_assoc] at ht
      have := (List.append_inj' ht rfl).1
      simpa using this
  have hec := he.trans hd''
  have hs' := slotOf_ends hu (hec.trans hcc) q4 hq
  rw [hTh] at hs'
  have hE := (hM.between hec hq hr).resolve_right fun h => by have := h.1; omega
  exact ⟨e, q, hec, hq, hE.2.symm, hE.1, q, d, D, S, hq, hd, by rw [q1, q2, hh, hTh]; exact hS,
    by rw [q2]; exact q4, by omega⟩

/-- **Chains that agree below share a table**, if every chain `c` rests on a prefix `e` that is
empty or finalized, such that some table is used by every chain that extends `e` and on which the
state has changed no more often than on `c`. -/
theorem Mechanism.Marked.handsOver (hM : M.Marked mark) (hF : M.Forward) (hK : M.Counts)
    (base : ∀ (gp : FGParams) (c : List (FGBlock gp.n)) p, M.run gp c = some p →
      Unforked gp.genesis c c → ∃ e, e <+: c ∧ (e = [] ∨ FinalIn M gp c e (p.1.hF + 1)) ∧
        ∃ H, ∀ d, e <+: d → M.run gp d ≠ none → turns M gp d ≤ turns M gp c → H ∈ M.tables gp d) :
    M.HandsOver := by
  have steady := hM.steady hK
  refine ⟨hF, steady, ?_⟩
  have half : ∀ (gp : FGParams) (c d : List (FGBlock gp.n)) p r j, Unforked gp.genesis c d →
      M.run gp c = some p → M.run gp d = some r → p.1.hF < j → j ≤ p.1.h → j ≤ r.1.h →
      (∀ i < j, AgreeAt M gp c d i) → turns M gp d ≤ turns M gp c →
      ∃ H, ∀ e t, (e <+: c ∨ e <+: d) → M.run gp e = some t → j ≤ t.1.h + 1 →
        H ∈ M.tables gp e := by
    intro gp c d p r j hu hc hd h1 h2 h4 ih hle
    obtain ⟨e, he, hx, H, hH⟩ := base gp c p hc (hu.left List.prefix_rfl)
    obtain ⟨q, hq⟩ := run_prefix he hc
    -- `e` is a prefix of `d` too, below height `j` or empty
    have low : e <+: d ∧ (e = [] ∨ q.1.h < j) := by
      rcases hx with rfl | ⟨q', c₀, B₀, S, hq', h₀, hS, hE, hh⟩
      · exact ⟨List.nil_prefix, Or.inl rfl⟩
      obtain rfl := Option.some.inj (hq.symm.trans hq')
      have h1' := (chain_invariants (counting M gp) e _ (run_counted hq)).1
      obtain ⟨d₀, E₀, x', T, h₀', hT, hx', -⟩ :=
        ((counting M gp).certified (run_counted hd)).leaves q.1.h h1' (by omega)
      obtain rfl := agreeAt_iff.mp (ih q.1.h (by omega)) _ _ _ _ _ _ _ _ h₀ h₀' hS hT
      obtain ⟨e', he', hE'⟩ := ends_of_mem (gp := gp) hx'
      obtain rfl := hE.eq hu hE' (Or.inl he) (Or.inr he')
      exact ⟨he', Or.inr (by omega)⟩
    refine ⟨H, fun a t ha ht hj => ?_⟩
    have key : ∀ {C : List (FGBlock gp.n)} {u}, M.run gp C = some u → a <+: C → e <+: C →
        turns M gp C ≤ turns M gp c → H ∈ M.tables gp a := by
      intro C u hC ha he hle
      rcases List.prefix_or_prefix_of_prefix he ha with h | h
      · exact hH a h (by rw [ht]; exact Option.some_ne_none _)
          ((turns_mono ha (by rw [hC]; exact Option.some_ne_none _)).trans hle)
      · -- `a` stops before `e`, so at the same height
        have h' := hH e List.prefix_rfl (by rw [hq]; exact Option.some_ne_none _)
          ((turns_mono he (by rw [hC]; exact Option.some_ne_none _)).trans hle)
        rcases low.2 with rfl | hlt
        · rwa [List.prefix_nil.mp h]
        · have h3 := (run_between h ht hq).1
          rw [tables_eq_of_height (steady gp) h ht hq (by omega)]; exact h'
    rcases ha with ha | ha
    · exact key hc ha he le_rfl
    · exact key hd ha low.1 hle
  intro gp c d p r j hu hc hd h1 h2 h3 h4 ih ih'
  rcases Nat.le_total (turns M gp d) (turns M gp c) with hle | hle
  · exact half gp c d p r j hu hc hd h1 h2 h4 ih hle
  · obtain ⟨H, hH⟩ := half gp d c r p j hu.symm hd hc h3 h4 h2 ih' hle
    exact ⟨H, fun e t he => hH e t he.symm⟩

end Marked
end Consensus.Goldilocks.TableRule
end

module
public import ConsensusLeanLayers.Check.TodayRecovery
public import ConsensusLeanLayers.Combined.TodayFinality

public section

/-! # A proof that finality of today's Goldilocks on paper keeps growing

Not part of the design and not measured.

The proof is for any level that gives what `Ground` says: which blocks are *carried* in a slot, so
that the next leader's block extends them. Today these are the blocks that all voted for. With
optimistic confirmation it is also enough that three quarters did (`Check/QuickFinality`).

A pair of a height and a block is *marked* if honest votes above height `H` name it: the block is
the first of its height on its chain, and somebody held a lock on it. It is carried from then on, so
at each height there is one such block at most (`Ground.unique`). Once all have voted for a leader's
block `D`, each honest validator votes with the block that brought the chain of `D` to its height,
unless the chain has left this height already (`Ground.voted`). The next leader puts these votes on
the chain, and nothing speaks against them (`Ground.leaves`). Three such rounds finalize
(`window`). Leaders that are in time (`Timely`) are close enough for this. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Today
open Chain Finality Framed

/-! ## Chains and heights -/

section Heights
variable {V B : Type} [PartialOrder B] {f : Record V B} {justified : B → Option (Nat × B)} {e : FinalityRun V B}
  {tested : B → Set V → Prop}

theorem parent_of (M : Moves f justified e tested) {A b : B} (h : A < b) : ∃ a, A ≤ a ∧ a ⋖ b := by
  have hf : ({x | A ≤ x ∧ x < b} : Set B).Finite := (M.finite b).subset fun x hx => hx.2.le
  obtain ⟨a, ha⟩ := hf.exists_maximal ⟨A, le_rfl, h⟩
  exact ⟨a, ha.prop.1, ha.prop.2, fun x h1 h2 => h1.not_ge (ha.2 ⟨ha.prop.1.trans h1.le, h2⟩ h1.le)⟩

/-- Fewer blocks are below a lower block. -/
theorem fewer (M : Moves f justified e tested) {a b : B} (h : a < b) : ({x | x ≤ a} : Set B).ncard < ({x | x ≤ b} : Set B).ncard :=
  Set.ncard_lt_ncard ⟨fun _ hx => le_trans hx h.le, fun hs => h.not_ge (hs (le_refl b))⟩ (M.finite b)

theorem enters_some (M : Moves f justified e tested) (hg : ∀ a b, a ≤ b → f.height a ≤ f.height b) (a : B) : ∃ T, f.Enters a T := by
  have hf : ({x | x ≤ a ∧ f.height x = f.height a} : Set B).Finite := (M.finite a).subset fun x hx => hx.1
  obtain ⟨T, h3⟩ := hf.exists_minimal ⟨a, le_rfl, rfl⟩
  exact ⟨T, h3.prop.1, h3.prop.2, fun x hx => lt_of_le_of_ne ((hg _ _ hx.le).trans h3.prop.2.le) fun e => hx.not_ge (h3.2 ⟨hx.le.trans h3.prop.1, e⟩ hx.le)⟩

theorem _root_.Consensus.Layers.Finality.Record.Enters.first {X T : B} (h : f.Enters X T) : f.Enters T T :=
  ⟨le_rfl, rfl, fun a ha => (h.2.2 a ha).trans_eq h.2.1.symm⟩

/-- Two first blocks of one height on one chain are the same. -/
theorem first_one {T T' : B} (h : f.Enters T T) (h' : f.Enters T' T') (hh : f.height T = f.height T') (ho : OneChain T T') : T = T' := by
  rcases ho with ho | ho <;> rcases ho.eq_or_lt with rfl | hl
  · rfl
  · exact absurd (h'.2.2 _ hl) (by omega)
  · rfl
  · exact absurd (h.2.2 _ hl) (by omega)

/-- A block of the same height lower on the chain came there with the same block. -/
theorem enters_down (ht : Tree B) {X Y T : B} (hXY : X ≤ Y) (hh : f.height X = f.height Y) (h : f.Enters Y T) : f.Enters X T := by
  refine ⟨(ht _ _ _ h.1 hXY).elim id fun hl => ?_, h.2.1.trans hh.symm, fun a ha => (h.2.2 a ha).trans_eq hh.symm⟩
  rcases hl.eq_or_lt with rfl | hl
  exacts [le_rfl, absurd (h.2.2 _ hl) (by omega)]

theorem enters_up {X Y T : B} (hXY : X ≤ Y) (hh : f.height X = f.height Y) (h : f.Enters X T) : f.Enters Y T :=
  ⟨h.1.trans hXY, h.2.1.trans hh, fun a ha => (h.2.2 a ha).trans_eq hh⟩

/-- What a chain has justified stays the same while it is at one height. -/
theorem justified_same (M : Moves f justified e tested) (hg : ∀ a b, a ≤ b → f.height a ≤ f.height b) : ∀ n b T, ({x | x ≤ b} : Set B).ncard ≤ n → f.Enters b T → justified b = justified T := by
  intro n
  induction n with
  | zero =>
    intro b T hb h
    rcases h.1.eq_or_lt with rfl | hl
    exacts [rfl, absurd (fewer M hl) (by omega)]
  | succ n ih =>
    intro b T hb h
    rcases h.1.eq_or_lt with rfl | hl
    · rfl
    obtain ⟨a, h1, h2⟩ := parent_of M hl
    have := fewer M h2.1
    have hh : f.height T = f.height a := (hg _ _ h1).antisymm ((hg _ _ h2.1.le).trans h.2.1.ge)
    have ha : f.Enters a T := ⟨h1, hh, fun x hx => (h.2.2 x hx).trans_eq (h.2.1.symm.trans hh)⟩
    rcases M.step a b h2 T ha with ⟨-, h3⟩ | ⟨h3, -⟩
    · exact h3.trans (ih a T (by omega) ha)
    · have := h.2.1; omega

/-- **Three heights finalize** if none of the first two after `A` lasts for a timeout: each is left by justifying a block, and the third justifies two in a row. -/
theorem window (M : Moves f justified e tested) (ht : Tree B) (hg : ∀ a b, a ≤ b → f.height a ≤ f.height b) {A C : B}
    (quick : ∀ T a b, f.Enters a T → a ⋖ b → A < T → b ≤ C → f.height T ≤ f.height A + 2 → e.slot b < e.slot T + e.timeout) :
    ∀ n b, ({x | x ≤ b} : Set B).ncard ≤ n → A ≤ b → b ≤ C →
      f.height b = f.height A ∨ (∃ T, f.Enters b T ∧ A < T) ∧ (f.height b = f.height A + 1 ∨ f.height b = f.height A + 2 ∧ ∃ J, justified b = some (f.height A + 1, J)) ∨
      f.height A + 3 ≤ f.height b ∧ ∃ p, f.final b = some p ∧ f.height A + 1 ≤ p.1 := by
  intro n
  induction n with
  | zero =>
    intro b hb hA _
    rcases hA.eq_or_lt with rfl | h
    exacts [Or.inl rfl, absurd (fewer M h) (by omega)]
  | succ n ih =>
    intro b hb hA hC
    rcases hA.eq_or_lt with rfl | h
    · exact Or.inl rfl
    obtain ⟨a, h1, h2⟩ := parent_of M h
    have hsl := fewer M h2.1
    have old := ih a (by omega) h1 (h2.1.le.trans hC)
    obtain ⟨T, hT⟩ := enters_some M hg a
    have enters : f.height a < f.height b → f.Enters b b := fun hlt => ⟨le_rfl, rfl, fun x hx => (hg x a ((ht x a b hx.le h2.1.le).elim id fun h =>
      h.eq_or_lt.elim (fun h => h ▸ le_rfl) fun h => absurd hx (h2.2 h))).trans_lt hlt⟩
    rcases M.step a b h2 T hT with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rcases old with o | ⟨⟨T', o1, o2⟩, o⟩ | ⟨o, p, hp, o1⟩
      · exact Or.inl (e1.trans o)
      · exact Or.inr (Or.inl ⟨⟨T', enters_up h2.1.le e1.symm o1, o2⟩, by rwa [e1, e2]⟩)
      · obtain ⟨q, hq, hpq⟩ := M.keeps a b h2.1.le p hp
        exact Or.inr (Or.inr ⟨by omega, q, hq, o1.trans hpq⟩)
    · rcases old with o | ⟨⟨T', o1, o2⟩, o⟩ | ⟨o, p, hp, o1⟩
      · exact Or.inr (Or.inl ⟨⟨b, enters (by omega), h⟩, Or.inl (by omega)⟩)
      · obtain rfl := first_one o1.first hT.first (o1.2.1.trans hT.2.1.symm) (ht _ _ _ o1.1 hT.1)
        rcases e2 with ⟨e2, e3⟩ | ⟨-, e2⟩
        · rcases o with o | ⟨o, J, hJ⟩
          · exact Or.inr (Or.inl ⟨⟨b, enters (by omega), h⟩, Or.inr ⟨by omega, T', by rw [e2, o]⟩⟩)
          · obtain ⟨F, hF⟩ := e3 _ J hJ (by omega)
            exact Or.inr (Or.inr ⟨by omega, _, hF, le_rfl⟩)
        · have := quick _ a b hT h2 o2 hC (by have := o1.2.1; rcases o with o | ⟨o, -⟩ <;> omega)
          omega
      · obtain ⟨q, hq, hpq⟩ := M.keeps a b h2.1.le p hp
        exact Or.inr (Or.inr ⟨by omega, q, hq, o1.trans hpq⟩)
end Heights

/-! ## Votes of honest validators -/

section Votes
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {committee : Nat → Set V} {locks : SignerLocks V B} {r : Run V B} {f : Record V B}
  {justified : B → Option (Nat × B)} {K : V → Nat → Known B} {honest : Nat → Set V} {e : FinalityRun V B} {enough tested : B → Set V → Prop} {o : Outcome V B} {Car : Nat → B → Prop} {g a H n z : Nat}

/-- **What the proof needs to know of a level**, in slots from `a` on and until `n`. `Car i X`: block `X` is carried in slot `i`. -/
structure Ground (committee : Nat → Set V) (locks : SignerLocks V B) (r : Run V B) (f : Record V B) (justified : B → Option (Nat × B)) (K : V → Nat → Known B)
    (honest : Nat → Set V) (e : FinalityRun V B) (enough tested : B → Set V → Prop) (o : Outcome V B) (Car : Nat → B → Prop) (g a H n z : Nat) : Prop where
  grow : BackedGrowing committee locks r f justified K honest e enough tested g z
  rules : f.Rules enough
  tied : Backed f justified K locks.holds r enough
  stores : ∀ v t t', t ≤ t' → r.has v t ⊆ r.has v t'
  time : 4 * (n + 1) ≤ z
  start : g ≤ a
  low : f.height ⊥ ≤ H
  down : ∀ w t T T', T ≤ T' → locks.holds w t T' → locks.holds w t T
  /-- Locks above height `H` are on carried blocks, until just before the next leader proposes. -/
  held : ∀ i, a ≤ i → i ≤ n → ∀ w, ∀ t ≤ 4 * i + 3, ∀ X, H < f.height X → locks.holds w t X → Car i X
  one : ∀ i, a ≤ i → i ≤ n → ∀ X D, Car i X → o.AllVoteFor i D → OneChain X D
  all : ∀ i D, o.AllVoteFor i D → Car i D
  high : ∀ i, a ≤ i → i ≤ n → ∃ X, H < f.height X ∧ Car i X
  leads : ∀ i, a ≤ i → i ≤ n → ∀ p Q, o.onlyLeader i p Q → ∀ X, Car i X → X ≤ Q.block
  exact : ∀ i, a ≤ i → i < n → ∀ p Q, o.onlyLeader i p Q → o.AllVoteFor (i + 1) Q.block
  next : ∀ i, a ≤ i → i < n → ∀ D, o.AllVoteFor i D → o.AllVoteFor (i + 1) D
  /-- What all vote for a node has in time, and it writes a new lock there. -/
  there : ∀ i, a ≤ i → i ≤ n → ∀ v ∈ honest (4 * i + 4), ∀ D, H < f.height D → o.AllVoteFor i D → ∃ W ∈ r.has v (4 * i + 3), D ≤ W
  writes : ∀ i, a ≤ i → i < n → ∀ u ∈ honest (4 * i + 6), ∀ D, H < f.height D → o.AllVoteFor i D → o.AllVoteFor (i + 1) D → (K u (4 * i + 6)).root ≤ D → locks.writes u i D
  tolerated : ∀ i, a ≤ i → i < n → ∀ u ∈ honest (4 * i + 6), ∀ D, o.AllVoteFor i D → Tolerated (fun _ A => A.ncard) committee i (r.view locks.ballot u i) D
  /-- What a node knows when it confirms a block early. -/
  early : ∀ i u, ∀ l ∈ locks.early u i, ∃ N : Known B, l = N.limits f ∧ (r.has u (4 * i) ⊆ N.chains ∧ N.chains ⊆ r.has u (4 * i + 2)) ∧ (∀ b ∈ N.chains, ∀ a ≤ b, a ∈ N.chains) ∧
    N.root ≤ (K u (4 * i + 2)).root ∧ ∀ p, N.justified = some p → ∃ b ∈ N.chains, justified b = some p

/-- Honest votes signed by time `t` may name this block at this height. -/
def Mark (locks : SignerLocks V B) (f : Record V B) (t h : Nat) (T : B) : Prop :=
  f.height T = h ∧ f.Enters T T ∧ ∃ t' ≤ t, ∃ w, locks.holds w t' T

namespace Ground
variable (G : Ground committee locks r f justified K honest e enough tested o Car g a H n z)
include G

theorem moves : Moves f justified e tested := G.grow.moves
theorem grows : ∀ a b, a ≤ b → f.height a ≤ f.height b := G.tied.grows
theorem tree : Tree B := G.rules.tree
theorem signing : Signing committee locks r f justified K honest e (4 * g) z := G.grow.signing
theorem upto {m : Nat} (h : m ≤ n) : Ground committee locks r f justified K honest e enough tested o Car g a H m z :=
  { G with
    time := by have := G.time; omega
    held := fun i h1 h2 => G.held i h1 (h2.trans h)
    one := fun i h1 h2 => G.one i h1 (h2.trans h)
    high := fun i h1 h2 => G.high i h1 (h2.trans h)
    leads := fun i h1 h2 => G.leads i h1 (h2.trans h)
    exact := fun i h1 h2 => G.exact i h1 (h2.trans_le h)
    next := fun i h1 h2 => G.next i h1 (h2.trans_le h)
    there := fun i h1 h2 => G.there i h1 (h2.trans h)
    writes := fun i h1 h2 => G.writes i h1 (h2.trans_le h)
    tolerated := fun i h1 h2 => G.tolerated i h1 (h2.trans_le h) }

/-- Somebody held a lock on each root above height `H`. -/
theorem root_held : ∀ t w, H < f.height (K w t).root → ∃ t' < t, ∃ w', locks.holds w' t' (K w t).root := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro w hh
  rcases G.tied.root w t with h0 | ⟨b, hb, h', he⟩
  · have := G.low; rw [h0] at hh; omega
  obtain ⟨t', ht, y, h | h⟩ := G.tied.backed w t b hb _ (G.rules.decided he)
  · exact ⟨t', ht, y, h⟩
  · obtain ⟨t'', h1, w', h2⟩ := ih t' ht y (hh.trans_le (G.grows _ _ h))
    exact ⟨t'', by omega, w', G.down _ _ _ _ h h2⟩

/-- **An honest vote names a marked block.** -/
theorem sent {u t x} (hu : u ∈ honest t) (hx : x ∈ e.sends u t) (hh : H < x.height) : Mark locks f t x.height x.block := by
  obtain ⟨X, -, -, e1, e2, e3⟩ := G.signing.only t u hu x hx
  have hT : f.height x.block = x.height := e2.2.1.trans e1.symm
  refine ⟨hT, e2.first, ?_⟩
  rcases e3 with ⟨t', ht, h⟩ | h
  · exact ⟨t', ht, u, h⟩
  · obtain ⟨t', ht, w, h'⟩ := G.root_held (t + 1) u (by have := G.grows _ _ h; omega)
    exact ⟨t', by omega, w, G.down _ _ _ _ h h'⟩

/-- A height is left only with a marked block. -/
theorem passed {w t b h T} (hb : b ∈ r.has w (t + 1)) (hq : f.Decided justified enough b (h, T)) (hh : H < h) : Mark locks f t h T := by
  obtain ⟨t', ht, u, hu, x, hs, rfl, rfl⟩ := G.grow.first w _ b hb _ hq
  obtain ⟨h1, h2, t'', h3, h4⟩ := G.sent hu hs hh
  exact ⟨h1, h2, t'', by omega, h4⟩

/-- What a source has justified is marked, and so is what an honest vote is to finalize. -/
theorem pair {u t x X b h J} (hu : u ∈ honest t) (hx : x ∈ e.sends u t) (hX : e.source u t = some X) (hb : b ≤ X) (hJ : justified b = some (h, J)) (hh : H < h) :
    Mark locks f t h J := by
  obtain ⟨X', h1, h2, -⟩ := G.signing.only t u hu x hx
  obtain rfl := Option.some.inj (hX.symm.trans h2)
  exact G.passed ((G.signing.knows u t).2.1 (G.signing.below u t _ h1 b hb)) (G.tied.decided hJ) hh

theorem final {u t x h F} (hu : u ∈ honest t) (hx : x ∈ e.sends u t) (hF : x.final = some (h, F)) (hh : H < h) : Mark locks f t h F :=
  let ⟨_, h1, _, h2, h3⟩ := G.signing.pending t u hu x hx _ hF
  G.pair hu hx h1 h2 h3 hh

/-- **Marked blocks are carried.** -/
theorem car {t h T} (hn : a ≤ n) (m : Mark locks f t h T) (hh : H < h) (ht : t ≤ 4 * n + 3) : Car n T :=
  let ⟨h1, _, t', h2, w, h3⟩ := m
  G.held n hn le_rfl w t' (by omega) T (h1 ▸ hh) h3

/-- **A height has one marked block.** -/
theorem unique {t h T T'} (hn : a ≤ n) (m : Mark locks f t h T) (h' : f.Enters T' T') (e' : f.height T' = h) (all' : o.AllVoteFor n T') (hh : H < h) (ht : t ≤ 4 * n + 3) : T = T' :=
  first_one m.2.1 h' (m.1.trans e'.symm) (G.one n hn le_rfl _ _ (G.car hn m hh ht) all')

/-- Roots do not pass a block that all vote for, unless the chain does. -/
theorem root_low {w t D A} (hn : a ≤ n) (hD : o.AllVoteFor n D) (hh : H < f.height D) (hA : ∀ X, Car n X → X ≤ A) (he : f.height A = f.height D) (ht : t ≤ 4 * n + 3) :
    (K w (t + 1)).root ≤ D := by
  rcases G.tied.root w (t + 1) with h0 | ⟨b, hb, h, hf⟩
  · exact h0 ▸ bot_le
  have h4 := (G.rules.finalize b h _ hf).2.1
  rcases Nat.lt_or_ge H h with h6 | h6
  swap
  · exact (G.grow.binds _ _ _ _ hf (by omega)).1
  have m := G.passed hb (G.rules.decided hf) h6
  have c := G.car hn m h6 ht
  rcases G.one n hn le_rfl _ _ c hD with h7 | h7
  · exact h7
  rcases h7.eq_or_lt with h7 | h7
  · exact h7.ge
  have := m.2.1.2.2 D h7
  have := G.grows _ _ (hA _ c)
  have := m.1
  omega

/-- **Every honest validator votes** with the block that brought the chain of `D` to its height, once all have voted for `D`. `A` is above all that
is carried, and of the same height still. -/
theorem voted {i u D A} (hu : u ∈ honest (4 * n + 4)) (ha : a ≤ i) (hin : 4 * i + 11 + e.wait ≤ 4 * (n + 1)) (hD : ∀ j, i < j → j ≤ n → o.AllVoteFor j D) (hh : H < f.height D)
    (hA : ∀ X, Car n X → X ≤ A) (he : f.height A = f.height D) : ∃ t ≤ 4 * i + 10 + e.wait, ∃ x ∈ e.sends u t, x.height = f.height A ∧ f.Enters A x.block := by
  have hz := G.time
  have hg := G.start
  have hn : a ≤ n := by omega
  have hon : ∀ t ≤ 4 * n + 4, u ∈ honest t := fun t ht => G.grow.less t _ ht hu
  have aN := hD n (by omega) le_rfl
  have hDA : D ≤ A := hA D (G.all n D aN)
  obtain ⟨t, h1, h2, h3⟩ := G.signing.turns (4 * i + 10) (by omega) (by omega) u (hon _ (by omega))
  obtain ⟨j, hj1, hj2⟩ : ∃ j, 4 * j + 6 ≤ t ∧ t ≤ 4 * j + 9 := ⟨(t - 6) / 4, by omega, by omega⟩
  have low := fun t' (ht : t' ≤ 4 * n + 3) => G.root_low (w := u) hn aN hh hA he ht
  have aD := hD j (by omega) (by omega)
  have aD' := hD (j + 1) (by omega) (by omega)
  have hL := G.writes j (by omega) (by omega) u (hon _ (by omega)) D hh aD aD' (low (4 * j + 5) (by omega))
  obtain ⟨k1, k2, -, k4⟩ := G.signing.knows u t
  obtain ⟨W, hW, hDW⟩ := G.there j (by omega) (by omega) u (hon _ (by omega)) D hh aD
  -- finality lets it cross `D` from the count on
  have cross : ∀ {N : Known B} {t'}, t' ≤ 4 * n + 3 → N.chains ⊆ r.has u (t' + 1) → (∀ b ∈ N.chains, ∀ a ≤ b, a ∈ N.chains) → (∀ p, N.justified = some p → ∃ b ∈ N.chains, justified b = some p) →
      N.root ≤ D → W ∈ N.chains → D ∈ (N.limits f).cross := fun ht h1 h2 h3 h4 h5 => by
    have := crosses_if G.rules G.grows G.tied.justifies ((G.tied.knows.finite u _).subset h1) h2 h3 h4 (h2 W h5 D hDW) (D := Set.univ) trivial fun hb hh' hq hne =>
      ⟨trivial, (G.one n hn le_rfl _ _ (G.car hn (G.passed (h1 hb) hq (by omega)) (by omega) ht) aN).resolve_left hne⟩
    rwa [inside_univ] at this
  have hC : D ∈ ((e.knows u t).limits f).cross := cross (by omega) k2 (G.signing.below u t) (G.signing.pair u t) (k4.trans (low t (by omega))) (k1 (G.stores u _ _ (by omega) hW))
  have fits : ∀ t', 4 * j + 6 ≤ t' → t' ≤ t → D ∈ ((K u t').limits f).cross := fun t' h5 h6 => by
    obtain ⟨t', rfl⟩ : ∃ i, t' = i + 1 := ⟨t' - 1, by omega⟩
    have same := G.tied.same u (t' + 1)
    exact cross (t' := t') (by omega) same.le (same ▸ G.tied.knows.below u _) (same ▸ G.tied.pair u _) (low t' (by omega)) (same ▸ G.stores u _ _ (by omega) hW)
  obtain ⟨X, hX, hDX⟩ := G.signing.highest t (by omega) (by omega) u (hon _ (by omega)) h3 j hj1 hj2 D hL fits hC fun ht => ⟨fun l hl => by
    obtain ⟨N, rfl, ⟨n1, n2⟩, n3, n4, n5⟩ := G.early (j + 2) u l hl
    exact cross (t' := 4 * (j + 2) + 1) (by omega) n2 n3 n5 (n4.trans (low (4 * (j + 2) + 1) (by omega))) (n1 (G.stores u _ _ (by omega) hW)), G.tolerated (j + 1) (by omega) (by omega) u (hon _ (by omega)) D aD'⟩
  obtain ⟨T, hT⟩ := enters_some G.moves G.grows X
  have up := G.grows _ _ hDX
  have low' : ∀ {t' h' T'}, t' ≤ t → Mark locks f t' h' T' → H < h' → h' ≤ f.height D := fun ht m hh' => by
    have := G.grows _ _ (hA _ (G.car hn m hh' (by omega)))
    have := m.1
    omega
  have speaks := G.signing.speaks t u (hon _ (by omega)) X hX T hT
  by_cases hs : f.height D = f.height X
  · have hTD := enters_down G.tree hDX hs hT
    have hTA := enters_up hDA he.symm hTD
    rcases speaks with ⟨t', ht, x, hx, e1, rfl⟩ | ⟨t', ht, x, hx, F, hne, hF⟩
    · exact ⟨t', by omega, x, hx, by omega, hTA⟩
    · exact absurd (G.unique hn (G.final (hon _ (by omega)) hx hF (by omega)) hT.first hT.2.1 (fun x hx => hTD.1.trans (aN x hx)) (by omega) (by omega)) hne
  · exfalso
    rcases speaks with ⟨t', ht, x, hx, e1, -⟩ | ⟨t', ht, x, hx, F, -, hF⟩
    · have := low' ht (G.sent (hon _ (by omega)) hx (by omega)) (by omega); omega
    · have := low' ht.le (G.final (hon _ (by omega)) hx hF (by omega)) (by omega); omega

/-- **The chain leaves the height of `D`** with the block of the next leader, if the height is above `H + 1` or has timed out. -/
theorem leaves {i D p Q} (ha : a ≤ i) (hw : 7 + e.wait + 4 * i ≤ 4 * n) (hin : 4 * i + 10 + e.wait + e.way ≤ 4 * (n + 1)) (hD : ∀ j, i < j → j ≤ n → o.AllVoteFor j D) (hh : H < f.height D)
    (hQ : (p, Q) ∈ r.leaders (n + 1)) (hQ' : o.onlyLeader n p Q) (hlt : e.slot D < e.slot Q.block) (hs : H + 1 < f.height D ∨ e.slot D + e.timeout ≤ e.slot Q.block) :
    f.height D < f.height Q.block := by
  have hz := G.time
  have hg := G.start
  have hn : a ≤ n := by omega
  have hA := G.leads n hn le_rfl p Q hQ'
  obtain ⟨hAB, hAB'⟩ := G.signing.proposes n p Q hQ
  have aN := hD n (by omega) le_rfl
  have hDQ : D < Q.block := lt_of_le_of_ne (hA D (G.all n D aN)) fun e => by rw [e] at hlt; omega
  have hDA : D ≤ Q.parent := (G.tree _ _ _ hDQ.le hAB.1.le).elim id fun h => h.eq_or_lt.elim (·.ge) fun h => absurd hDQ (hAB.2 h)
  have h1 := G.grows _ _ hDA
  have h2 := G.grows _ _ hAB.1.le
  by_contra hne
  have he : f.height Q.parent = f.height D := by omega
  have he' : f.height Q.block = f.height D := by omega
  obtain ⟨T, hT⟩ := enters_some G.moves G.grows Q.parent
  have hTD := (enters_down G.tree hDA he.symm hT).1
  have aT : o.AllVoteFor n T := fun x hx => hTD.trans (aN x hx)
  -- all honest votes are on the chain
  have hon : ∀ {u}, u ∈ honest (4 * (n + 1)) → ∀ t ≤ 4 * n + 4, u ∈ honest t := fun hu t ht => G.grow.less t _ ht hu
  have votes : ∀ u ∈ honest (4 * (n + 1)), ∃ t ≤ 4 * i + 10 + e.wait, ∃ x ∈ e.sends u t, (u, x) ∈ e.votes Q.block ∧ x.height = f.height Q.parent ∧ x.block = T := fun u hu => by
    obtain ⟨t, h3, x, hx, h4, h5⟩ := G.voted hu ha (by omega) hD hh hA he'
    have h5 := enters_down G.tree hAB.1.le (he.trans he'.symm) h5
    exact ⟨t, h3, x, hx, G.signing.carried n hz p Q hQ u hu t (by omega) x hx (by omega) h5, by omega, first_one h5.first hT.first (h5.2.1.trans hT.2.1.symm) (G.tree _ _ _ h5.1 hT.1)⟩
  have two : ∀ {S : Set V}, honest (4 * (n + 1)) ⊆ S → tested Q.parent S := fun hS => G.grow.most n hz p Q hQ _ hS
  have hTh : f.height T = f.height D := hT.2.1.trans he
  -- a vote for this height names the same block
  have same : ∀ {u t x}, u ∈ honest (4 * (n + 1)) → t ≤ 4 * n + 3 → x ∈ e.sends u t → x.height = f.height D → x.block = T := fun hu ht hx hh' =>
    G.unique hn (hh' ▸ G.sent (hon hu _ (by omega)) hx (by omega)) hT.first hTh aT hh ht
  have := G.moves.timesOut _ _ hAB hAB' T hT
  rcases hs with hs | hs
  swap
  · have h5 : e.slot T ≤ e.slot D := hTD.eq_or_lt.elim (fun h => h ▸ le_rfl) fun h => G.moves.later _ _ h
    have := this (by omega) (two fun u hu => let ⟨_, _, x, _, h3, h4, h5⟩ := votes u hu; (G.moves.leaving _ _ _ _).2 ⟨x, h3, h4, h5⟩)
    omega
  have := G.moves.enough _ _ hAB hAB' T hT (two fun u hu => ?_)
  · omega
  obtain ⟨t, h3, x, hx, h4, h5, h6⟩ := votes u hu
  refine ⟨x, h4, h5, h6, Bool.eq_false_iff.2 fun ht => ?_, fun h J hJ hh' => ?_⟩
  · obtain ⟨t', h7, y, hy, h8, h9⟩ := G.signing.timeout t u (hon hu _ (by omega)) x hx ht
    exact h9 ((same hu (by omega) hy (by omega)).trans h6.symm)
  -- the pair that the chain justified at the height before is that of the source
  obtain ⟨X, -, hX, h7, h8, -⟩ := G.signing.only t u (hon hu _ (by omega)) x hx
  have hXT : f.Enters X T := h6 ▸ h8
  have hJ' : justified X = some (h, J) := (justified_same G.moves G.grows _ _ _ le_rfl hXT).trans ((justified_same G.moves G.grows _ _ _ le_rfl hT).symm.trans hJ)
  have mJ := G.pair (hon hu _ (by omega)) hx hX le_rfl hJ' (by omega)
  -- it lies below `T`, so all vote for it
  have hJT : J ≤ T := by
    have hJ'' := (justified_same G.moves G.grows _ _ _ le_rfl hT).symm.trans hJ
    exact (G.tied.justifies T h J hJ'').1
  have aJ : o.AllVoteFor n J := fun x hx => hJT.trans (aT x hx)
  have one : ∀ {t' T'}, t' ≤ 4 * n + 3 → Mark locks f t' h T' → T' = J := fun ht m => G.unique hn m mJ.2.1 mJ.1 aJ (by omega) ht
  rcases G.signing.finality t u (hon hu _ (by omega)) X hX x hx h J hJ' (by omega) with h9 | ⟨t', ht, y, hy, ⟨h9, h10⟩ | ⟨F, h9, h10⟩⟩
  · exact h9
  · have hy' := one (by omega) (h9 ▸ G.sent (hon hu _ (by omega)) hy (by omega))
    rcases h10 with h10 | h10
    · exact absurd hy' h10
    · obtain ⟨t'', h11, y', hy1, h12, h13⟩ := G.signing.timeout t' u (hon hu _ (by omega)) y hy h10
      exact absurd ((one (by omega) ((h12.trans h9) ▸ G.sent (hon hu _ (by omega)) hy1 (by omega))).trans hy'.symm) h13
  · exact absurd (one (by omega) (G.final (hon hu _ (by omega)) hy h10 (by omega))) h9
end Ground

/-- **Three rounds finalize**, at any such level. -/
theorem finalizes (lead : ∀ s p Q, o.onlyLeader s p Q → (p, Q) ∈ r.leaders (s + 1))
    (ground : ∀ n, 4 * (n + 1) ≤ z → a ≤ n → o.GoodFrom g n → Ground committee locks r f justified K honest e enough tested o Car g a H n z) : Finalizes o r f K e g a z := by
  intro s₁ s m l O p₁ Q₁ p Q hz ⟨o0, m₁, o1, m₂, o2, c1, c2, served⟩ hO hw hw' ha hs hgood hQ₁ hQ
  have G := ground (s + l) hz (by omega) hgood
  have hm : m < e.timeout := by
    obtain ⟨x, -, y, -, h1, h2, h3⟩ := served 1 le_rfl (by omega)
    omega
  -- what all vote for in a slot, all vote for later too
  have stays : ∀ {i j D}, a ≤ i → i ≤ j → j ≤ s + l → o.AllVoteFor i D → o.AllVoteFor j D := by
    intro i j D h1 h2 h3 hD
    induction j, h2 using Nat.le_induction with
    | base => exact hD
    | succ j hj ih => exact G.next j (by omega) (by omega) D (ih (by omega))
  have after : ∀ {i j p Q}, a ≤ i → i < j → j ≤ s + l → o.onlyLeader i p Q → o.AllVoteFor j Q.block := fun h1 h2 h3 hQ =>
    stays (by omega) h2 h3 (G.exact _ h1 (by omega) _ _ hQ)
  -- one round
  have round : ∀ {i n p p' Q Q'}, a ≤ i → i + m ≤ n → n ≤ s + l → o.onlyLeader i p Q → o.onlyLeader n p' Q' → H < f.height Q.block →
      H + 1 < f.height Q.block ∨ i + e.timeout ≤ n → f.height Q.block < f.height Q'.block := by
    intro i n p p' Q Q' h1 h2 h3 hQ hQ' hh hs
    have e1 := G.grow.slots i p Q (lead _ _ _ hQ)
    have e2 := G.grow.slots n p' Q' (lead _ _ _ hQ')
    exact (G.upto h3).leaves h1 (by omega) (by omega) (fun j h4 h5 => after h1 h4 (by omega) hQ) hh (lead _ _ _ hQ') hQ' (by omega) (hs.imp_right fun hs => by omega)
  have grows := G.grows
  have h0 : H < f.height Q₁.block := by
    obtain ⟨X, h1, h2⟩ := G.high s₁ ha (by omega)
    exact h1.trans_le (grows _ _ (G.leads s₁ ha (by omega) p₁ Q₁ hQ₁ X h2))
  have r0 : f.height Q₁.block < f.height (Q 0).block := round ha (by omega) (by omega) hQ₁ (hQ 0 o0) h0 (Or.inr hs)
  -- the leaders are on one chain
  have le : ∀ i ∈ O, ∀ j ∈ O, i ≤ j → (Q i).block ≤ (Q j).block := fun i hi j hj hij => by
    rcases hij.eq_or_lt with rfl | hij
    · exact le_rfl
    · have := hO j hj
      exact G.leads _ (by omega) (by omega) _ _ (hQ j hj) _ (G.all _ _ (after (by omega) (by omega) (by omega) (hQ i hi)))
  have step : ∀ i ∈ O, ∀ j ∈ O, i + m ≤ j → f.height (Q i).block < f.height (Q j).block := fun i hi j hj hij => by
    have := grows _ _ (le 0 o0 i hi (Nat.zero_le i))
    have := hO j hj
    exact round (by omega) (by omega) (by omega) (hQ i hi) (hQ j hj) (by omega) (Or.inl (by omega))
  have at' : ∀ j ∈ O, e.slot (Q j).block = s + j + 1 := fun j hj => G.grow.slots _ _ _ (lead _ _ _ (hQ j hj))
  have late : ∀ {c d}, c ≤ d → e.slot c ≤ e.slot d := fun h => h.eq_or_lt.elim (fun h => h ▸ le_rfl) fun h => G.moves.later _ _ h
  have r1 := step 0 o0 m₁ o1 (by omega)
  have r2 := step m₁ o1 m₂ o2 c2
  -- a height that begins after the first block, and until the second round is over, ends in time
  have serve : ∀ T, f.Enters T T → (Q 0).block < T → T ≤ (Q m₂).block → ∃ b ∈ O, f.height T < f.height (Q b).block ∧ s + b + 1 < e.slot T + e.timeout := by
    intro T hT h0T hT2
    have := G.moves.rises _ _ h0T (hT.2.2 _ h0T)
    have := late hT2
    rw [at' _ o2] at this
    have s0 := at' 0 o0
    obtain ⟨x, hx, b, hb, h1, h2, h3⟩ := served (e.slot T - (s + 1)) (by omega) (by omega)
    refine ⟨b, hb, lt_of_le_of_lt ?_ (step x hx b hb h2), by omega⟩
    rcases Nat.le_total m₂ x with h | h
    · exact grows _ _ (hT2.trans (le m₂ o2 x hx h))
    rcases G.tree _ _ _ hT2 (le x hx m₂ o2 h) with h | h
    · exact grows _ _ h
    · rcases h.eq_or_lt with h | h
      · exact (congrArg f.height h).ge
      · have := G.moves.rises _ _ h (hT.2.2 _ h)
        rw [at' x hx] at this
        omega
  -- the leader that leaves the third height
  obtain ⟨M, hM, hM2, h3⟩ : ∃ M ∈ O, m₂ ≤ M ∧ f.height (Q 0).block + 3 ≤ f.height (Q M).block := by
    by_cases h : f.height (Q 0).block + 3 ≤ f.height (Q m₂).block
    · exact ⟨m₂, o2, le_rfl, h⟩
    obtain ⟨T, hT⟩ := enters_some G.moves grows (Q m₂).block
    have hTh := hT.2.1
    have h0T : (Q 0).block < T := (G.tree _ _ _ (le 0 o0 m₂ o2 (Nat.zero_le _)) hT.1).elim (fun h => lt_of_le_of_ne h fun h => by rw [← h] at hTh; omega) fun h => by have := grows _ _ h; omega
    obtain ⟨b, hb, h1, -⟩ := serve T hT.first h0T hT.1
    refine ⟨b, hb, ?_, by omega⟩
    by_contra hlt
    have := grows _ _ (le b hb m₂ o2 (by omega))
    omega
  refine ⟨step, M, hM, fun j hj hMj => ?_⟩
  have h3 := h3.trans (grows _ _ (le M hM j hj hMj))
  refine ⟨h3, fun v t hv => ?_⟩
  have quick : ∀ T x y, f.Enters x T → x ⋖ y → (Q 0).block < T → y ≤ (Q j).block → f.height T ≤ f.height (Q 0).block + 2 → e.slot y < e.slot T + e.timeout := by
    intro T x y hT hxy h0T hy hh
    have hx := hxy.1.le.trans hy
    have hT2 : T ≤ (Q m₂).block := (G.tree _ _ _ (hT.1.trans hx) (le m₂ o2 j hj (hM2.trans hMj))).elim id fun h => h.eq_or_lt.elim (·.ge) fun h => by have := hT.2.2 _ h; have := hT.2.1; omega
    obtain ⟨b, hb, h1, h2⟩ := serve T hT.first h0T hT2
    have hTx := hT.2.1
    have hle := late hy
    rw [at' j hj] at hle
    rcases Nat.lt_or_ge j b with h | h
    · omega
    have leb := le b hb j hj h
    have hxb : x < (Q b).block := (G.tree _ _ _ hx leb).elim (fun h => lt_of_le_of_ne h fun h => by rw [h] at hTx; omega) fun h => by have := grows _ _ h; omega
    have hyb : y ≤ (Q b).block := (G.tree _ _ _ hy leb).elim id fun h => h.eq_or_lt.elim (·.ge) fun h => absurd h (hxy.2 hxb)
    have := late hyb
    rw [at' b hb] at this
    omega
  rcases window G.moves G.tree grows quick _ _ le_rfl (le 0 o0 j hj (Nat.zero_le j)) le_rfl with h | ⟨-, h | ⟨h, -⟩⟩ | ⟨-, ⟨h, F⟩, hF, hh⟩
  · omega
  · omega
  · omega
  have hF' := G.grow.binds _ _ _ _ hF (G.rules.finalize _ _ _ hF).2.1
  refine le_trans ?_ (G.grow.newest v t _ hv _ hF)
  refine (G.tree _ _ _ (le 0 o0 j hj (Nat.zero_le j)) hF'.1).elim id fun h => ?_
  have := grows _ _ h
  have := hF'.2
  dsimp only at hh
  omega

/-! ## Counting -/

section Counting
variable {P : Parts V B} (h : r.Follows P) {j : Nat} (members : r.voters j ∪ r.others j ⊆ committee j) (half : (committee j).ncard < 2 * (r.voters j).ncard)
  {D : B} (hD : ∀ x ∈ r.voters j, D ≤ r.vote j x)
include h half hD

/-- What all voters voted for has the support of half of the committee at a node, if its root does not pass it. -/
theorem half_of (ont : r.OnTime P.toCount j) {u : V} (hu : u ∈ r.awake j) (hr : P.root u (4 * j + 6) ≤ D) :
    (committee j).ncard ≤ 2 * (support (r.look u j 2 (4 * j + 6)).resolved (r.seen u j 6) D).ncard := by
  have up2 := h.before j 2 6 (by omega) hu
  have h1 : r.voters j ⊆ support (r.look u j 2 (4 * j + 6)).resolved (r.seen u j 6) D := fun x hx =>
    have hx' := hr.trans (hD x hx)
    ⟨⟨_, ⟨ont.arrive x hx u up2, ont.blocks x hx u up2 ((h.climbs u _ _ (by omega)).trans hx'), (h.roots u _).le.trans hx'⟩, hD x hx⟩,
      fun X Y hX hY => ((h.genuine u j 6 x X hX).2 hx).trans ((h.genuine u j 6 x Y hY).2 hx).symm⟩
  have h2 := Set.ncard_le_ncard h1 (Set.toFinite _)
  omega

include members in
/-- Fewer than half of the committee are against what all voters vote for. -/
theorem tolerated_of {u : V} (hu : u ∈ r.up j 5) : Tolerated (fun (_ : Nat) (A : Set V) => A.ncard) committee j (r.view P.ballot u j) D := by
  have h1 : opponents (r.view P.ballot u j) D ∩ committee j ⊆ committee j \ r.voters j := fun x hx => ⟨hx.2, (GiveUp.opponents_others h view_sub (view_le h hu) hD hx.1).2⟩
  have h2 := Set.ncard_le_ncard h1 (Set.toFinite _)
  have h3 := Set.ncard_sdiff_add_ncard_of_subset (Set.subset_union_left.trans members) (Set.toFinite _)
  change 2 * (_ : Set V).ncard < (committee j).ncard
  omega
end Counting

/-- A block that can stay bounds from below where a lock above it moves. -/
theorem le_highestUpTo {stays : B → Prop} (ht : Tree B) {D X : B} (fin : {a | a ≤ X}.Finite) (hD : D ≤ X) (h : stays D) : D ≤ highestUpTo stays X := by
  have hex : ∃ Z, IsGreatest {a | a ≤ X ∧ stays a} Z := greatest (fin.subset fun _ h => h.1) ⟨D, hD, h⟩ fun a ha b hb => ht _ _ X ha.1 hb.1
  unfold highestUpTo
  rw [dite_eq_left hex]
  exact hex.choose_spec.2 ⟨hD, h⟩

/-- **A count writes a fast lock** at or above a block that the result extends, that half of the committee support, and that no lock is against. -/
theorem fast_new {last : Nat → Set (Lock B) → Nat} {j : Nat} {past : Past V B j} {M : Set (Lock B)} {R D : B} (ht : Tree B) (fin : {X | X ≤ R}.Finite) (hR : (past j le_rfl).result = some R)
    (hDR : D ≤ R) (half : (committee j).ncard ≤ 2 * (support (past j le_rfl).early (past j le_rfl).all D).ncard) (hM : ∀ L ∈ M, OneChain D L.block) (hD : D ≠ ⊥) :
    ∃ L ∈ fastLocks (fun (_ : Nat) (A : Set V) => A.ncard) committee last j past M, D ≤ L.block := by
  obtain ⟨T, hT⟩ := greatest (S := {X ∈ HalfSupport (fun (_ : Nat) (A : Set V) => A.ncard) committee j (past j le_rfl) | ∀ L ∈ M, OneChain X L.block})
    (fin.subset fun X ⟨⟨⟨R', h1, h2⟩, _⟩, _⟩ => by obtain rfl : R' = R := Option.some.inj (h1.symm.trans hR); exact h2) ⟨D, ⟨⟨R, hR, hDR⟩, half⟩, hM⟩
    fun X ⟨⟨⟨R1, h1, h2⟩, _⟩, _⟩ Y ⟨⟨⟨R2, h3, h4⟩, _⟩, _⟩ => by
      obtain rfl : R1 = R := Option.some.inj (h1.symm.trans hR)
      obtain rfl : R2 = R1 := Option.some.inj (h3.symm.trans hR)
      exact ht _ _ _ h2 h4
  have hDT : D ≤ T := hT.2 ⟨⟨⟨R, hR, hDR⟩, half⟩, hM⟩
  exact ⟨⟨"fast", T, _⟩, ⟨rfl, fun h0 => hD (le_bot_iff.1 (hDT.trans (le_of_eq h0))), rfl, hT⟩, hDT⟩
end Votes

/-! ## The claim -/

section
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c g H i z : Nat} {committee : Nat → Set V} {rank : B → Nat}
  {r : Run V B} {f : Record V B} {justified : B → Option (Nat × B)} {K : V → Nat → Known B} {honest : Nat → Set V} {e : FinalityRun V B} {enough tested : B → Set V → Prop}

/-- **A node writes a new fast lock** on what all voted for in a slot, or above. -/
theorem writes_today {a : Nat} (S : Setting k c g H committee rank r f justified K enough) (grow : BackedGrowing committee (signerLocks k c committee rank f K r) r f justified K honest e enough tested g z)
    (gi : r.Good (goldilocks k c committee rank (fun v t => (K v t).limits f) r.domain).toCount i) (gi' : r.Good (goldilocks k c committee rank (fun v t => (K v t).limits f) r.domain).toCount (i + 1))
    (after : After (goldilocks k c committee rank (fun v t => (K v t).limits f) r.domain) r f K g a (i + 1)) (hg : g ≤ i) (hz : 4 * i + 6 ≤ z) {u D} (hu : u ∈ honest (4 * i + 6)) (bot : f.height ⊥ ≤ H) (hh : H < f.height D)
    (hD : ∀ x ∈ r.voters i, D ≤ r.vote i x) (hD' : ∀ x ∈ r.voters (i + 1), D ≤ r.vote (i + 1) x) (hr : (K u (4 * i + 6)).root ≤ D) : (signerLocks k c committee rank f K r).writes u i D := by
  classical
  have h := S.chain
  have aw : ∀ i', g ≤ i' → i' ≤ i → u ∈ r.awake i' := fun i' h3 h4 => grow.signing.awake i' 6 (by omega) le_rfl (by omega) (grow.less _ _ (by omega) hu)
  have hi := aw i hg le_rfl
  have up2 := h.before i 2 6 (by omega) hi
  obtain ⟨R, hR, hDR⟩ := (h.results i u hi D).1 ⟨D, le_rfl, hr, S.counted.all i D gi.toOnTime hD u up2 (4 * i + 6) (by omega) (fun x hx => hr.trans (hD x hx)) u 6 _ _ le_rfl (backed_of le_rfl)⟩
  have half := half_of h (grow.half i (by omega) (by omega)) hD gi.toOnTime hi hr
  change ∃ L ∈ newLocks k c committee (fun v t => (K v t).limits f) (goldilocks k c committee rank (fun v t => (K v t).limits f) r.domain) r u i, D ≤ L.block
  unfold newLocks
  refine fast_new S.tree (grow.moves.finite R) hR hDR half (fun M hM => ?_) fun e => absurd bot (by rw [← e]; omega)
  rw [Locks.next, ite_eq_left (show (r.diary (goldilocks k c committee rank (fun v t => (K v t).limits f) r.domain).ballot u).settles i from h.before i 5 6 (by omega) hi)] at hM
  exact both h S.counted gi'.toOnTime hD' ((after.locks u fun i' h3 h4 => Or.inl (h.before i' 5 6 (by omega) (aw i' h3 (by omega)))).2 i rfl (h.before i 5 6 (by omega) hi) _ (Or.inr ⟨M, hM, rfl⟩))
end

/-- **Finality keeps growing**, for any tested rule. -/
theorem backedFinalityGrows {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} : BackedFinalityGrows V B k c := by
  intro committee rank r f justified K honest e enough tested g H a z P hruns grow hren
  have S : Setting k c g H committee rank r f justified K enough := ⟨hruns, grow.members, grow.binds, fun s hs v hv i h1 h2 => (hren.stayed s hs v hv i h1 h2).imp_right hren.later, hren.old⟩
  obtain ⟨rec, ha0, after⟩ := recovers_after committee rank r f justified K enough g H a hruns grow.members grow.binds hren
  obtain ⟨v₀, T₀, hT₀, hT⟩ := hren.raised
  obtain ⟨j₀, hj, -, fT⟩ := S.written (Or.inl hT₀)
  have hga : g ≤ a := (S.age hT fT.found).trans hj.le
  have h := S.chain
  refine finalizes (H := H) (Car := (r.outcome P).AllVoteFor) (committee := committee) (locks := signerLocks k c committee rank f K r) (f := f) (justified := justified) (honest := honest) (enough := enough) (tested := tested) (fun s p Q hQ => hQ.1 ▸ rfl) fun n hz han hgood => ?_
  have good : ∀ i, g ≤ i → i ≤ n → r.Good P.toCount i := hgood
  have settled : ∀ i, a ≤ i → i ≤ n → (r.outcome P).Settled 1 a i := fun i h1 h2 => ⟨fun i' h3 h4 => hgood i' (by omega) (by omega), h1, Or.inr (by omega)⟩
  have fol : ∀ i, i ≤ n → ∀ j < i, ∀ X, H < f.height X → Firm k committee r j X → (r.outcome P).AllVoteFor i X := fun i h1 => S.fol i fun i' h2 h3 => good i' h2 (by omega)
  have awake : ∀ i, g ≤ i → i ≤ n → honest (4 * i + 2) ⊆ r.up i 2 := fun i h1 h2 => grow.signing.awake i 2 (by omega) (by omega) (by omega)
  have bot : f.height ⊥ ≤ H := S.old v₀ ⊥ (hruns.tied.genesis _ _)
  exact
    { grow, rules := hruns.finality, tied := hruns.tied, stores := h.stores, time := hz, start := hga, low := bot
      down := fun w t T T' hT ⟨h1, X, hX, h2⟩ => ⟨h1, X, hX, hT.trans h2⟩
      held := fun i h1 h2 w t ht X hX ⟨h3, Y, hY, h4⟩ => by
        obtain ⟨j, h5, -, h6⟩ := S.written (Or.inl hY)
        exact fol i h2 j (by omega) X hX (h6.down h4)
      one := fun i h1 h2 X D hX hD => both h S.counted (good i (by omega) h2).toOnTime hX hD
      all := fun _ _ hD => hD
      high := fun i h1 h2 => ⟨T₀, hT, fol i h2 j₀ (by omega) T₀ hT fT⟩
      leads := fun i h1 h2 p Q hQ X hX => ((after i (settled i h1 h2)).leads p Q (hQ.1 ▸ rfl) X hX).trans (grow.signing.proposes i p Q (hQ.1 ▸ rfl)).1.1.le
      exact := fun i h1 h2 p Q hQ => (after i (settled i h1 h2.le)).exact p Q hQ
      next := fun i h1 h2 D hD => by
        obtain ⟨u, hu⟩ := grow.counted i (by omega) (by omega)
        have hs := settled i h1 h2.le
        exact (rec.safe i u D hs ((after i hs).confirms D hD u hu)).1 i le_rfl hs
      there := fun i h1 h2 v hv D hh hD => S.in_time (fol i h2) (good i (by omega) h2) (awake i (by omega) h2 (grow.less _ _ (by omega) hv)) hh hD
      writes := fun i h1 h2 u hu D hh hD hD' hr => writes_today S grow (good i (by omega) h2.le) (good (i + 1) (by omega) h2) (after (i + 1) (settled _ (by omega) h2)) (by omega) (by omega) hu bot hh hD hD' hr
      tolerated := fun i h1 h2 u hu D hD => tolerated_of h (grow.members i) (grow.half i (by omega) (by omega)) hD (grow.signing.awake i 5 (by omega) (by omega) (by omega) (grow.less _ _ (by omega) hu))
      early := fun _ _ _ hl => absurd hl (Set.notMem_empty _) }

/-- **A fixed set with two thirds honest is one case**: who decides is honest, and those honest are enough. -/
theorem Growing.toBacked {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {committee : Nat → Set V} {locks : SignerLocks V B} {r : Run V B} {f : Record V B} {justified : B → Option (Nat × B)}
    {K : V → Nat → Known B} {honest : Set V} {e : FinalityRun V B} {g z : Nat} (h : Growing committee locks r f justified K honest e g z) (hf : f.Rules (twoThirds V B)) (hq : 3 * honestᶜ.ncard < 2 * Nat.card V) :
    BackedGrowing committee locks r f justified K (fun _ => honest) e (twoThirds V B) (twoThirds V B) g z :=
  { h with
    counted := fun s h1 h2 => by
      have hn : honest.Nonempty := by
        by_contra hn
        rw [Set.not_nonempty_iff_eq_empty.1 hn, Set.compl_empty, Set.ncard_univ] at hq
        omega
      exact hn.mono (h.signing.awake s 6 (by omega) le_rfl h2)
    binds := hf.binds h.few
    less := fun _ _ _ => le_rfl
    first := fun v t b hb p hp => by
      obtain ⟨u, hu, hv⟩ := honest_in hp.2.1 hq
      obtain ⟨x, hx, h1, h2⟩ := (h.moves.leaving b u _ _).1 hv
      obtain ⟨t', ht, hs⟩ := h.signing.signed v t b hb u hu x hx
      exact ⟨t', ht, u, hu, x, hs, h1, h2⟩
    most := fun _ _ _ _ _ S hS => by
      have h1 := Set.ncard_le_ncard hS (Set.toFinite _)
      have h2 := Set.ncard_add_ncard_compl honest
      have := h.most
      unfold twoThirds
      omega }

theorem finalityGrows {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} : FinalityGrows V B k c :=
  fun committee rank r f justified K _ e g H a z hr grow hren =>
    backedFinalityGrows committee rank r f justified K _ e _ _ g H a z hr.toBacked (grow.toBacked hr.finality hr.enough) hren

/-- **Four leaders at equal distances are in time**, if two of these distances fit into a timeout. -/
theorem Timely.four {m timeout : Nat} (h : 2 * m ≤ timeout) (_ : 0 < m) : Timely {j | ∃ i : Fin 4, j = i * m} m timeout where
  first := ⟨0, (Nat.zero_mul m).symm⟩
  served := ⟨m, ⟨1, (Nat.one_mul m).symm⟩, 2 * m, ⟨2, rfl⟩, le_rfl, by omega, fun i h1 h2 =>
    if hi : i ≤ m then ⟨m, ⟨1, (Nat.one_mul m).symm⟩, 2 * m, ⟨2, rfl⟩, hi, by omega, by omega⟩
    else ⟨2 * m, ⟨2, rfl⟩, 3 * m, ⟨3, rfl⟩, h2, by omega, by omega⟩⟩

/-- **The claim for four leaders at equal distances**: the block of the first is final with the block of the last. -/
theorem Finalizes.four {V B : Type} [PartialOrder B] {o : Outcome V B} {r : Run V B} {f : Record V B} {K : V → Nat → Known B} {e : FinalityRun V B} {g a z : Nat}
    (h : Finalizes o r f K e g a z) (s₁ s m : Nat) (p₁ : V) (Q₁ : Proposal V B) (p : Fin 4 → V) (Q : Fin 4 → Proposal V B) (hz : 4 * (s + 3 * m + 1) ≤ z)
    (ht : 2 * m ≤ e.timeout) (hw : 6 + e.wait + e.way ≤ 4 * m) (hw' : 7 + e.wait ≤ 4 * m) (ha : a ≤ s₁) (hs : s₁ + e.timeout ≤ s) (hg : o.GoodFrom g (s + 3 * m))
    (hQ₁ : o.onlyLeader s₁ p₁ Q₁) (hQ : ∀ i : Fin 4, o.onlyLeader (s + i * m) (p i) (Q i)) :
    f.height (Q 0).block + 3 ≤ f.height (Q 3).block ∧ ∀ v t, (Q 3).block ∈ r.has v t → (Q 0).block ≤ (K v t).root := by
  have hm : 0 < m := by omega
  let n : Nat → Fin 4 := fun j => ⟨min (j / m) 3, by omega⟩
  have hn : ∀ i : Fin 4, n (i * m) = i := fun i => Fin.ext (by
    change min (i * m / m) 3 = i
    rw [Nat.mul_div_cancel _ hm]
    omega)
  obtain ⟨-, M, ⟨i, rfl⟩, key⟩ := h s₁ s m (3 * m) _ p₁ Q₁ (fun j => p (n j)) (fun j => Q (n j)) hz (.four ht hm) (by
    rintro _ ⟨i, rfl⟩
    exact Nat.mul_le_mul_right m (by omega)) hw hw' ha hs hg hQ₁ (by
    rintro _ ⟨i, rfl⟩
    rw [hn]
    exact hQ i)
  have := key (((3 : Fin 4) : Nat) * m) ⟨3, rfl⟩ (Nat.mul_le_mul_right m (by change (i : Nat) ≤ 3; omega))
  have h0 : n 0 = 0 := Fin.ext (by change min (0 / m) 3 = 0; rw [Nat.zero_div]; rfl)
  rwa [hn, h0] at this

end Consensus.Layers.Today

set_option linter.style.whitespace false

/-- info: 'Consensus.Layers.Today.finalityGrows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Today.finalityGrows
end

module
public import ConsensusLeanTest.Layers.Check.TodayRecovery
public import ConsensusLeanTest.Layers.Combined.TodayFinality

public section

/-! # A proof that finality of today's Goldilocks on paper keeps growing

Not part of the design and not measured.

A pair of a height and a block is *marked* if honest votes above height `H` name it: the block is
the first of its height on its chain, and firm. All votes of good slots extend it, so at each height
there is one such block at most (`Growth.unique`). Once all have voted for a leader's block `D`,
each honest validator votes with the block that brought the chain of `D` to its height, unless the
chain has left this height already (`Growth.voted`). The next leader puts these votes on the chain,
and nothing speaks against them (`Growth.leaves`). Three such rounds finalize (`window`). -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Today
open Chain Finality Framed

/-! ## Chains and heights -/

section Heights
variable {V B : Type} [PartialOrder B] {f : Record V B} {justified : B → Option (Nat × B)} {e : FinalityRun V B}

theorem parent_of (M : Moves f justified e) {A b : B} (h : A < b) : ∃ a, A ≤ a ∧ a ⋖ b := by
  have hf : ({x | A ≤ x ∧ x < b} : Set B).Finite := (M.finite b).subset fun x hx => hx.2.le
  obtain ⟨a, ha⟩ := hf.exists_maximal ⟨A, le_rfl, h⟩
  exact ⟨a, ha.prop.1, ha.prop.2, fun x h1 h2 => h1.not_ge (ha.2 ⟨ha.prop.1.trans h1.le, h2⟩ h1.le)⟩

theorem enters_some (M : Moves f justified e) (hg : ∀ a b, a ≤ b → f.height a ≤ f.height b) (a : B) : ∃ T, f.Enters a T := by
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
theorem justified_same (M : Moves f justified e) (hg : ∀ a b, a ≤ b → f.height a ≤ f.height b) : ∀ n b T, e.slot b ≤ n → f.Enters b T → justified b = justified T := by
  intro n
  induction n with
  | zero =>
    intro b T hb h
    rcases h.1.eq_or_lt with rfl | hl
    exacts [rfl, absurd (M.later _ _ hl) (by omega)]
  | succ n ih =>
    intro b T hb h
    rcases h.1.eq_or_lt with rfl | hl
    · rfl
    obtain ⟨a, h1, h2⟩ := parent_of M hl
    have := M.later _ _ h2.1
    have hh : f.height T = f.height a := (hg _ _ h1).antisymm ((hg _ _ h2.1.le).trans h.2.1.ge)
    have ha : f.Enters a T := ⟨h1, hh, fun x hx => (h.2.2 x hx).trans_eq (h.2.1.symm.trans hh)⟩
    rcases M.step a b h2 T ha with ⟨-, h3⟩ | ⟨h3, -⟩
    · exact h3.trans (ih a T (by omega) ha)
    · have := h.2.1; omega

/-- **Three heights within a timeout finalize**: each is left by justifying a block, and the third justifies two in a row. -/
theorem window (M : Moves f justified e) (ht : Tree B) (hg : ∀ a b, a ≤ b → f.height a ≤ f.height b) {A C : B} (hs : e.slot C ≤ e.slot A + e.timeout) :
    ∀ n b, e.slot b ≤ n → A ≤ b → b ≤ C →
      f.height b = f.height A ∨ (∃ T, f.Enters b T ∧ A < T) ∧ (f.height b = f.height A + 1 ∨ f.height b = f.height A + 2 ∧ ∃ J, justified b = some (f.height A + 1, J)) ∨
      f.height A + 3 ≤ f.height b ∧ ∃ p, f.final b = some p ∧ f.height A + 1 ≤ p.1 := by
  intro n
  induction n with
  | zero =>
    intro b hb hA _
    rcases hA.eq_or_lt with rfl | h
    exacts [Or.inl rfl, absurd (M.later _ _ h) (by omega)]
  | succ n ih =>
    intro b hb hA hC
    rcases hA.eq_or_lt with rfl | h
    · exact Or.inl rfl
    obtain ⟨a, h1, h2⟩ := parent_of M h
    have hsl := M.later _ _ h2.1
    have old := ih a (by omega) h1 (h2.1.le.trans hC)
    obtain ⟨T, hT⟩ := enters_some M hg a
    have enters : f.height a < f.height b → f.Enters b b := fun hlt => ⟨le_rfl, rfl, fun x hx => (hg x a ((ht x a b hx.le h2.1.le).elim id fun h =>
      h.eq_or_lt.elim (fun h => h ▸ le_rfl) fun h => absurd hx (h2.2 h))).trans_lt hlt⟩
    have hbC : e.slot b ≤ e.slot C := hC.eq_or_lt.elim (fun h => h ▸ le_rfl) fun h => (M.later _ _ h).le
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
        · have := M.later _ _ o2
          omega
      · obtain ⟨q, hq, hpq⟩ := M.keeps a b h2.1.le p hp
        exact Or.inr (Or.inr ⟨by omega, q, hq, o1.trans hpq⟩)
end Heights

/-! ## Votes of honest validators -/

section Votes
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c g H n z : Nat} {committee : Nat → Set V} {rank : B → Nat}
  {r : Run V B} {f : Record V B} {justified : B → Option (Nat × B)} {K : V → Nat → Known B} {honest : Set V} {e : FinalityRun V B}

/-- The protocol of the chain in this run. -/
noncomputable abbrev proto (k c : Nat) (committee : Nat → Set V) (rank : B → Nat) (K : V → Nat → Known B) (f : Record V B) (r : Run V B) : Parts V B :=
  goldilocks k c committee rank (fun v t => (K v t).limits f) r.domain

/-- Honest votes signed by time `t` may name this block at this height. -/
def Mark (k : Nat) (committee : Nat → Set V) (r : Run V B) (f : Record V B) (t h : Nat) (T : B) : Prop :=
  f.height T = h ∧ f.Enters T T ∧ ∃ j, 4 * (j + 1) + 2 ≤ t ∧ Firm k committee r j T

/-- What is given, with slots that are good until slot `n`. -/
structure Growth (k c g H n z : Nat) (committee : Nat → Set V) (rank : B → Nat) (r : Run V B) (f : Record V B)
    (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : Set V) (e : FinalityRun V B) : Prop where
  grow : Growing k c committee rank r f justified K honest e g z
  set : Setting k c g H committee rank r f justified K honest
  good : ∀ i, g ≤ i → i ≤ n → r.Good (goldilocks k c committee rank (fun v t => (K v t).limits f) r.domain).toCount i
  time : 4 * (n + 1) ≤ z
  someone : honest.Nonempty

namespace Growth
variable (G : Growth k c g H n z committee rank r f justified K honest e)
include G

theorem moves : Moves f justified e := G.grow.moves
theorem grows : ∀ a b, a ≤ b → f.height a ≤ f.height b := G.set.runs.tied.grows
theorem tree : Tree B := G.set.tree
theorem signing : Signing k c committee (proto k c committee rank K f r) r f justified K honest e (4 * g) z := G.grow.signing

theorem awake {u i} (hu : u ∈ honest) (h1 : g ≤ i) (h2 : 4 * i + 6 ≤ z) : u ∈ r.awake i := G.signing.awake i 6 (by omega) le_rfl h2 hu

/-- **An honest vote names a marked block.** -/
theorem sent {u t x} (hu : u ∈ honest) (hx : x ∈ e.sends u t) (hh : H < x.height) : Mark k committee r f t x.height x.block := by
  obtain ⟨X, -, -, e1, e2, e3⟩ := G.signing.only u hu t x hx
  have ht := G.set.runs.tied
  have hT : f.height x.block = x.height := e2.2.1.trans e1.symm
  have hne : ¬ x.block ≤ ⊥ := fun h => by have := G.grows _ _ h; have := G.set.old u ⊥ (ht.genesis _ _); omega
  refine ⟨hT, e2.first, ?_⟩
  rcases e3 with ⟨t', ht', h2, X', hX', h3⟩ | h3
  · obtain ⟨j, hj, -, h5⟩ := G.set.written (Or.inl hX')
    exact ⟨j, by omega, h5.down h3⟩
  · rcases ht.root u (t + 1) with h0 | ⟨b, hb, h', he⟩
    · exact absurd (h0 ▸ h3) hne
    rcases G.set.passed_firm (t + 1) u b h' _ hb (G.set.runs.finality.finalize b h' _ he).2.2.2.1 with h0 | ⟨j, h8, h9⟩
    exacts [absurd (h0 ▸ h3) hne, ⟨j, by omega, h9.down h3⟩]

/-- A height is left only with a marked block. -/
theorem passed {w t b h T} (hb : b ∈ r.has w (t + 1)) (hq : Record.Passed (twoThirds V B) (f.leaving b) (h, T)) (hh : H < h) : Mark k committee r f t h T := by
  obtain ⟨u, hu, hv⟩ := honest_in hq G.set.runs.enough
  obtain ⟨x, hx, rfl, rfl⟩ := (G.moves.leaving b u _ _).1 hv
  obtain ⟨t', ht, hs⟩ := G.signing.signed w _ b hb u hu x hx
  obtain ⟨h1, h2, j, h3, h4⟩ := G.sent hu hs hh
  exact ⟨h1, h2, j, by omega, h4⟩

/-- What a source has justified is marked, and so is what an honest vote is to finalize. -/
theorem pair {u t x X b h J} (hu : u ∈ honest) (hx : x ∈ e.sends u t) (hX : e.source u t = some X) (hb : b ≤ X) (hJ : justified b = some (h, J)) (hh : H < h) :
    Mark k committee r f t h J := by
  obtain ⟨X', h1, h2, -⟩ := G.signing.only u hu t x hx
  obtain rfl := Option.some.inj (hX.symm.trans h2)
  exact G.passed ((G.signing.knows u t).2.1 (G.signing.below u t _ h1 b hb)) (G.set.runs.tied.justifies b h J hJ).2.2 hh

theorem final {u t x h F} (hu : u ∈ honest) (hx : x ∈ e.sends u t) (hF : x.final = some (h, F)) (hh : H < h) : Mark k committee r f t h F :=
  let ⟨_, h1, _, h2, h3⟩ := G.signing.pending u hu t x hx _ hF
  G.pair hu hx h1 h2 h3 hh

/-- **All vote for marked blocks.** -/
theorem all {t h T} (m : Mark k committee r f t h T) (hh : H < h) (ht : t ≤ 4 * n + 5) : (r.outcome (proto k c committee rank K f r)).AllVoteFor n T :=
  let ⟨h1, _, j, h2, h3⟩ := m
  G.set.fol n (fun i h4 h5 => G.good i h4 h5.le) j (by omega) T (h1 ▸ hh) h3

/-- **A height has one marked block.** -/
theorem unique {t h T T'} (hg : g ≤ n) (m : Mark k committee r f t h T) (h' : f.Enters T' T') (e' : f.height T' = h) (all' : (r.outcome (proto k c committee rank K f r)).AllVoteFor n T') (hh : H < h) (ht : t ≤ 4 * n + 5) : T = T' :=
  first_one m.2.1 h' (m.1.trans e'.symm) (both G.set.chain G.set.counted (G.good n hg le_rfl).toOnTime (G.all m hh ht) all')

/-- Roots do not pass a block that all vote for, unless the chain does. -/
theorem root_low {w t D A} (hg : g ≤ n) (hD : (r.outcome (proto k c committee rank K f r)).AllVoteFor n D) (hh : H < f.height D) (hA : ∀ X, (r.outcome (proto k c committee rank K f r)).AllVoteFor n X → X ≤ A)
    (he : f.height A = f.height D) (ht : t ≤ 4 * n + 5) : (K w (t + 1)).root ≤ D := by
  rcases G.set.runs.tied.root w (t + 1) with h0 | ⟨b, hb, h, hf⟩
  · exact h0 ▸ bot_le
  obtain ⟨-, h4, -, h5, -⟩ := G.set.runs.finality.finalize b h _ hf
  rcases Nat.lt_or_ge H h with h6 | h6
  swap
  · exact (G.set.final_on hf (by omega)).1
  have m := G.passed hb h5 h6
  have a := G.all m h6 ht
  rcases both G.set.chain G.set.counted (G.good n hg le_rfl).toOnTime a hD with h7 | h7
  · exact h7
  rcases h7.eq_or_lt with h7 | h7
  · exact h7.ge
  have := m.2.1.2.2 D h7
  have := G.grows _ _ (hA _ a)
  omega

/-- **A node writes a new fast lock** on what all voted for in a slot, or above. -/
theorem writes {u j D} (hu : u ∈ honest) (hg : g ≤ j) (hj : j < n) (after : After (proto k c committee rank K f r) r f K g (j + 1)) (hD : (r.outcome (proto k c committee rank K f r)).AllVoteFor j D) (hD' : (r.outcome (proto k c committee rank K f r)).AllVoteFor (j + 1) D)
    (hh : H < f.height D) (hr : (K u (4 * j + 6)).root ≤ D) : ∃ L ∈ newLocks k c committee (fun v t => (K v t).limits f) (proto k c committee rank K f r) r u j, D ≤ L.block := by
  classical
  have h := G.set.chain
  have hz := G.time
  have gj := G.good j hg hj.le
  have aw : ∀ i, g ≤ i → i ≤ j → u ∈ r.awake i := fun i h1 h2 => G.awake hu h1 (by omega)
  have hF := G.set.fol j fun i h1 h2 => G.good i h1 (by omega)
  have Fl := G.set.roots hF hh hD
  have huj := aw j hg le_rfl
  have up2 := h.before j 2 6 (by omega) huj
  obtain ⟨R, hR, hDR⟩ := (h.results j u huj D).1 ⟨D, le_rfl, hr, G.set.counted.all j D gj.toOnTime hD u up2 (4 * j + 6) (by omega) (followed_at h Fl (by omega)) u 6 _ _ le_rfl (backed_of le_rfl)⟩
  have half : (committee j).ncard ≤ 2 * (support (r.look u j 2 (4 * j + 6)).resolved (r.seen u j 6) D).ncard := by
    have h1 : r.voters j ⊆ support (r.look u j 2 (4 * j + 6)).resolved (r.seen u j 6) D := fun x hx =>
      ⟨⟨_, ⟨gj.arrive x hx u up2, gj.blocks x hx u up2 (followed_at h Fl (by omega) x hx), (h.roots u _).le.trans (followed_at h Fl (by omega) x hx)⟩, hD x hx⟩,
        fun X Y hX hY => ((h.genuine u j 6 x X hX).2 hx).trans ((h.genuine u j 6 x Y hY).2 hx).symm⟩
    have h2 := Set.ncard_le_ncard h1 (Set.toFinite _)
    have h3 := Set.ncard_le_ncard (G.grow.full j hg (by omega)) (Set.toFinite _)
    have h4 := Set.ncard_union_le (r.voters j) (r.others j)
    have h5 : (r.others j).ncard < (r.voters j).ncard := gj.majority
    omega
  let Λ := (locks (fun (_ : Nat) (A : Set V) => A.ncard) committee k c).within fun v t => (K v t).limits f
  let D' := r.diary (proto k c committee rank K f r).ballot u
  obtain ⟨T, hT⟩ := greatest (S := {X ∈ HalfSupport (fun (_ : Nat) (A : Set V) => A.ncard) committee j (r.notes u j) | ∀ M ∈ Λ.trims u j '' Λ.next u D' j (Λ.held u D' j), OneChain X M.block})
    ((G.moves.finite R).subset fun X ⟨⟨⟨R', h1, h2⟩, _⟩, _⟩ => by obtain rfl : R' = R := Option.some.inj (h1.symm.trans hR); exact h2)
    ⟨D, ⟨⟨R, hR, hDR⟩, half⟩, fun M hM => by
      rw [Locks.next, ite_eq_left (show D'.settles j from h.before j 5 6 (by omega) huj)] at hM
      exact both h G.set.counted (G.good (j + 1) (by omega) hj).toOnTime hD' ((after.locks u fun i h1 h2 => h.before i 5 6 (by omega) (aw i h1 (by omega))).2 j rfl _ (Or.inr ⟨M, hM, rfl⟩))⟩
    fun X ⟨⟨⟨R1, h1, h2⟩, _⟩, _⟩ Y ⟨⟨⟨R2, h3, h4⟩, _⟩, _⟩ => by
      obtain rfl : R1 = R := Option.some.inj (h1.symm.trans hR)
      obtain rfl : R2 = R1 := Option.some.inj (h3.symm.trans hR)
      exact G.tree _ _ _ h2 h4
  have hDT : D ≤ T := hT.2 ⟨⟨⟨R, hR, hDR⟩, half⟩, fun M hM => by
      rw [Locks.next, ite_eq_left (show D'.settles j from h.before j 5 6 (by omega) huj)] at hM
      exact both h G.set.counted (G.good (j + 1) (by omega) hj).toOnTime hD' ((after.locks u fun i h1 h2 => h.before i 5 6 (by omega) (aw i h1 (by omega))).2 j rfl _ (Or.inr ⟨M, hM, rfl⟩))⟩
  refine ⟨⟨"fast", T, _⟩, ⟨rfl, fun h0 => ?_, rfl, hT⟩, hDT⟩
  have h0 : T = ⊥ := h0
  have := G.grows _ _ (h0 ▸ hDT)
  have := G.set.old u ⊥ (G.set.runs.tied.genesis _ _)
  omega

/-- Fewer than half of the committee are against what all voters vote for. -/
theorem tolerated {u j D} (hg : g ≤ j) (hj : j ≤ n) (hz : 4 * j + 5 ≤ z) (hu : u ∈ honest) (hD : (r.outcome (proto k c committee rank K f r)).AllVoteFor j D) :
    Tolerated (fun (_ : Nat) (A : Set V) => A.ncard) committee j (r.view (proto k c committee rank K f r).ballot u j) D := by
  have h := G.set.chain
  have hv := G.signing.awake j 5 (by omega) (by omega) hz hu
  have h1 : opponents (r.view (proto k c committee rank K f r).ballot u j) D ∩ committee j ⊆ r.others j \ r.voters j := by
    rintro x ⟨hx, hc⟩
    have hn : x ∉ r.voters j := fun hx' => by
      rcases hx with ⟨X, hX, hn⟩ | ⟨X, Y, hX, hY, hn⟩
      · exact hn (Or.inr ((genuine_of h (view_le h hv) (view_sub hX)).2 hx' ▸ hD x hx'))
      · exact hn (((genuine_of h (view_le h hv) hX).2 hx').trans ((genuine_of h (view_le h hv) hY).2 hx').symm)
    exact ⟨(G.grow.full j hg (by omega) hc).resolve_left hn, hn⟩
  have h2 := Set.ncard_le_ncard h1 (Set.toFinite _)
  have h3 := Set.ncard_le_ncard (G.grow.members j) (Set.toFinite _)
  rw [← Set.union_sdiff_self, Set.ncard_union_eq Set.disjoint_sdiff_right (Set.toFinite _) (Set.toFinite _)] at h3
  have h4 := Set.ncard_le_ncard (Set.sdiff_subset (s := r.others j) (t := r.voters j)) (Set.toFinite _)
  have h5 : (r.others j).ncard < (r.voters j).ncard := (G.good j hg hj).majority
  change 2 * (_ : Set V).ncard < (committee j).ncard
  omega

/-- **Every honest validator votes** with the block that brought the chain of `D` to its height, once all have voted for `D`. `A` is above all that
everybody votes for, and of the same height still. -/
theorem voted {i u D A} (hu : u ∈ honest) (hg : g ≤ i) (hin : 4 * i + 11 + e.wait ≤ 4 * (n + 1)) (after : ∀ s, i < s → s ≤ n → After (proto k c committee rank K f r) r f K g s)
    (hD : ∀ j, i < j → j ≤ n → (r.outcome (proto k c committee rank K f r)).AllVoteFor j D) (hh : H < f.height D) (hA : ∀ X, (r.outcome (proto k c committee rank K f r)).AllVoteFor n X → X ≤ A) (he : f.height A = f.height D) :
    ∃ t ≤ 4 * i + 10 + e.wait, ∃ x ∈ e.sends u t, x.height = f.height A ∧ f.Enters A x.block := by
  have hz := G.time
  have h := G.set.chain
  have hgn : g ≤ n := by omega
  have hDA : D ≤ A := hA D (hD n (by omega) le_rfl)
  obtain ⟨t, h1, h2, h3⟩ := G.signing.turns u hu (4 * i + 10) (by omega) (by omega)
  obtain ⟨j, hj1, hj2⟩ : ∃ j, 4 * j + 6 ≤ t ∧ t ≤ 4 * j + 9 := ⟨(t - 6) / 4, by omega, by omega⟩
  have low := fun w t' (ht : t' ≤ 4 * n + 5) => G.root_low (w := w) hgn (hD n (by omega) le_rfl) hh hA he ht
  have aD := hD j (by omega) (by omega)
  have aD' := hD (j + 1) (by omega) (by omega)
  obtain ⟨L, hL, hDL⟩ := G.writes hu (by omega) (by omega) (after (j + 1) (by omega) (by omega)) aD aD' hh (low u (4 * j + 5) (by omega))
  obtain ⟨k1, k2, -, k4⟩ := G.signing.knows u t
  have gd := fun j' (hj : j' ≤ n) i (h1 : g ≤ i) (h2 : i < j') => G.good i h1 (by omega)
  obtain ⟨W, hW, hDW⟩ := G.set.in_time (G.set.fol j (gd _ (by omega))) (G.good j (by omega) (by omega)) (h.before j 2 6 (by omega) (G.awake hu (by omega) (by omega))) hh aD
  have one := fun X hX => both h G.set.counted (G.good (j + 1) (by omega) (by omega)).toOnTime aD' (D := X) hX
  -- finality lets it cross `D` from the count on
  have cross : ∀ {N : Known B}, N.chains ⊆ r.has u (t + 1) → (∀ b ∈ N.chains, ∀ a ≤ b, a ∈ N.chains) → (∀ p, N.justified = some p → ∃ b ∈ N.chains, justified b = some p) →
      N.root ≤ D → D ∈ N.chains → D ∈ (N.limits f).cross := fun h1 h2 h3 h4 h5 => by
    have := G.set.crosses (G.set.fol (j + 1) (gd _ (by omega))) (w := u) (t := t + 1) (by omega) h1 h2 h3 h4 h5 hh one (D := Set.univ) trivial fun _ _ _ => trivial
    rwa [inside_univ] at this
  have hC : D ∈ ((e.knows u t).limits f).cross := cross k2 (G.signing.below u t) (G.signing.pair u t) (k4.trans (low u t (by omega)))
    (G.signing.below u t W (k1 (h.stores u _ _ (by omega) hW)) D hDW)
  have fits : ∀ t', 4 * j + 6 ≤ t' → t' ≤ t → D ∈ ((K u t').limits f).cross := fun t' h5 h6 => by
    have tied := G.set.runs.tied
    obtain ⟨t', rfl⟩ : ∃ i, t' = i + 1 := ⟨t' - 1, by omega⟩
    have same := tied.same u (t' + 1)
    exact cross (same ▸ h.stores u _ _ (by omega)) (same ▸ tied.knows.below u _) (same ▸ tied.pair u _) (low u t' (by omega))
      (same ▸ tied.knows.below u _ W (h.stores u _ _ (by omega) hW) D hDW)
  obtain ⟨X, hX, hDX⟩ := G.signing.highest u hu t (by omega) (by omega) h3 j hj1 hj2 L hL D hDL fits hC fun ht => G.tolerated (by omega) (by omega) (by omega) hu aD'
  obtain ⟨T, hT⟩ := enters_some G.moves G.grows X
  have up := G.grows _ _ hDX
  have low' : ∀ {t' h' T'}, t' ≤ t → Mark k committee r f t' h' T' → H < h' → h' ≤ f.height D := fun ht m hh' => by
    have := G.grows _ _ (hA _ (G.all m hh' (by omega)))
    have := m.1
    omega
  have speaks := G.signing.speaks u hu t X hX T hT
  by_cases hs : f.height D = f.height X
  · have hTD := enters_down G.tree hDX hs hT
    have hTA := enters_up hDA he.symm hTD
    rcases speaks with ⟨t', ht, x, hx, e1, rfl⟩ | ⟨t', ht, x, hx, F, hne, hF⟩
    · exact ⟨t', by omega, x, hx, by omega, hTA⟩
    · exact absurd (G.unique hgn (G.final hu hx hF (by omega)) hT.first hT.2.1 (fun x hx => hTD.1.trans (hD n (by omega) le_rfl x hx)) (by omega) (by omega)) hne
  · exfalso
    rcases speaks with ⟨t', ht, x, hx, e1, -⟩ | ⟨t', ht, x, hx, F, -, hF⟩
    · have := low' ht (G.sent hu hx (by omega)) (by omega); omega
    · have := low' ht.le (G.final hu hx hF (by omega)) (by omega); omega

/-- **The chain leaves the height of `D`** with the next leader's block, if the height is above `H + 1` or has timed out. -/
theorem leaves {i D p Q} (hg : g ≤ i) (hw : 7 + e.wait + 4 * i ≤ 4 * n) (hin : 4 * i + 10 + e.wait + e.way ≤ 4 * (n + 1)) (after : ∀ s, i < s → s ≤ n → After (proto k c committee rank K f r) r f K g s)
    (hD : ∀ j, i < j → j ≤ n → (r.outcome (proto k c committee rank K f r)).AllVoteFor j D) (hh : H < f.height D) (hQ : (p, Q) ∈ r.leaders (n + 1))
    (hs : H + 1 < f.height D ∨ e.slot D + e.timeout ≤ e.slot Q.block) : f.height D < f.height Q.block := by
  have hz := G.time
  have hA := (after n (by omega) le_rfl).leads p Q hQ
  have hAB := G.signing.proposes n p Q hQ
  have hDA := hA D (hD n (by omega) le_rfl)
  have h1 := G.grows _ _ hDA
  have h2 := G.grows _ _ hAB.1.le
  by_contra hn
  have he : f.height Q.parent = f.height D := by omega
  obtain ⟨T, hT⟩ := enters_some G.moves G.grows Q.parent
  have hTD := (enters_down G.tree hDA he.symm hT).1
  have aT : (r.outcome (proto k c committee rank K f r)).AllVoteFor n T := fun x hx => hTD.trans (hD n (by omega) le_rfl x hx)
  have hgn : g ≤ n := by omega
  -- all honest votes are on the chain
  have votes : ∀ u ∈ honest, ∃ t ≤ 4 * i + 10 + e.wait, ∃ x ∈ e.sends u t, (u, x) ∈ e.votes Q.block ∧ x.height = f.height Q.parent ∧ x.block = T := fun u hu => by
    obtain ⟨t, h3, x, hx, h4, h5⟩ := G.voted hu hg (by omega) after hD hh hA he
    exact ⟨t, h3, x, hx, G.signing.carried n hz p Q hQ u hu t (by omega) x hx h4 h5, h4, first_one h5.first hT.first (h5.2.1.trans hT.2.1.symm) (G.tree _ _ _ h5.1 hT.1)⟩
  have two : ∀ {S : Set V}, honest ⊆ S → twoThirds V B T S := fun hS => by
    have h3 := Set.ncard_le_ncard hS (Set.toFinite _)
    have h4 := Set.ncard_add_ncard_compl honest
    have := G.grow.most
    unfold twoThirds
    omega
  have hTh : f.height T = f.height D := hT.2.1.trans he
  -- a vote for this height names the same block
  have same : ∀ {u t x}, u ∈ honest → t ≤ 4 * n + 5 → x ∈ e.sends u t → x.height = f.height D → x.block = T := fun hu ht hx hh' =>
    G.unique hgn (hh' ▸ G.sent hu hx (by omega)) hT.first hTh aT hh ht
  have := G.moves.timesOut _ _ hAB T hT
  rcases hs with hs | hs
  swap
  · have h5 : e.slot T ≤ e.slot D := hTD.eq_or_lt.elim (fun h => h ▸ le_rfl) fun h => (G.moves.later _ _ h).le
    have := this (by omega) (two fun u hu => let ⟨_, _, x, _, h3, h4, h5⟩ := votes u hu; (G.moves.leaving _ _ _ _).2 ⟨x, h3, h4, h5⟩)
    omega
  have := G.moves.enough _ _ hAB T hT (two fun u hu => ?_)
  · omega
  obtain ⟨t, h3, x, hx, h4, h5, h6⟩ := votes u hu
  refine ⟨x, h4, h5, h6, Bool.eq_false_iff.2 fun ht => ?_, fun h J hJ hh' => ?_⟩
  · obtain ⟨t', h7, y, hy, h8, h9⟩ := G.signing.timeout u hu t x hx ht
    exact h9 ((same hu (by omega) hy (by omega)).trans h6.symm)
  -- the pair that the chain justified at the height before is that of the source
  obtain ⟨X, -, hX, h7, h8, -⟩ := G.signing.only u hu t x hx
  have hXT : f.Enters X T := h6 ▸ h8
  have hJ' : justified X = some (h, J) := (justified_same G.moves G.grows _ _ _ le_rfl hXT).trans ((justified_same G.moves G.grows _ _ _ le_rfl hT).symm.trans hJ)
  have mJ := G.pair hu hx hX le_rfl hJ' (by omega)
  have aJ := G.all mJ (by omega) (by omega : t ≤ 4 * n + 5)
  have one : ∀ {t' T'}, t' ≤ 4 * n + 5 → Mark k committee r f t' h T' → T' = J := fun ht m => G.unique hgn m mJ.2.1 mJ.1 aJ (by omega) ht
  rcases G.signing.finality u hu t X hX x hx h J hJ' (by omega) with h9 | ⟨t', ht, y, hy, ⟨h9, h10⟩ | ⟨F, h9, h10⟩⟩
  · exact h9
  · have hy' := one (by omega) (h9 ▸ G.sent hu hy (by omega))
    rcases h10 with h10 | h10
    · exact absurd hy' h10
    · obtain ⟨t'', h11, y', hy1, h12, h13⟩ := G.signing.timeout u hu t' y hy h10
      exact absurd ((one (by omega) ((h12.trans h9) ▸ G.sent hu hy1 (by omega))).trans hy'.symm) h13
  · exact absurd (one (by omega) (G.final hu hy h10 (by omega))) h9
end Growth
end Votes

/-! ## The claim -/

theorem finalityGrows {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} : FinalityGrows V B k c := by
  intro committee rank r f justified K honest e g H a s₁ s m p₁ Q₁ p Q P o hG hout hw hw' hren ha hs hgood hQ₁ hQ v t hv
  have S : Setting k c g H committee rank r f justified K honest := ⟨hG.runs, hG.members, hG.few, hren.stayed, hren.old⟩
  obtain ⟨rec, ha0, after⟩ := recovers_after committee rank r f justified K honest g H a hG.runs hG.members hG.few hren
  obtain ⟨v₀, T₀, hT₀, hT⟩ := hren.raised
  obtain ⟨j₀, hj, -, fT⟩ := S.written (Or.inl hT₀)
  have hga : g ≤ a := (S.age hT fT.found).trans hj.le
  have some : honest.Nonempty := by
    by_contra h
    have := hG.runs.enough
    rw [Set.not_nonempty_iff_eq_empty.1 h, Set.compl_empty, Set.ncard_univ] at this
    omega
  have G : ∀ n ≤ s + 3 * m, Growth k c g H n (4 * (s + 3 * m + 1)) committee rank r f justified K honest e := fun n hn =>
    ⟨hG, S, fun i h1 h2 => hgood i h1 (by omega), by omega, some⟩
  have settled : ∀ i, a ≤ i → i ≤ s + 3 * m → o.Settled 1 a i := fun i h1 h2 => ⟨fun i' h3 h4 => hgood i' (by omega) (by omega), h1, Or.inr (by omega)⟩
  have mem : ∀ {i p Q}, o.onlyLeader i p Q → (p, Q) ∈ r.leaders (i + 1) := fun h => h.1 ▸ rfl
  -- what all vote for in a slot, all vote for later too
  have stays : ∀ {i j D}, a ≤ i → i ≤ j → j ≤ s + 3 * m → o.AllVoteFor i D → o.AllVoteFor j D := by
    intro i j D h1 h2 h3 hD
    rcases h2.eq_or_lt with rfl | h2
    · exact hD
    obtain ⟨u, hu⟩ := some
    have hc := (after i (settled i h1 (by omega))).confirms D hD u ((G _ le_rfl).awake hu (by omega) (by omega))
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    exact (rec.safe i u D (settled i h1 (by omega)) hc).1 j (by omega) (settled j (by omega) (by omega))
  have lead : ∀ {i j p Q}, a ≤ i → i < j → j ≤ s + 3 * m → o.onlyLeader i p Q → o.AllVoteFor j Q.block := fun h1 h2 h3 hQ =>
    stays (by omega) h2 h3 ((after _ (settled _ h1 (by omega))).exact _ _ hQ)
  -- one round
  have round : ∀ {i n p p' Q Q'}, a ≤ i → i + m ≤ n → n ≤ s + 3 * m → o.onlyLeader i p Q → o.onlyLeader n p' Q' → H < f.height Q.block →
      H + 1 < f.height Q.block ∨ i + e.timeout ≤ n → f.height Q.block < f.height Q'.block := by
    intro i n p p' Q Q' h1 h2 h3 hQ hQ' hh hs
    refine (G n h3).leaves (by omega) (by omega) (by omega) (fun j h4 h5 => after j (settled j (by omega) (by omega))) (fun j h4 h5 => lead h1 h4 (by omega) hQ) hh (mem hQ') (hs.imp_right fun hs => ?_)
    rw [hG.slots i p Q (mem hQ), hG.slots n p' Q' (mem hQ')]
    omega
  have grows := hG.runs.tied.grows
  have h0 : H < f.height Q₁.block := by
    have a1 : o.AllVoteFor s₁ T₀ := S.fol s₁ (fun i h1 h2 => hgood i h1 (by omega)) j₀ (by omega) T₀ hT fT
    have := grows _ _ (((after s₁ (settled s₁ ha (by omega))).leads p₁ Q₁ (mem hQ₁) T₀ a1).trans (hG.signing.proposes s₁ p₁ Q₁ (mem hQ₁)).1.le)
    omega
  have q0 := hQ 0
  have q1 := hQ 1
  have q2 := hQ 2
  have q3 := hQ 3
  simp only [Fin.isValue, Fin.val_zero, zero_mul, add_zero, Fin.val_one, one_mul, Fin.val_two, show ((3 : Fin 4) : Nat) = 3 from rfl] at q0 q1 q2 q3
  have r0 := round ha (by omega) (by omega) hQ₁ q0 h0 (Or.inr hs)
  have r1 := round (by omega) le_rfl (by omega) q0 q1 (by omega) (Or.inl (by omega))
  have r2 := round (by omega) (by omega) (by omega) q1 q2 (by omega) (Or.inl (by omega))
  have r3 := round (by omega) (by omega) (by omega) q2 q3 (by omega) (Or.inl (by omega))
  have le : (Q 0).block ≤ (Q 3).block := ((after _ (settled _ (by omega) le_rfl)).leads _ _ (mem q3) _ (lead (by omega) (by omega) le_rfl q0)).trans
    (hG.signing.proposes _ _ _ (mem q3)).1.le
  have sl : e.slot (Q 3).block ≤ e.slot (Q 0).block + e.timeout := by
    rw [hG.slots _ _ _ (mem q0), hG.slots _ _ _ (mem q3)]
    omega
  rcases window hG.moves S.tree grows sl _ _ le_rfl le le_rfl with h | ⟨-, h | ⟨h, -⟩⟩ | ⟨-, ⟨h, F⟩, hF, hh⟩
  · omega
  · omega
  · omega
  have hF' := S.final_on hF (S.runs.finality.finalize _ _ _ hF).2.1
  refine le_trans ?_ (hG.newest v t _ hv _ hF)
  refine (S.tree _ _ _ le hF'.1).elim id fun h => ?_
  have := grows _ _ h
  have := hF'.2
  dsimp only at hh
  omega

end Consensus.Layers.Today

set_option linter.style.whitespace false

/-- info: 'Consensus.Layers.Today.finalityGrows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Today.finalityGrows
end

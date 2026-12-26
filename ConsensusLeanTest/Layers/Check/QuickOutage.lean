module
public import ConsensusLeanTest.Layers.Check.QuickLive

public section

/-! # Optimistic confirmation through an outage, and that there is always a head

Not part of the design and not measured. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Optimistic

open Chain Finality Framed Relation

section
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V} {rank : B → Nat} {Φ : V → Nat → Limits B} {dom : V → Nat → Set B} {q : Quick V B} {r : Run V B}
set_option quotPrecheck false
local notation "P" => goldilocks k c committee rank Φ dom q
local notation "Λ" => (Locks.within Φ (Today.locks count committee k c))
local notation "Λ₀" => (Locks.within Φ (none (V := V) (B := B)))
local notation "All" => (Outcome.AllVoteFor (Run.outcome r P))

namespace Given
variable (G : Given k c committee rank Φ dom q r)
include G

theorem laws : (Today.locks (B := B) count committee k c).writes.Covers k k ∧ (Today.locks count committee k c).writes.Fair r P k ∧ (Today.locks count committee k c).Keeps r P := by
  obtain ⟨qr, -⟩ := uncontestedReads G.counts G.domain G.knows G.finite G.chain G.law
  obtain ⟨-, -, l3, l4⟩ := Today.locks_laws (V := V) (B := B) chainWorks FastLocks.fastWorks FastLocks.addsUpWithin Paper.slowLocks_ok Paper.slowFair GiveUp.givingUpLowers
    GiveUp.givingUpKeeps count committee k c G.counts
  exact ⟨l3, l4 P r rfl G.chain G.few qr⟩

/-- A lock on `C` stays where it is at a vote, if the votes are for `C` too. -/
theorem move_keeps {v s C} (hu : r.Uncontested P (s + 1) C) {L : Lock B} (hL : L.block = C) (hR : ∃ i < s, ∃ R, r.result v i = some R ∧ C ≤ R) (hC : All s C) :
    ((Λ).moves v s (r.used twoProposals v s) L).block = C :=
  (within_keeps G.counts G.chain G.knows G.law G.laws.2.2 hu hL).1 hR hC
/-- And at a count, if no optimistic lock of the slot that has begun is against `C`. -/
theorem trim_keeps {v s C} (hu : r.Uncontested P (s + 1) C) (hq : ∀ w, ∀ L ∈ q w (s + 1) 2, OneChain C L.block) {L : Lock B} (hL : L.block = C) (hR : ∃ i ≤ s, ∃ R, r.result v i = some R ∧ C ≤ R) :
    ((Λ).trims v s L).block = C := by
  obtain ⟨i, hi, R, hR, hCR⟩ := hR
  have hC : C ∈ r.has v (4 * i + 2) := found_has G.counts G.chain G.knows hR hCR
  exact (within_keeps G.counts G.chain G.knows G.law G.laws.2.2 hu hL).2 ⟨i, hi, hC, R, hR, hCR⟩ (G.late v (s + 1) (4 * s + 6) (by omega) (4 * i + 2) (by omega) C hC hu hq)

/-- What the proof about an outage goes by: `C` was fixed in slot `s₀`, early enough, and voters have voted for it until slot `w`. -/
structure Through (_ : Given k c committee rank Φ dom q r) (m e s₀ w : Nat) (C : B) : Prop where
  outage : (r.outcome P).Outage k k m e
  early : s₀ + k + 1 ≤ m
  solid : ∀ j ≤ s₀, ∀ X, Fixed q r j X → OneChain C X
  votes : ∀ i, s₀ < i → i < w → All i C
  good : ∀ i, e ≤ i → i + 1 < w → r.Good (P).toCount i

namespace Through
variable {G} {m e s₀ w : Nat} {C : B} (O : G.Through m e s₀ w C)
include O

/-- No optimistic lock is against `C`. -/
theorem quick {j X} (hj : j < w) (hX : Quickly q j X) : OneChain C X := by
  rcases Nat.lt_or_ge s₀ j with h | h
  · obtain ⟨v, L, hL, h1⟩ := hX
    obtain ⟨x, hx, h2⟩ := (G.sound j).voted v L hL
    exact G.chain.tree _ _ _ (O.votes j h hj x hx) (h1.trans h2)
  · exact O.solid j h X (Or.inr hX)

/-- One of the last `k` slots was on time. -/
theorem onTime {j} (hj : j + 1 < w) (hs : s₀ < j) : ∃ i, s₀ < i ∧ i ≤ j ∧ j < i + k ∧ r.OnTime (P).toCount i := by
  have h0 := O.outage.short
  have h1 := O.outage.binds
  have h2 := O.early
  rcases Nat.lt_or_ge m j with h | h
  · rcases Nat.lt_or_ge j e with h' | h'
    · exact ⟨m, by omega, h.le, by omega, O.outage.last⟩
    · exact ⟨j, hs, le_rfl, by omega, (O.good j h' hj).toOnTime⟩
  · exact ⟨j, hs, le_rfl, by omega, outage_time O.outage h⟩

/-- **No lock is against `C`.** -/
theorem fit : ∀ t < w, ∀ u, ∀ X ∈ (P).holds r u t, OneChain C X := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  rintro ht u _ ⟨L, hL | hL, rfl⟩
  swap
  · exact O.quick ht ⟨u, L, hL, le_rfl⟩
  obtain ⟨-, j, hj, h | ⟨H, N, hN, h1, h2⟩⟩ := held_origin L hL
  · exact O.quick (by omega) h
  refine one_down G.chain.tree (?_ : OneChain C N.block) le_rfl h1
  rcases Nat.lt_or_ge s₀ j with h | h
  · exact (G.laws.2.1 u j H N hN h2).one s₀ C (fun i a b => O.votes i a (by omega)) (O.onTime (by omega) h) fun u' i hi Y hY => ih i (by omega) (by omega) u' Y hY
  · obtain ⟨R, hR, h3⟩ := (Today.today_sound (Φ := Φ)).rests _ _ _ N hN h2
    exact O.solid j h _ (Or.inl ⟨u, R, hR, h3⟩)
theorem uncontested {t} (ht : t ≤ w) : r.Uncontested P t C := fun u i hi X hX => O.fit i (by omega) u X hX

/-- **Every lock lies below a vote.** -/
theorem voted : ∀ t < w, ∀ u, ∀ X ∈ (P).holds r u t, r.Voted t X := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  rintro ht u X hX
  have behind : ∀ j ≤ t, Quickly q j X → r.Voted t X := fun j hj ⟨v, L, hL, h1⟩ =>
    let ⟨x, hx, h2⟩ := (G.sound j).voted v L hL
    Or.inr ⟨j, hj, x, hx, h1.trans h2⟩
  obtain ⟨L, hL | hL, rfl⟩ := hX
  swap
  · exact behind t le_rfl ⟨u, L, hL, le_rfl⟩
  obtain ⟨-, j, hj, h | ⟨H, N, hN, h1, h2⟩⟩ := held_origin L hL
  · exact behind j hj.le h
  have h9 := O.outage.binds
  have hV : r.Voted j N.block := (G.laws.2.1 u j H N hN h2).voted (by
    rcases Nat.lt_or_ge s₀ j with h | h
    · obtain ⟨i, -, a, b, c⟩ := O.onTime (by omega) h; exact ⟨i, a, b, c⟩
    · exact ⟨j, le_rfl, by omega, outage_time O.outage (by have := O.early; omega)⟩) fun u' i hi Y hY => voted_mono (ih i (by omega) (by omega) u' Y hY) hi
  exact voted_mono (hV.imp (fun h => le_bot_iff.1 (h1.trans h.le)) fun ⟨i, a, x, b, h⟩ => ⟨i, a, x, b, h1.trans h⟩) hj.le

/-- **A lock on `C` stays**, if the results of a node in `k` slots in a row extend `C`. -/
theorem stay (hC : C ≠ ⊥) {n u} (hn : s₀ ≤ n) (hR : Past.Rests (j := n) (fun i _ => r.notes u i) k C) : ∀ t, n < t → t < n + k → t < w → ∃ L ∈ q.held Λ Λ₀ twoProposals r u t, L.block = C ∧ n + k ≤ L.last := by
  classical
  have hk := O.outage.binds
  have hres : ∀ t, n < t → ∃ i < t, ∃ R, r.result u i = some R ∧ C ≤ R := fun t ht => ⟨n, ht, hR.2 n le_rfl (by omega)⟩
  have trim : ∀ {t}, n ≤ t → t + 1 < w → ∀ L : Lock B, L.block = C → ((Λ).trims u t L).block = C := fun {t} h1 h2 L hL =>
    G.trim_keeps (O.uncontested (by omega)) (fun v L hL => O.quick h2 ⟨v, L, hL, le_rfl⟩) hL (let ⟨i, h, h'⟩ := hres (t + 1) (by omega); ⟨i, by omega, h'⟩)
  have put : ∀ {t} {N : Set (Lock B)} {L : Lock B}, n ≤ t → t + 1 < w → L ∈ N → L.block = C → ∃ L' ∈ (q.beside Λ Λ₀ u (q.diary u (r.diary twoProposals u))).stored u (q.diary u (r.diary twoProposals u)) t N, L'.block = C ∧ L'.last = L.last := by
    intro t N L h1 h2 hL hb
    unfold Locks.stored
    split
    · exact ⟨L, hL, hb, rfl⟩
    · exact ⟨_, ⟨L, hL, rfl⟩, trim h1 h2 L hb, rfl⟩
  intro t
  induction t with
  | zero => omega
  | succ t ih =>
    intro h1 h2 h3
    rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | rfl
    · obtain ⟨L, hL, hb, hl⟩ := ih h (by omega) (by omega)
      have mv := G.move_keeps (O.uncontested (by omega)) hb (hres t h) (O.votes t (by omega) (by omega))
      obtain ⟨L', hL', hb', hl'⟩ : ∃ L' ∈ (q.beside Λ Λ₀ u (q.diary u (r.diary twoProposals u))).next u (q.diary u (r.diary twoProposals u)) t (q.held Λ Λ₀ twoProposals r u t), L'.block = C ∧ L'.last = L.last := by
        unfold Locks.next
        split
        · refine ⟨_, ⟨L, hL, rfl⟩, ?_, ((beside_lowers (k := k) (c := c) (committee := committee) (r := r) u).1 _ _ _ _).2⟩
          change (if (q u (t + 1) 2).Nonempty then (Λ).trims u t ((Λ).moves u t (r.used twoProposals u t) L) else (Λ).moves u t (r.used twoProposals u t) L).block = C
          split
          · exact trim h.le (by omega) _ mv
          · exact mv
        · exact ⟨L, hL, hb, rfl⟩
      obtain ⟨L'', hL'', hb'', hl''⟩ := put (N := _ ∪ (q.beside Λ Λ₀ u (q.diary u (r.diary twoProposals u))).writes t _ _) h.le (by omega) (Or.inl hL') hb'
      exact ⟨L'', ⟨hL'', by omega⟩, hb'', by omega⟩
    · set H := (Λ).trims u n '' (q.beside Λ Λ₀ u (q.diary u (r.diary twoProposals u))).next u (q.diary u (r.diary twoProposals u)) n (q.held Λ Λ₀ twoProposals r u n)
      obtain ⟨N, hN, hb, hl⟩ := G.laws.1 n (fun i _ => r.notes u i) H C hR
      have low := beside_lowers (k := k) (c := c) (committee := committee) (r := r) (Φ := Φ) (q := q) u
      have fits : ∀ E ∈ H ∪ (Λ₀).trims u n '' (q.storing Λ₀).next u (q.diary u (r.diary twoProposals u)) n (q u n 2) ∪ q u (n + 1) 2, OneChain C E.block := by
        rintro _ ((⟨M, hM, rfl⟩ | ⟨M, hM, rfl⟩) | hE)
        · obtain ⟨M', hM', h4, -⟩ := next_from low M hM
          exact one_down G.chain.tree (O.fit n (by omega) u _ ⟨M', Or.inl hM', rfl⟩) le_rfl ((low.2 _ _ _).1.trans h4)
        · obtain ⟨M', hM', h4, -⟩ := next_from (storing_lowers none_lowers) M hM
          exact one_down G.chain.tree (O.quick (by omega) ⟨u, M', hM', le_rfl⟩) le_rfl ((none_lowers.2 _ _ _).1.trans h4)
        · exact O.quick h3 ⟨u, _, hE, le_rfl⟩
      have hW : N.backTo (fun X => ∀ E ∈ H ∪ (Λ₀).trims u n '' (q.storing Λ₀).next u (q.diary u (r.diary twoProposals u)) n (q u n 2) ∪ q u (n + 1) 2, OneChain X E.block) ∈
          (q.beside Λ Λ₀ u (q.diary u (r.diary twoProposals u))).writes n (fun i _ => r.notes u i) H := by
        refine Or.inr ⟨⟨N, hN, rfl⟩, ?_⟩
        rw [backTo_eq (hb.symm ▸ fits), hb]
        exact hC
      obtain ⟨L'', hL'', hb'', hl''⟩ := put (N := (q.beside Λ Λ₀ u (q.diary u (r.diary twoProposals u))).next u (q.diary u (r.diary twoProposals u)) n (q.held Λ Λ₀ twoProposals r u n) ∪ _) le_rfl (by omega) (Or.inr hW) ((backTo_eq (hb.symm ▸ fits)).trans hb)
      have h5 : L''.last = N.last := hl''
      exact ⟨L'', ⟨hL'', by omega⟩, hb'', by omega⟩
end Through

/-- **All that happens to a block that was confirmed early enough before an outage.** -/
theorem outage {m e v s₀ C} (O : (r.outcome P).Outage k k m e) (hs : s₀ + k + 1 ≤ m) (hC : r.Confirms P v s₀ C) :
    (∀ s' > s₀, (∀ i, e ≤ i → i < s' → r.Good (P).toCount i) → All s' C) ∧ (∀ w, (∀ i, e ≤ i → i + 1 < w → r.Good (P).toCount i) → G.Through m e s₀ w C) ∧
      ∀ u, (∀ i, m ≤ i + k → i ≤ m → u ∈ r.awake i) → ∀ s', m ≤ s' → s' < e → C ≤ (Φ u (4 * (s' + 1))).root ∨ ∃ X ∈ (P).vetoes r u s', C ≤ X := by
  have h := G.chain
  have hb := (TwoProposers.twoProposalsOk V B).1
  obtain ⟨qr, hq⟩ := uncontestedReads G.counts G.domain G.knows G.finite G.chain G.law
  have h0 := O.short
  have h9 := O.binds
  have gd : ∀ i ≤ s₀, r.Good (P).toCount i := fun i hi => O.before i (by omega)
  have T := G.slot gd
  have hS := T.confirmed hC
  have early : ∀ i, s₀ < i → i ≤ m → All i C := fun i h1 h2 => by
    obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
    exact G.later gd hS n (by omega) fun i hi => O.before i (by omega)
  have solid : ∀ j ≤ s₀, ∀ X, Fixed q r j X → OneChain C X := fun j hj X hX => by
    rcases hj.lt_or_eq with hj | rfl
    · exact T.solid_one hS (Or.inl (Or.inl (T.before j hj X hX)))
    · exact T.solid_one hS (T.fixed_solid hX)
  have thr : ∀ w, (∀ i, s₀ < i → i < w → All i C) → (∀ i, e ≤ i → i + 1 < w → r.Good (P).toCount i) → G.Through m e s₀ w C := fun w h1 h2 => ⟨O, hs, solid, h1, h2⟩
  have hbot : C = ⊥ → ∀ {X : B}, C ≤ X := fun e _ => e.le.trans bot_le
  -- what holds the nodes that were awake before the outage
  have armed : ∀ u t, (∀ i, m ≤ i + k → i ≤ m → i < t → u ∈ r.awake i) → m ≤ t → t < e → (∀ i, s₀ < i → i ≤ t → All i C) →
      C ≤ (Φ u (4 * (t + 1))).root ∨ (∃ L ∈ q.held Λ Λ₀ twoProposals r u t, ((Λ).moves u t (r.used twoProposals u t) L).block = C) ∧ ∃ i ≤ t, ∃ R, r.result u i = some R ∧ C ≤ R := by
    intro u t hu h1 h2 hall
    by_cases hC0 : C = ⊥
    · exact Or.inl (hbot hC0)
    have Th := thr (t + 1) (fun i a b => hall i a (by omega)) fun i a b => by omega
    obtain ⟨n, h5, h6, h7, h8⟩ : ∃ n, n ≤ m ∧ m ≤ n + 1 ∧ n < t ∧ t < n + k := by
      rcases Nat.lt_or_ge m t with h | h
      · exact ⟨m, le_rfl, by omega, h, by omega⟩
      · exact ⟨m - 1, by omega, by omega, by omega, by omega⟩
    by_cases low : C ≤ (Φ u (4 * (t + 1))).root
    · exact Or.inl low
    have res : Past.Rests (j := n) (fun i _ => r.notes u i) k C := ⟨by omega, fun i a b => by
      have hun : r.Uncontested P (i + 1) C := Th.uncontested (by omega)
      exact (in_result h G.counted qr (outage_time O (by omega)) (early i (by omega) (by omega)) (hq ▸ hun) (root_one h qr hun u) (hu i (by omega) (by omega) (by omega))).resolve_right
        fun h1 => low (h1.le.trans (h.climbs u _ _ (by omega)))⟩
    obtain ⟨L, hL, hb', hl⟩ := Th.stay hC0 (by omega) res t h7 h8 (Nat.lt_succ_self t)
    exact Or.inr ⟨⟨L, hL, G.move_keeps (Th.uncontested le_rfl) hb' ⟨n, h7, res.2 n le_rfl (by omega)⟩ (hall t (by omega) le_rfl)⟩, n, h7.le, res.2 n le_rfl (by omega)⟩
  have all : ∀ s' > s₀, (∀ i, e ≤ i → i < s' → r.Good (P).toCount i) → All s' C := by
    intro s' hs' hg
    induction s' using Nat.strong_induction_on with
    | _ s' ih =>
    rcases Nat.lt_or_ge m s' with hm | hm
    swap; · exact early s' hs' hm
    obtain ⟨t, rfl⟩ : ∃ t, s' = t + 1 := ⟨s' - 1, by omega⟩
    have ih' : ∀ i, s₀ < i → i ≤ t → All i C := fun i h1 h2 => ih i (by omega) h1 fun i' a b => hg i' a (by omega)
    have Th := thr (t + 1) (fun i a b => ih' i a (by omega)) fun i a b => hg i a (by omega)
    obtain ⟨place, hp⟩ := G.rule.order (t + 1)
    suffices key : ∀ n, ∀ w ∈ r.voters (t + 1), place w = n → C ≤ r.vote (t + 1) w from fun w hw => key _ w hw rfl
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
    rintro w hw rfl
    have hl : ∀ X ∈ r.locks P w (t + 1), OneChain C X := fun X hX => by
      rcases binds_from hX with ⟨Y, hY, h1⟩ | ⟨-, E, hE, h1⟩
      · exact one_down h.tree (Th.fit t (Nat.lt_succ_self t) w Y hY) le_rfl h1
      · obtain ⟨x, hx, h2, h3⟩ := G.early_voter hE
        exact h.tree _ _ _ (ihn _ (hp w hw x hx h3) x hx rfl) (h1.trans h2)
    rcases Nat.lt_or_ge e (t + 1) with he | he
    · have hgt := hg t (by omega) (Nat.lt_succ_self t)
      exact in_vote h G.counted qr hb hgt.toOnTime (ih' t (by omega) le_rfl) (Th.uncontested le_rfl) hw
        (ready_voted h G.counted hgt (h.joined t hw) fun u i hi X hX => voted_mono (Th.voted i (by omega) u X hX) hi) hl
    · rcases armed w t (fun i a b c => O.stayed (t + 1) (by omega) he w hw i a b (by omega)) (by omega) (by omega) ih' with low | ⟨⟨L, hL, hLC⟩, -⟩
      · exact (low.trans (h.climbs w _ _ (by omega))).trans (vote_root h qr hb hw)
      · exact hLC.ge.trans (vote_locks h qr hb hw ⟨_, Or.inl ⟨L, hL, rfl⟩, rfl⟩)
  refine ⟨all, fun w hg => thr w (fun i a b => all i a fun i' a' b' => hg i' a' (by omega)) hg, fun u hu s' h1 h2 => ?_⟩
  have hall : ∀ i, s₀ < i → i ≤ s' + 1 → All i C := fun i a b => all i a fun i' a' b' => by omega
  refine (armed u s' (fun i a b _ => hu i a b) h1 h2 fun i a b => hall i a (by omega)).imp id fun ⟨⟨L, hL, hLC⟩, hR⟩ => ?_
  have Th := thr (s' + 1) (fun i a b => hall i a (by omega)) fun i a b => by omega
  refine ⟨_, ⟨_, Or.inl (Or.inl ⟨_, ⟨L, hL, rfl⟩, rfl⟩), rfl⟩, (G.trim_keeps (Th.uncontested le_rfl) (fun w M hM => ?_) hLC hR).ge⟩
  obtain ⟨x, hx, h3⟩ := (G.sound (s' + 1)).voted w M hM
  exact h.tree _ _ _ (hall (s' + 1) (by omega) le_rfl x hx) h3

theorem survives : (r.outcome P).Survives k k ∧ q.Survives (r.outcome P) k k := by
  have h := G.chain
  obtain ⟨qr, hq⟩ := uncontestedReads G.counts G.domain G.knows G.finite G.chain G.law
  constructor
  · intro m e v s C O hs hC
    obtain ⟨all, thr, armed⟩ := G.outage O hs hC
    have h0 := O.short
    refine ⟨fun s' hs' hg => all _ (by omega) fun i h1 h2 => hg i h1 (by omega), fun s' hs' hg w hw => ?_, fun w hw s' h1 h2 E hE => ?_⟩
    · have Th := thr (s' + 1) fun i h1 h2 => hg i h1 (by omega)
      have hu : r.Uncontested P (s' + 1) C := Th.uncontested le_rfl
      refine ⟨in_output h G.counted qr (hg s' hs' le_rfl).toOnTime (all s' (by omega) fun i h1 h2 => hg i h1 h2.le) (hq ▸ hu) (root_one h qr hu w) hw, fun X hX => ?_⟩
      rcases vetoes_from hX with ⟨Y, hY, h1⟩ | ⟨E, hE, h1⟩
      · exact one_down h.tree (Th.fit s' (Nat.lt_succ_self s') w Y hY) le_rfl h1
      · obtain ⟨x, hx, h2⟩ := (G.sound (s' + 1)).voted w E hE
        exact h.tree _ _ _ (all (s' + 1) (by omega) (fun i a b => hg i a (by omega)) x hx) (h1.trans h2)
    · obtain ⟨⟨R, hR, hER⟩, hE⟩ := hE
      rcases armed w hw s' h1 h2 with low | ⟨X, hX, hCX⟩
      · exact h.tree _ _ R ((low.trans (h.climbs w _ _ (by omega))).trans (output_root qr hR)) hER
      · exact (hE X hX).elim (fun h1 => h.tree _ _ X hCX h1) fun h1 => Or.inl (hCX.trans h1)
  · rintro m e v s C O hs hC s' hs' hg w E ⟨L, hL, hEL⟩
    obtain ⟨all, -⟩ := G.outage O hs hC
    obtain ⟨x, hx, h2⟩ := (G.sound s').voted w L hL
    exact h.tree _ _ _ (all s' hs' hg x hx) (hEL.trans h2)
end Given
end

end Consensus.Layers.Optimistic
end

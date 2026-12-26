module
public import ConsensusLeanTest.Layers.Chain.Glue
public import ConsensusLeanTest.Layers.Framed.Obligations
public import ConsensusLeanTest.Layers.Paper.Obligations
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat

public section

/-! # The obligations give the claims when the chain and finality limit each other -/

namespace Consensus.Layers.Framed

open Chain Finality

/-- What is still to be proved about limits, for any locks, ballot and way of counting. -/
structure LimitsWork : Prop where
  finality : FromFinality
  reach : RootInReach
  reads : FramedReads
  agree : FramedAgree
  heads : FramedHeads
  moves : LimitsMove

variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B]

/-- What binds a node lies below finitely many results. -/
theorem locks_finite {P : Parts V B} {r : Run V B}
    (fin : ∀ X : B, ({Y | Y ≤ X} : Set B).Finite) (hl : r.Resting P) (v s votes) :
    (P.binds r v s votes).Finite := by
  have h : ∀ u j, {X | ∃ R, r.result u j = some R ∧ X ≤ R}.Finite := fun u j => by
    rcases r.result u j with _ | R
    · exact Set.finite_empty.subset fun X ⟨R, hR, _⟩ => Option.some_ne_none R hR.symm
    · exact (fin R).subset fun X ⟨R', hR, hX⟩ => Option.some.inj hR ▸ hX
  refine ((Set.finite_singleton ⊥).union ((Set.finite_Iio s).biUnion fun j _ =>
    Set.finite_iUnion fun u => h u j)).subset fun X hX => ?_
  rcases hl v s X (Or.inr ⟨votes, hX⟩) with h | ⟨j, hj, u, hu⟩
  · exact Or.inl h
  · exact Or.inr (Set.mem_biUnion hj (Set.mem_iUnion.2 ⟨u, hu⟩))

/-- If no lock of a slot before `n` is against `C`, no finalized block on a chain known in slot `n`
is. -/
theorem final_on {f : Record V B} {justified : B → Option (Nat × B)} {K : V → Nat → Known B}
    {P : Parts V B} {r : Run V B} {honest : Set V} (hf : f.Rules (twoThirds V B))
    (ht : Tied f justified K P r honest) (hq : 3 * honestᶜ.ncard < 2 * Nat.card V)
    (law : Lawful (fun v s => (K v s).limits f) P r) {C : B} {n : Nat}
    (stay : ∀ u, ∀ t < n, ∀ X ∈ P.holds r u t, OneChain C X) {u : V} {t : Nat} (htn : t ≤ n) {b : B}
    (hb : b ∈ (K u t).chains) {p : Nat × B} (hp : f.final b = some p) : OneChain C p.2 := by
  have below : ∀ {x i X}, i < n → X ∈ P.holds r x i → p.2 ≤ X → OneChain C p.2 := fun hi hX h =>
    (stay _ _ hi _ hX).elim (fun h' => hf.tree _ _ _ h' h) fun h' => Or.inr (h.trans h')
  obtain ⟨x, hx, hh⟩ : ∃ x ∈ honest, (x, p) ∈ f.leaving b := by
    by_contra hn
    have h1 := Set.ncard_le_ncard (s := {x | (x, p) ∈ f.leaving b}) (t := honestᶜ)
      (fun x hx hh => hn ⟨x, hh, hx⟩) (Set.toFinite _)
    have h2 : 2 * Nat.card V ≤ 3 * {x | (x, p) ∈ f.leaving b}.ncard :=
      (hf.finalize b p.1 p.2 hp).2.2.2.1
    omega
  obtain ⟨i, hi, ⟨X, hX, h⟩ | h⟩ := ht.signed u t b hb p.1 p.2 x hx hh
  · exact below (hi.trans_le htn) hX h
  · rcases law.root x i with h0 | ⟨y, j, hj, X, hX, h1⟩
    · exact (le_bot_iff.1 (h.trans h0.le)) ▸ Or.inr bot_le
    · exact below (hj.trans (hi.trans_le htn)) hX (h.trans h1)

/-- **A chain with any lock rules, whose limits come from finality.** All levels with limits get
their claims from here. `few` is what the locks need to survive an outage. -/
theorem LimitsWork.claims (w : LimitsWork) (h : ChainWorks) {size : Nat → Set V → Nat}
    {rank : B → Nat} {Λ : Locks V B} {b : Ballot V B} {k : Nat} {r : Run V B} {f : Record V B}
    {justified : B → Option (Nat × B)} {K : V → Nat → Known B} {honest : Set V} (hc : Counts size)
    (hi : rank.Injective) (hl : Λ.writes.Sound k) (hm : Λ.Lowers) (hb : Balloting b)
    (hs : ∀ s, b.Smooth s) (hf : f.Rules (twoThirds V B))
    (hq : 3 * honestᶜ.ncard < 2 * Nat.card V) :
    let Φ := fun v s => (K v s).limits f
    let P := (byWalkIn size rank Φ).with (Λ.within Φ) b
    ∀ outages : Prop, r.Follows P → Tied f justified K P r honest →
      (outages → r.Reading P → Λ.writes.Fair r P k ∧ Λ.writes.Covers k k ∧ Λ.Keeps r P) →
        Guarantees f K P r k outages := by
  intro Φ P outages hr ht hO
  have law := w.finality V B f justified K P r honest hf ht hq
  have below : ∀ v s x X, (x, X) ∈ r.seen v s 5 → ({Y | Y ≤ X} : Set B).Finite := fun v s x X hX =>
    (ht.knows.finite v (s + 1)).subset fun Y hY =>
      ht.knows.below v (s + 1) X (ht.knows.voted v s x X (Or.inl hX)) Y hY
  have cross : ∀ v s, (Φ v s).cross.Finite := fun v s => (ht.knows.finite v s).subset
    fun C ⟨_, W, hW, hC⟩ => ht.knows.below v s W hW.1 C hC
  obtain ⟨q, q1, q2⟩ := w.reads V B size rank Φ (Λ.within Φ) b r hc hr.tree cross hr law
  have c := h.counting V B P r hc hr
  have m := w.moves V B size rank Λ Φ b r hc
  have l := h.holding V B (byWalkIn size rank Φ) (Λ.within Φ) b r k hr.tree hl (m.lowers hm)
  obtain ⟨s1, s2⟩ := h.start V B P r k q c l.resting hb hr
  have live : (r.outcome P).Live k 0 := fun s p Q h3 h4 h5 _ => s2 s p Q h3 h4 h5 (hs _) fun hL =>
    w.agree V B size rank Φ (Λ.within Φ) b r hc below cross hr law q q1 q2 s
      (h3.1 s h3.2.1 le_rfl) hL
  have lasts : outages → r.Steady P k ∧ r.Covered P k k := fun ho =>
    have ⟨hF, hC, hK⟩ := hO ho q
    ⟨l.steady k hF, l.covered k k hC (m.keeps hr law hK)⟩
  have surv : outages → (r.outcome P).Survives k k := fun ho =>
    h.outage V B P r k k le_rfl q c (lasts ho).1 (lasts ho).2 hb hr
  refine ⟨s1, surv, fun ho m' e v s C O hsm hX n hn u t htn b' hb' p => final_on hf ht hq law
    (fun u t h' X hX' => h.stay V B P r k k le_rfl q c (lasts ho).1 (lasts ho).2 hb hr m' e v s C O
      hsm hX n hn u t (Nat.le_of_lt_succ h') X (Or.inl hX')) htn hb',
    fun few => ?_⟩
  have reach := w.reach V B f justified K P r honest hf ht few
  have hd := fun v s votes => w.heads V B size rank (Φ v (s + 1)) (P.binds r v s votes) s votes hi
    (cross v _) (reach v _) (m.fit v s votes)
  exact ⟨{
    heads := fun fin v s votes => (hd v s votes).1 (locks_finite fin l.resting v s votes)
      (l.together v s votes)
    safe := fun _ hg => hg.elim (fun h => h ▸ s1) False.elim
    live := fun _ hg => hg.elim (fun h => h ▸ live) False.elim
    survives := surv }, fun v s votes => (hd v s votes).2⟩

theorem claims (w : LimitsWork) (h : ChainWorks) (hn : Paper.NumbersCount) (hl : Paper.SlowLocks)
    (hF : Paper.SlowFair) (ho : Paper.OneProposal) {k : Nat} : Claims V B k := by
  intro rank r f justified K honest P hi hr hf ht hq
  obtain ⟨l1, -, l3⟩ := hl V B k
  obtain ⟨m1, m2⟩ := still (slowLocks (V := V) (B := B) k)
  exact w.claims h (size := fun _ A => A.ncard) (hn V) hi l1 m1 (ho V B).1 (ho V B).2 hf hq True hr
    ht fun _ q => ⟨hF V B P r k q (h.counting V B P r (hn V) hr) hr, l3, m2 r P⟩

end Consensus.Layers.Framed
end

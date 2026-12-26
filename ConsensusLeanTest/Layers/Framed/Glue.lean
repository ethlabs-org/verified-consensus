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
  domains : Domains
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
  rcases hl v s X (Or.inr (Or.inl ⟨votes, hX⟩)) with h | ⟨j, hj, u, hu⟩
  · exact Or.inl h
  · exact Or.inr (Set.mem_biUnion hj (Set.mem_iUnion.2 ⟨u, hu⟩))

/-- If no lock of a slot before `n` is against `C`, no finalized block is on a chain that somebody
has before the votes of slot `n` arrive. -/
theorem final_on {f : Record V B} {justified : B → Option (Nat × B)} {K : V → Nat → Known B}
    {P : Parts V B} {r : Run V B} {honest : Set V} (hf : f.Rules (twoThirds V B))
    (ht : Tied f justified K (P.locked r) r honest) (hq : 3 * honestᶜ.ncard < 2 * Nat.card V)
    (climbs : ∀ v t t', t ≤ t' → (K v t).root ≤ (K v t').root)
    (law : Lawful (fun v t => (K v t).limits f) P r) {C : B} {n : Nat}
    (stay : ∀ u, ∀ t < n, ∀ X ∈ P.holds r u t, OneChain C X) {u : V} {t : Nat} (htn : t ≤ 4 * n + 2)
    {b : B}    (hb : b ∈ r.has u t) {p : Nat × B} (hp : f.final b = some p) : OneChain C p.2 := by
  have below : ∀ {x i X}, i < n → X ∈ P.holds r x i → p.2 ≤ X → OneChain C p.2 := fun hi hX h =>
    (stay _ _ hi _ hX).elim (fun h' => hf.tree _ _ _ h' h) fun h' => Or.inr (h.trans h')
  obtain ⟨x, hx, hh⟩ : ∃ x ∈ honest, (x, p) ∈ f.leaving b := by
    by_contra hn
    have h1 := Set.ncard_le_ncard (s := {x | (x, p) ∈ f.leaving b}) (t := honestᶜ)
      (fun x hx hh => hn ⟨x, hh, hx⟩) (Set.toFinite _)
    have h2 : 2 * Nat.card V ≤ 3 * {x | (x, p) ∈ f.leaving b}.ncard :=
      (hf.finalize b p.1 p.2 hp).2.2.2.1
    omega
  obtain ⟨i, hi, w, ⟨h2, X, hX, h⟩ | h⟩ := ht.signed u t b hb p.1 p.2 x hx hh
  · exact below (by omega) hX h
  · replace h := h.trans (climbs w i (4 * n + 2) (by omega))
    rcases law.root w n with h0 | ⟨y, j, hj, X, hX, h1⟩
    · exact (le_bot_iff.1 (h.trans h0.le)) ▸ Or.inr bot_le
    · exact below hj hX (h.trans h1)

/-- **A chain with any lock rules, whose limits come from finality.** All levels with limits get
their claims from here. `few` is what the locks need to survive an outage. -/
theorem LimitsWork.claims (w : LimitsWork) (h : ChainWorks) {size : Nat → Set V → Nat}
    {rank : B → Nat} {dom : V → Nat → Set B} {Λ : Locks V B} {b : Ballot V B} {k : Nat}
    {r : Run V B} {f : Record V B}
    {justified : B → Option (Nat × B)} {K : V → Nat → Known B} {honest : Set V} (hc : Counts size)
    (hi : rank.Injective) (hl : Λ.writes.Sound k) (hm : Λ.Lowers) (hb : Balloting b)
    (hs : ∀ s, b.Smooth s) (hf : f.Rules (twoThirds V B))
    (hq : 3 * honestᶜ.ncard < 2 * Nat.card V) :
    let Φ := fun v t => (K v t).limits f
    let P := (byWalkIn size rank Φ dom).with (Λ.within Φ) b
    ∀ outages : Prop, Domain r dom → r.Follows P → Tied f justified K (P.locked r) r honest →
      (outages → r.Reading P → Λ.writes.Fair r P k ∧ Λ.writes.Covers k k ∧ Λ.Keeps r P) →
        Guarantees f K P r k outages (∃ v s, dom v s ≠ Set.univ) := by
  intro Φ P outages hd hr ht hO
  have law := w.finality V B f justified K P r honest hf ht hq hr.stores fun _ _ h => by
    simp [P, Count.with, Locks.held] at h
  have cross : ∀ v s, (Φ v s).cross.Finite := fun v s => (ht.knows.finite v s).subset
    fun C ⟨_, W, hW, hC⟩ => ht.knows.below v s W (ht.same v s ▸ hW.1) C hC
  obtain ⟨q, q1⟩ := w.reads V B size rank Φ dom (Λ.within Φ) b r hc hd ht.knows cross hr law
  have c := h.counting V B P r hc hr
  have m := w.moves V B size rank Λ Φ dom b r hc
  have l := h.holding V B (byWalkIn size rank Φ dom) (Λ.within Φ) b r k hr.tree hl (m.lowers hm)
  obtain ⟨s1, s2⟩ := h.start V B P r k q c l.resting hb hr
  have live : (r.outcome P).Live k 0 := fun s p Q h3 h4 _ => s2 s p Q h3 h4 (hs _) fun hL =>
    w.agree V B size rank Φ dom (Λ.within Φ) b r hc hd ht.knows cross hr law q q1 s
      (h3.1 s h3.2.1 le_rfl) hL
  have lasts : outages → r.Steady P k ∧ r.Covered P k k := fun ho =>
    have ⟨hF, hC, hK⟩ := hO ho q
    ⟨l.steady k hF, l.covered k k hC (m.keeps hr ht.knows law hK)⟩
  have surv : outages → (r.outcome P).Survives k k := fun ho =>
    h.outage V B P r k k le_rfl q c (lasts ho).1 (lasts ho).2 hb hr
  refine ⟨s1, surv, fun ho m' e v s C O hsm hX n hn u t htn b' hb' p => final_on (n := n + 2) hf
    ht hq hr.climbs law (fun u t h' X hX' => h.stay V B P r k k le_rfl q c (lasts ho).1
      (lasts ho).2 hb hr m' e v s C O hsm hX n hn u t (Nat.le_of_lt_succ h') X (Or.inl hX'))
        htn hb',
    fun few => ?_⟩
  have reach := w.reach V B f justified K _ r honest hf ht few
  have hh := fun v s (S : Look V B) => w.heads V B size rank (Φ v S.time)
    (if S.time = 4 * s + 5 then dom v s else Set.univ) (P.binds r v s S) s S hi (cross v _)
      (reach v _) (fun W hW => hW.2.1) (m.fit v s S)
  have e : ∀ v s t, forHead Φ dom v s t =
      (Φ v t).inside (if t = 4 * s + 5 then dom v s else Set.univ) := fun v s t => by
    unfold forHead
    split
    · rfl
    · exact congrArg (Limits.mk _) (Set.ext fun _ => ⟨fun h => ⟨h, fun _ => trivial⟩, And.left⟩)
  have hH : ∀ {v s} {S : Look V B} {H}, r.Head P v s S H ↔
      let L := (Φ v S.time).inside (if S.time = 4 * s + 5 then dom v s else Set.univ)
      (byScore size rank L.cross L.stop s S).IsEnd (insert (Φ v S.time).root (P.binds r v s S)) H :=
    fun {v s S H} => by
      change (let L := forHead Φ dom v s S.time
        (byScore size rank L.cross L.stop s S).IsEnd (insert L.root (P.binds r v s S)) H) ↔ _
      rw [e]
      exact Iff.rfl
  exact ⟨{
    heads := fun fin v s S _ =>
      have ⟨H, h1⟩ := (hh v s S).1 (locks_finite fin l.resting v s S) (l.together v s S)
      ⟨H, hH.2 h1⟩
    safe := fun _ hg => hg.elim (fun h => h ▸ s1) False.elim
    live := fun _ hg => hg.elim (fun h => h ▸ live) False.elim
    survives := surv }, fun v s S H h1 => ((hh v s S).2 H (hH.1 h1)).imp_right fun ⟨h2, h3⟩ =>
      ⟨⟨v, s, fun h4 => h2 (by rw [h4, ite_self])⟩, h3⟩⟩

theorem claims (w : LimitsWork) (h : ChainWorks) (hn : Paper.NumbersCount) (hl : Paper.SlowLocks)
    (hF : Paper.SlowFair) (ho : Paper.OneProposal) {k : Nat} : Claims V B k := by
  intro rank r f justified K honest P hi hr hf ht hq
  obtain ⟨l1, -, l3⟩ := hl V B k
  obtain ⟨m1, m2⟩ := still (slowLocks (V := V) (B := B) k)
  have g := w.claims h (size := fun _ A => A.ncard) (hn V) hi l1 m1 (ho V B).1 (ho V B).2 hf hq True
    (w.domains V B P r hr ht.knows).2 hr ht fun _ q =>
      ⟨hF V B P r k q (h.counting V B P r (hn V) hr) hr, l3, m2 r P⟩
  exact ⟨g.safe, g.survives, g.final, fun few => ⟨(g.all few).1, fun v s S H hH =>
    ((g.all few).2 v s S H hH).imp_right fun ⟨⟨_, _, h⟩, _⟩ => absurd rfl h⟩⟩

end Consensus.Layers.Framed
end

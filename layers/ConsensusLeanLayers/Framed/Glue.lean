module
public import ConsensusLeanLayers.Chain.Glue
public import ConsensusLeanLayers.Framed.Obligations
public import ConsensusLeanLayers.Paper.Obligations
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat

public section

/-! # The obligations give the claims when the chain and finality limit each other -/

namespace Consensus.Layers.Framed

open Chain Finality

/-- What is still to be proved about limits, for any locks, ballot and way of counting. -/
structure LimitsWork : Prop where
  domains : Domains
  finality : FromEnough
  reach : RootStays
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

omit [Finite V] in
/-- If no lock of a slot before `n` is against `C`, no finalized block is on a chain that somebody
has before the votes of slot `n` arrive. -/
theorem final_on {f : Record V B} {justified : B → Option (Nat × B)} {K : V → Nat → Known B}
    {P : Parts V B} {r : Run V B} {enough : B → Set V → Prop} (hf : f.Rules enough)
    (ht : Backed f justified K (P.locked r) r enough)
    (climbs : ∀ v t t', t ≤ t' → (K v t).root ≤ (K v t').root)
    (law : Lawful (fun v t => (K v t).limits f) P r) {C : B} {n : Nat}
    (stay : ∀ u, ∀ t < n, ∀ X ∈ P.holds r u t, OneChain C X) {u : V} {t : Nat} (htn : t ≤ 4 * n + 2)
    {b : B} (hb : b ∈ r.has u t) {p : Nat × B} (hp : f.final b = some p) : OneChain C p.2 := by
  have below : ∀ {x i X}, i < n → X ∈ P.holds r x i → p.2 ≤ X → OneChain C p.2 := fun hi hX h =>
    (stay _ _ hi _ hX).elim (fun h' => hf.tree _ _ _ h' h) fun h' => Or.inr (h.trans h')
  obtain ⟨i, hi, w, ⟨h2, X, hX, h⟩ | h⟩ := ht.backed u t b hb p (hf.decided hp)
  · exact below (by omega) hX h
  · replace h := h.trans (climbs w i (4 * n + 2) (by omega))
    rcases law.root w n with h0 | ⟨y, j, hj, X, hX, h1⟩
    · exact (le_bot_iff.1 (h.trans h0.le)) ▸ Or.inr bot_le
    · exact below hj hX (h.trans h1)

omit [Finite V] in
/-- **What is left once the chain is safe and live**: that there is a head, and that it is a block
where it may stop. The outcome `o` can ask more of a good slot than `Run.outcome` does. `P` can have
any locks and any ballot, and `size v s t` is how node `v` counts slot `s` at time `t`.
-/
theorem LimitsWork.finish (w : LimitsWork) {size : V → Nat → Nat → Nat → Set V → Nat}
    {rank : B → Nat}
    {dom : V → Nat → Set B} {f : Record V B} {K : V → Nat → Known B} {P : Parts V B} {r : Run V B}
    {k : Nat} {outages frozen few : Prop} {o : Outcome V B} (hi : rank.Injective)
    (hP : ∀ v s L S, P.heads v s L S =
      (byWalkIn (size v s S.time) rank (fun v t => (K v t).limits f) dom).heads v s L S)
    (hz : (∃ v s, dom v s ≠ Set.univ) → frozen)
    (cross : ∀ v t, ((K v t).limits f).cross.Finite)
    (reach : few → ∀ v t, (K v t).root ∈ ((K v t).limits f).cross)
    (fit : ∀ v s S, ∀ X ∈ P.binds r v s S, ((K v S.time).limits f).Fits X)
    (one : (∀ X : B, ({Y | Y ≤ X} : Set B).Finite) →
      ∀ v s S, ∀ X ∈ P.binds r v s S, ∀ Y ∈ P.binds r v s S, OneChain X Y)
    (fin : (∀ X : B, ({Y | Y ≤ X} : Set B).Finite) → ∀ v s S, (P.binds r v s S).Finite)
    (hh : ∀ v s, (r.outcome P).hasHead v s → o.hasHead v s) (safe : o.Safe k 0) (live : o.Live k 0)
    (surv : outages → o.Survives k k) (final : outages → FinalStays f P r k o) :
    Guarantees f K P r k outages frozen few o := by
  set Φ := fun v t => (K v t).limits f
  have h1 := fun off v s (S : Look V B) => w.heads V B (size v s S.time) rank (Φ v S.time)
    (if S.time = 4 * s + 5 then dom v s else Set.univ) (P.binds r v s S) s S hi (cross v _)
      (reach off v _) (fun W hW => hW.2.1) (fit v s S)
  have e : ∀ v s t, forHead Φ dom v s t =
      (Φ v t).inside (if t = 4 * s + 5 then dom v s else Set.univ) := fun v s t => by
    unfold forHead
    split
    · rfl
    · exact congrArg (Limits.mk _) (Set.ext fun _ => ⟨fun h => ⟨h, fun _ => trivial⟩, And.left⟩)
  have hH : ∀ {v s} {S : Look V B} {H}, r.Head P v s S H ↔
      let L := (Φ v S.time).inside (if S.time = 4 * s + 5 then dom v s else Set.univ)
      (byScore (size v s S.time) rank L.cross L.stop s S).IsEnd
        (insert (Φ v S.time).root (P.binds r v s S)) H :=
    fun {v s S H} => by
      change H ∈ P.heads v s (P.binds r v s S) S ↔ _
      rw [hP]
      change (let L := forHead Φ dom v s S.time
        (byScore (size v s S.time) rank L.cross L.stop s S).IsEnd
          (insert L.root (P.binds r v s S)) H) ↔ _
      rw [e]
      exact Iff.rfl
  exact ⟨safe, live, surv, final, fun off hf v s => hh v s fun S _ =>
      have ⟨H, h2⟩ := (h1 off v s S).1 (fin hf v s S) (one hf v s S)
      ⟨H, hH.2 h2⟩,
    fun off v s S H h2 => ((h1 off v s S).2 H (hH.1 h2)).imp_right fun ⟨h3, h4⟩ =>
      ⟨⟨hz ⟨v, s, fun h5 => h3 (by rw [h5, ite_self])⟩,
        by_contra fun h5 => h3 (ite_eq_right h5)⟩, h4⟩⟩

/-- **A chain with any lock rules, whose limits come from finality**, whatever is `enough` for
finality. All levels with limits get their claims from here. `outages` is what the locks need to
survive an outage, and `few` a condition under which finality does not rule itself out. -/
theorem LimitsWork.guarantees (w : LimitsWork) (h : ChainWorks) {size : Nat → Set V → Nat}
    {rank : B → Nat} {dom : V → Nat → Set B} {Λ : Locks V B} {b : Ballot V B} {k : Nat}
    {r : Run V B} {f : Record V B}
    {justified : B → Option (Nat × B)} {K : V → Nat → Known B}
    {enough : B → Set V → Prop} {few : Prop} (hc : Counts size)
    (hi : rank.Injective) (hl : Λ.writes.Sound k) (hm : Λ.Lowers) (hb : Balloting b)
    (hs : ∀ s, b.Smooth s) (hf : f.Rules enough) (hd : few → f.Binds) :
    let Φ := fun v t => (K v t).limits f
    let P := (byWalkIn size rank Φ dom).with (Λ.within Φ) b
    ∀ outages : Prop, Domain r dom → r.Follows P → Backed f justified K (P.locked r) r enough →
      (outages → r.Reading P → Λ.writes.Fair r P k ∧ Λ.writes.Covers k k ∧ Λ.Keeps r P) →
        Guarantees f K P r k outages (∃ v s, dom v s ≠ Set.univ) few := by
  intro Φ P outages hdom hr ht hO
  have law := w.finality V B f justified K P r enough hf ht hr.stores fun _ _ h => by
    simp [P, Count.with, Locks.held] at h
  have cross : ∀ v s, (Φ v s).cross.Finite := fun v s => (ht.knows.finite v s).subset
    fun C ⟨_, W, hW, hC⟩ => ht.knows.below v s W (ht.same v s ▸ hW.1) C hC
  obtain ⟨q, q1⟩ := w.reads V B size rank Φ dom (Λ.within Φ) b r hc hdom ht.knows cross hr law
  have c := h.counting V B P r hc hr
  have m := w.moves V B size rank Λ Φ dom b r hc
  have l := h.holding V B (byWalkIn size rank Φ dom) (Λ.within Φ) b r k hr.tree hl (m.lowers hm)
  obtain ⟨s1, s2⟩ := h.start V B P r k q c l.resting hb hr
  have live : (r.outcome P).Live k 0 := fun s p Q h3 h4 _ => s2 s p Q h3 h4 (hs _) fun hL =>
    w.agree V B size rank Φ dom (Λ.within Φ) b r hc hdom ht.knows cross hr law q q1 s
      (h3.1 s h3.2.1 le_rfl) hL
  have lasts : outages → r.Steady P k ∧ r.Covered P k k := fun ho =>
    have ⟨hF, hC, hK⟩ := hO ho q
    ⟨l.steady k hF, l.covered k k hC (m.keeps hr ht.knows law hK)⟩
  have surv : outages → (r.outcome P).Survives k k := fun ho =>
    h.outage V B P r k k le_rfl q c (lasts ho).1 (lasts ho).2 hb hr
  exact w.finish (size := fun _ _ _ => size) hi (fun _ _ _ _ => rfl) id cross
    (fun off => w.reach V B f justified K _ r _ enough hf ht.toTied (hd off)) m.fit
    (fun _ => l.together) (fun fin => locks_finite fin l.resting) (fun _ _ => id) s1 live surv
    fun ho m' e v s C O hsm hX n hn u t htn b' hb' p => final_on (n := n + 2) hf ht hr.climbs
      law (fun u t h' X hX' => h.stay V B P r k k le_rfl q c (lasts ho).1 (lasts ho).2 hb hr m' e
        v s C O hsm hX n hn u t (Nat.le_of_lt_succ h') X (Or.inl hX')) htn hb'

/-- **Two thirds by number**: if more than a third of the validators are honest, no votes are enough
without an honest one. -/
theorem honest_votes {V B : Type} [Finite V] {honest : Set V}
    (hq : 3 * honestᶜ.ncard < 2 * Nat.card V) :
    ∀ (T : B) S, twoThirds V B T S → (S ∩ honest).Nonempty := by
  intro T S hS
  by_contra hn
  have h1 := Set.ncard_le_ncard (s := S) (t := honestᶜ) (fun x hx hh => hn ⟨x, hx, hh⟩)
    (Set.toFinite _)
  unfold twoThirds at hS
  omega

omit [OrderBot B] in
/-- If fewer than a third committed the offence, nothing is disputed. -/
theorem undisputed {f : Record V B} (hf : f.Rules (twoThirds V B))
    (few : 3 * {v | f.Offends v}.ncard < Nat.card V) : ∀ b b' h T T', f.final b = some (h, T) →
      Record.Passed (twoThirds V B) (f.leaving b') (h, T') → T = T' := by
  intro b b' h T T' hT hq
  by_contra hne
  have h6 := (hf.finalize b h T hT).2.2.2.2
  have h7 := Set.ncard_union_add_ncard_inter {x | (x, h, T) ∈ f.finalizing b}
    {x | (x, h, T') ∈ f.leaving b'}
  have h8 := Set.ncard_le_ncard (s := {x | (x, h, T) ∈ f.finalizing b} ∩
    {x | (x, h, T') ∈ f.leaving b'}) (t := {v | f.Offends v})
    (fun x hx => ⟨b, b', h, T, T', hne, hx.1, hx.2⟩) (Set.toFinite _)
  have h9 := Set.ncard_le_ncard (Set.subset_univ ({x | (x, h, T) ∈ f.finalizing b} ∪
    {x | (x, h, T') ∈ f.leaving b'})) (Set.toFinite _)
  rw [Set.ncard_univ] at h9
  unfold Record.Passed twoThirds at h6 hq
  omega

omit [OrderBot B] in
/-- So no chain decided on another block where one is finalized. -/
theorem _root_.Consensus.Layers.Finality.Record.Rules.sole {f : Record V B}
    {justified : B → Option (Nat × B)} (hf : f.Rules (twoThirds V B))
    (few : 3 * {v | f.Offends v}.ncard < Nat.card V) : f.Sole justified (twoThirds V B) :=
  fun b b' h T T' hT hd => undisputed hf few b b' h T T' hT hd.2.1

omit [OrderBot B] in
/-- **Finality does not rule itself out if fewer than a third offend.** -/
theorem _root_.Consensus.Layers.Finality.Record.Rules.binds {f : Record V B}
    (hf : f.Rules (twoThirds V B)) (few : 3 * {v | f.Offends v}.ncard < Nat.card V) : f.Binds :=
  hf.binds_of (justified := fun _ => none) (hf.sole few)

/-- `LimitsWork.guarantees` with two thirds by number. -/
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
        Guarantees f K P r k outages (∃ v s, dom v s ≠ Set.univ) :=
  fun o hd hr ht => w.guarantees h hc hi hl hm hb hs hf hf.binds o hd hr
    (ht.toBacked (honest_votes hq))

theorem claims (w : LimitsWork) (h : ChainWorks) (hn : Paper.NumbersCount) (hl : Paper.SlowLocks)
    (hF : Paper.SlowFair) (ho : Paper.OneProposal) {k : Nat} : Claims V B k := by
  intro rank r f justified K honest P hi hr hf ht hq
  obtain ⟨l1, -, l3⟩ := hl V B k
  obtain ⟨m1, m2⟩ := still (slowLocks (V := V) (B := B) k)
  have g := w.claims h (size := fun _ A => A.ncard) (hn V) hi l1 m1 (ho V B).1 (ho V B).2 hf hq True
    (w.domains V B P r hr ht.knows).2 hr ht fun _ q =>
      ⟨hF V B P r k q (h.counting V B P r (hn V) hr) hr, l3, m2 r P⟩
  exact ⟨g.safe, g.live, g.survives, g.final, g.heads, fun few v s S H hH =>
    (g.stops few v s S H hH).imp_right fun ⟨⟨⟨_, _, h⟩, _⟩, _⟩ => absurd rfl h⟩

end Consensus.Layers.Framed
end

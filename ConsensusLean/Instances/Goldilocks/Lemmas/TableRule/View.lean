module
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Split
public import ConsensusLean.Instances.Goldilocks.TableRule.View
import Mathlib.Tactic.NormNum

public section

/-! # The neutral definition, from the one on a Goldilocks node

At `views M N` the definitions of `Spec/Dynamic` say what those of `TableRule` say at `N`: the
weight bounds are the same (`regimes_healthy`, `regimes_sleepy`, `regimes_outage`), and the other
clauses follow (`accountable_of_shared`, `requestsRun_view`, `changesOccur_view`). -/

namespace Consensus.Goldilocks.TableRule
open Model FG

variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V} {L : Leaders F} {K : Advert} {M : Mechanism}
  {N : ∀ pub : Public, 1 ≤ pub.n → Host F pub} {rho : Run F E}

omit [DecidableEq V] in
theorem views_eq (hn : 1 ≤ Fintype.card V) : views M N (pubOf E) = (N (pubOf E) hn).view M := by
  unfold views
  exact dite_eq_left hn

/-- What the tables at the head's chain satisfy, the sets of every next step satisfy. -/
theorem nextSets_view {pub : Public} {N : Host F pub} {st : (F pub).State} {P : List Tx → Prop}
    (h0 : M.tables N.P.fg (headChain (N.node st) (N.now st)) ≠ [])
    (h : ∀ H ∈ M.tables N.P.fg (headChain (N.node st) (N.now st)), P H) :
    Dynamic.NextSets (N.view M) st P := by
  refine ⟨⟨(_, ⟨0, 0, ⟨0, N.P.fg.hn⟩, [], 0⟩), rfl⟩, fun s hs => ?_⟩
  change s.1 = _ at hs
  change M.tables N.P.fg s.1 ≠ [] ∧ ∀ H ∈ M.tables N.P.fg s.1, P H
  rw [hs]
  exact ⟨h0, h⟩

/-- The weight bound of the healthy case is the one on a Goldilocks node. -/
theorem faultsBelow_view (hn : 1 ≤ Fintype.card V) :
    Dynamic.FaultsBelow K (views M N (pubOf E)) rho ↔ FaultsBelow K M (N (pubOf E) hn) rho := by
  rw [views_eq hn]
  exact ⟨fun h v i c b hf => h v i (c, b) hf, fun h v i s hf => h v i s.1 s.2 hf⟩

theorem noFaultyQuorum_view (hn : 1 ≤ Fintype.card V) :
    Dynamic.NoFaultyQuorum (views M N (pubOf E)) rho ↔ NoFaultyQuorum M (N (pubOf E) hn) rho := by
  rw [views_eq hn]
  exact ⟨fun h v i c b hf => h v i (c, b) hf, fun h v i s hf => h v i s.1 s.2 hf⟩

theorem regimes_healthy (hn : 1 ≤ Fintype.card V) {g : Time} :
    (Dynamic.regimes L K (views M N)).healthy rho g ↔ (weighted L K M N).healthy rho g :=
  and_congr Iff.rfl ((faultsBelow_view hn).trans ⟨fun h _ => h, fun h => h hn⟩)

theorem regimes_sleepy (hn : 1 ≤ Fintype.card V) :
    (Dynamic.regimes L K (views M N)).sleepy rho ↔ (weighted L K M N).sleepy rho :=
  and_congr Iff.rfl ((noFaultyQuorum_view hn).trans ⟨fun h _ => h, fun h => h hn⟩)

theorem regimes_outage (hn : 1 ≤ Fintype.card V) {T b₀ b₁ : Time} :
    (Dynamic.regimes L K (views M N)).outage rho T b₀ b₁ ↔
      (weighted L K M N).outage rho T b₀ b₁ :=
  and_congr Iff.rfl ((noFaultyQuorum_view hn).trans ⟨fun h _ => h, fun h => h hn⟩)

theorem accountable_of_shared (hn : 1 ≤ Fintype.card V) {g : O.Id}
    (h : SharedAccountable K M (N (pubOf E) hn) rho g) :
    Dynamic.WeightAccountable (views M N (pubOf E)) rho K.params.α g := by
  rw [views_eq hn]
  intro u i v j hu hv
  refine (h u i v j hu hv).imp_right ?_
  rintro ⟨H, _, c₁, b, c₂, d₁, e, d₂, rfl, hc, hd, h1, h2, p1, p2, t1, t2, w, -, a, -⟩
  exact ⟨(c₁, b), (d₁, e), H, ⟨⟨c₂, (List.append_assoc c₁ [b] c₂).trans hc.symm⟩, p1⟩,
    fun x => h1 x.1,
    ⟨⟨d₂, (List.append_assoc d₁ [e] d₂).trans hd.symm⟩, p2⟩, fun x => h2 x.1, t1, t2, w, a⟩

/-- Conflicting final reads are accountable at the view if they are at every node, also without
validators. -/
theorem accountable_view {α : ℚ} (hα : K.params.α = α) {g : O.Id} {C : Prop}
    (h : ∀ hn : 1 ≤ Fintype.card V, SharedAccountable K M (N (pubOf E) hn) rho g ∨ C) :
    Dynamic.WeightAccountable (views M N (pubOf E)) rho α g ∨ C := by
  subst hα
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hn
  · have : IsEmpty V := Fintype.card_eq_zero_iff.1 h0
    exact Or.inl fun u => isEmptyElim u
  · exact (h hn).imp_left (accountable_of_shared hn)

theorem requestsRead_view
    (h : ∀ hn : 1 ≤ Fintype.card V, ∀ g, O.output .final = some g →
      (∀ v i, HonestCut rho v i →
        ∀ x ∈ txs (finalChain (nodeAt (N (pubOf E) hn) rho v i)), x ∈ rho.readIdx g v i) ∨
      rho.HashCollision) : Dynamic.RequestsRead (views M N) rho := by
  intro g hg
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hn
  · have : IsEmpty V := Fintype.card_eq_zero_iff.1 h0
    exact Or.inl fun v => isEmptyElim v
  · rw [views_eq hn]
    exact (h hn g hg).imp_left fun h v i hv x hx => h v i hv x (List.mem_of_mem_filter hx)

omit [DecidableEq V] in
/-- Where there is room there is a validator. -/
theorem room_pos (h : K.params.Room (Fintype.card V)) : 1 ≤ Fintype.card V := by
  by_contra h0
  have := h.1
  rw [show Fintype.card V = 0 by omega] at this
  norm_num at this

/-- Without validators nobody reads. -/
theorem sleepyRun_empty [IsEmpty V] {s : Prop} {o : Time → Time → Time → Prop} :
    SleepyRun L K rho s o :=
  ⟨fun _ _ _ _ _ => ⟨fun u => isEmptyElim u, fun u => isEmptyElim u⟩,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ v => isEmptyElim v, fun _ _ _ _ _ _ u => isEmptyElim u⟩

theorem healthyRun_empty [IsEmpty V] {h : Time → Prop} : HealthyRun L K rho h :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ v => isEmptyElim v,
    fun _ _ _ _ _ _ _ _ => ⟨fun u => isEmptyElim u, fun u => isEmptyElim u⟩⟩

theorem requestsRun_empty [IsEmpty V] {W : ∀ pub, Dynamic.SetView F pub} {D : K.Idx → Nat} :
    Dynamic.RequestsRun L K W D rho :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ v => isEmptyElim v, fun _ _ _ _ u => isEmptyElim u⟩

/-- The guarantees under the regimes, from those on a Goldilocks node. -/
theorem requestsRun_view (hn : 1 ≤ Fintype.card V) {D : K.Idx → Nat → Nat} {D' : K.Idx → Nat}
    (hD : ∀ i m, D i m = D' i) (h : Split.SetCorrect L K M D (N (pubOf E) hn) rho) :
    Dynamic.RequestsRun L K (views M N) D' rho where
  finalized i gst hh led := by
    rw [views_eq hn]
    exact h.requested i gst hh.1 ((faultsBelow_view hn).1 hh.2) led
  effective i gst hh led u k v j hu hj hr ht := by
    rw [views_eq hn]
    refine (fun e => nextSets_view e.1 e.2)
      (h.effective i gst hh.1 ((faultsBelow_view hn).1 hh.2) led u k v j hu hj hr ?_)
    unfold takesEffect
    rw [hD]
    exact ht

theorem sleepyOccurs_view (hn : 1 ≤ Fintype.card V) (h : SleepyOccurs L K (weighted L K M N) V) :
    SleepyOccurs L K (Dynamic.regimes L K (views M N)) V := by
  have e1 {E : Env V} {rho : Run F E} := regimes_sleepy (L := L) (K := K) (M := M) (N := N)
    (rho := rho) hn
  have e2 {E : Env V} {rho : Run F E} {T b₀ b₁} := regimes_outage (L := L) (K := K) (M := M)
    (N := N) (rho := rho) hn (T := T) (b₀ := b₀) (b₁ := b₁)
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  constructor <;> simp only [SleepyLed, e1, e2] <;> assumption

theorem occurs_view (hn : 1 ≤ Fintype.card V) (h : Occurs L K (weighted L K M N) V) :
    Occurs L K (Dynamic.regimes L K (views M N)) V := by
  have e1 {E : Env V} {rho : Run F E} {g} := regimes_healthy (L := L) (K := K) (M := M) (N := N)
    (rho := rho) hn (g := g)
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨sleepyOccurs_view hn h0, ?_, ?_⟩ <;> simp only [HealthyLed, e1] <;> assumption

theorem changesOccur_view (hn : 1 ≤ Fintype.card V) {D : K.Idx → Nat → Nat} {D' : K.Idx → Nat}
    (hD : ∀ i m, D i m = D' i) (h : Split.ChangesOccur L K M D N V hn) :
    Dynamic.ChangesOccur L K (views M N) D' V := by
  have eff {E : Env V} {rho : Run F E} {P} (x : TakesEffect L K M D (N (pubOf E) hn) rho P) :
      Dynamic.TakesEffect L K (views M N) D' rho P := by
    obtain ⟨i, gst, u, k, v, j, pre, x, post, o, hs, hf, led, hu, hq, hx, hP, hfr, hw, hj, hr, ht,
      hne, hall⟩ := x
    unfold takesEffect at ht
    rw [hD] at ht
    refine ⟨i, gst, u, k, v, j, pre, x, post, o, ⟨hs, (faultsBelow_view hn).2 hf⟩, led, hu, ?_, hx,
      hP, hfr, hw, hj, hr, ht, ?_⟩ <;> rw [views_eq hn]
    exacts [hq, nextSets_view hne hall]
  have used {E : Env V} {rho : Run F E} {t} (x : TablesUsed M (N (pubOf E) hn) rho t) :
      Dynamic.ChangedSetsUsed (views M N) rho t := by
    obtain ⟨v, i, c, b, hv, hi, ha, hne, hall⟩ := x
    unfold Dynamic.ChangedSetsUsed
    rw [views_eq hn]
    exact ⟨v, i, (c, b), hv, hi, ha, hne, hall⟩
  obtain ⟨⟨E₁, r₁, c₁, t₁⟩, ⟨E₂, r₂, c₂, t₂⟩, ⟨E₃, r₃, c₃, s₃, t₃⟩,
    ⟨E₄, r₄, T, b₀, b₁, c₄, s₄, t₄⟩, ⟨E₅, r₅, i, g, v, j, c₅, s₅, led, ⟨c, b, f⟩, h1, h2⟩⟩ := h
  refine ⟨⟨E₁, r₁, c₁, eff t₁⟩, ⟨E₂, r₂, c₂, eff t₂⟩,
    ⟨E₃, r₃, c₃, (regimes_sleepy hn).2 s₃, used t₃⟩,
    ⟨E₄, r₄, T, b₀, b₁, c₄, (regimes_outage hn).2 s₄, used t₄⟩,
    ⟨E₅, r₅, i, g, v, j, c₅, (regimes_healthy hn).2 s₅, led, ?_, h1, h2⟩⟩
  rw [views_eq hn]
  exact ⟨(c, b), f⟩

end Consensus.Goldilocks.TableRule
end

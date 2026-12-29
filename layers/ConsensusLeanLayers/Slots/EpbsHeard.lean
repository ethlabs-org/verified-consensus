module
public import ConsensusLeanLayers.Slots.EpbsGoodObligations
import ConsensusLeanLayers.Slots.EpbsRuns
import ConsensusLeanLayers.Slots.EpbsSigns

public section

set_option linter.style.longLine false

/-! # Others whose vote reaches nobody can be left out

The rules of the level name the others only where a node has their vote. So a run of the level stays
one when all other others are left out (`fewer_others`, `heardRuns`). -/

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks Chain Epbs TodayEpbs

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
  {r : (epbsSystem ep V).Run}

section Others

variable {B : Type} [PartialOrder B] [OrderBot B] {R : Chain.Run V B} {o : Nat → Set V}
  {Λ : Locks V B} {Φ : V → Nat → Framed.Limits B} {e : Fresh B} {q : Quick V B}
  {b : Chain.Ballot V B}

omit [Fintype V] [DecidableEq V] [Nonempty V] in
/-- The locks of a node do not depend on who the others are. -/
theorem stock_others (v : V) (s : Nat) :
    q.stock Λ Φ e b { R with others := o } v s = q.stock Λ Φ e b R v s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    unfold Quick.stock
    rw [ih]
    rfl

variable {c : Chain.Count V B}

omit [Fintype V] [DecidableEq V] [Nonempty V] in
theorem binds_others : (c.withQuick Λ Φ e q b).binds { R with others := o } =
    (c.withQuick Λ Φ e q b).binds R := by
  funext v s S
  unfold Count.withQuick
  dsimp only
  rw [stock_others]

omit [Fintype V] [DecidableEq V] [Nonempty V] in
theorem holds_others : (c.withQuick Λ Φ e q b).holds { R with others := o } =
    (c.withQuick Λ Φ e q b).holds R := by
  funext v s
  unfold Count.withQuick
  dsimp only
  rw [stock_others]

omit [Fintype V] [DecidableEq V] [Nonempty V] in
/-- **Which rules survive fewer others.** A run of the level stays one with fewer others, if all
those stay whose vote a node has, or had when it confirmed a block early. All other rules say
nothing of the others, or only of the locks of nodes, and these do not depend on the others. -/
theorem fewer_others {B : Type} [PartialOrder B] [OrderBot B] {onPayload : B → Prop} {k c : Nat}
    {committee : Nat → Set V} {slot rank : B → Nat} {R : Chain.Run V (Place onPayload)}
    {P : Mail V B} {f : Finality.Record V (Place onPayload)}
    {justified : Place onPayload → Option (Nat × Place onPayload)}
    {K : V → Nat → Framed.Known (Place onPayload)} {honest : Set V} {q : Quick V (Place onPayload)}
    (h : TodayEpbsQuick.Runs k c committee slot rank R P f justified K honest q)
    (sub : ∀ s, o s ⊆ R.others s)
    (seen : ∀ v s d x X, (x, X) ∈ R.seen v s d → x ∈ R.others s → x ∈ o s)
    (wrote : ∀ v s, ∀ w ∈ q.all v s, ∀ x X, (x, X) ∈ w.votes.all → x ∈ R.others s → x ∈ o s)
    (fin : ∀ v t, ∀ b ∈ R.has v t, ∀ e T, ∀ u ∈ honest, (u, e, T) ∈ f.finalizing b →
      ∃ t' < t, ∃ b', Finality.Record.Passed (Finality.twoThirds V (Place onPayload)) (f.leaving b') (e, T) ∧ ∀ x ∈ honest, (x, e, T) ∈ f.leaving b' →
        ∃ t'', (t'' < t' ∨ t'' = t' ∧ ∃ s, t' = 4 * s + 1 ∧ (committee s).ncard ≤ 2 * (o s).ncard) ∧
          ∃ w, q.locked (TodayEpbsQuick.protocol slot rank k c committee (fun v t => (K v t).limits f) R P q) R w t'' T ∨ T ≤ (K w t'').root) :
    TodayEpbsQuick.Runs k c committee slot rank { R with others := o } P f justified K honest q := by
  let G := TodayEpbsQuick.protocol slot rank k c committee (fun v t => (K v t).limits f) R P q
  have head : ∀ {v s S H}, R.Head G v s S H → Chain.Run.Head { R with others := o } G v s S H := fun h => by
    unfold Chain.Run.Head
    rw [show G.binds { R with others := o } = G.binds R from binds_others]
    exact h
  have locked : ∀ {w t T}, q.locked G R w t T → q.locked G { R with others := o } w t T := fun h => by
    unfold Quick.locked Chain.Parts.locked at h ⊢
    rw [show G.holds { R with others := o } = G.holds R from holds_others]
    exact h
  have F := h.chain.chain
  have Q := h.quick
  exact
    { h with
      chain := { h.chain with
        chain := { F with
          genuine := fun v s d x X h => ⟨(F.genuine v s d x X h).1.imp_right (seen v s d x X h), (F.genuine v s d x X h).2⟩
          votes := fun s v hv => let ⟨H, h1, h2⟩ := F.votes s v hv; ⟨H, head h1, h2⟩
          proposes := fun s p Q hQ => let ⟨h1, h2, h3, H, h4, h5⟩ := F.proposes s p Q hQ; ⟨h1, h2, h3, H, head h4, h5⟩ }
        placed := { h.chain.placed with }
        tied := { h.chain.tied with
          signed := fun v t b hb e T u hu ht =>
            let ⟨t', h1, w, h2⟩ := h.chain.tied.signed v t b hb e T u hu ht
            ⟨t', h1, w, h2.imp_left (·.imp_left locked)⟩ } }
      quick := { Q with
        members := fun s => (Set.union_subset_union_right _ (sub s)).trans (Q.members s)
        genuine := fun v s w hw => ⟨(Q.genuine v s w hw).1, fun x X h => ⟨((Q.genuine v s w hw).2 x X h).1.imp_right (wrote v s w hw x X h), ((Q.genuine v s w hw).2 x X h).2⟩⟩
        may := fun v s => by rw [stock_others]; exact Q.may v s
        must := fun v s => by rw [stock_others]; exact Q.must v s }
      timed := { h.timed with
          moments := fun v s d hd w hw => let ⟨N, B, e⟩ := h.timed.moments v s d hd w hw; ⟨N, { B with }, e⟩
          first := fun s v hv b hb e T u hu ht =>
            let ⟨t', h1, w, h2⟩ := h.timed.first s v hv b hb e T u hu ht
            ⟨t', h1, w, h2.imp_left locked⟩
          finalizes := fun v t b hb e T u hu ht =>
            let ⟨t', h1, b', h2, h3⟩ := fin v t b hb e T u hu ht
            ⟨t', h1, b', h2, fun x hx hl => let ⟨t'', h4, w, h5⟩ := h3 x hx hl; ⟨t'', h4, w, h5.imp_left locked⟩⟩ } }

end Others

section Heard

variable [Ordered r] {c W η : Time}

theorem heard_locked {w : V} {t : Nat} {T : Spot r}
    (h : (quick r).locked (parts r c W η) (run r c W η) w t T) :
    (quick r).locked (parts r c W η) (heardRun r c W η) w t T := by
  have e : (parts r c W η).holds (heardRun r c W η) = (parts r c W η).holds (run r c W η) :=
    holds_others
  unfold Quick.locked Chain.Parts.locked at h ⊢
  rw [e]
  exact h

theorem heard_stock (v : V) (s : Nat) :
    (quick r).stock (Today.locks (fun _ A => A.ncard) (committee r c W η) ep.k ep.c) (bounds r)
        (TodayEpbsQuick.fresh ep.k ep.c) (parts r c W η).ballot (heardRun r c W η) v s =
      (quick r).stock (Today.locks (fun _ A => A.ncard) (committee r c W η) ep.k ep.c) (bounds r)
        (TodayEpbsQuick.fresh ep.k ep.c) (parts r c W η).ballot (run r c W η) v s :=
  stock_others v s

theorem heard_member : TodayEpbsQuick.memberLocks ep.k ep.c (committee r c W η) (bounds r)
      (parts r c W η).ballot (heardRun r c W η) (quick r) =
    TodayEpbsQuick.memberLocks ep.k ep.c (committee r c W η) (bounds r)
      (parts r c W η).ballot (run r c W η) (quick r) := by
  funext v s S
  cases s with
  | zero => rfl
  | succ s =>
    unfold TodayEpbsQuick.memberLocks
    dsimp only
    rw [heard_stock]
    rfl

end Heard

/-- **`EngineRuns` holds for `heardRun` too.** -/
theorem heardRuns : HeardRuns r := by
  intro h c W η hc hW hη hn
  obtain ⟨ho, hR, hM, -⟩ := h c W η hc hW hη hn
  refine ⟨ho, fewer_others hR (fun _ => Set.sep_subset _ _) (fun v s d x X h ho => ⟨ho, X, .inl ⟨v, d, h⟩⟩)
    (fun v s w hw x X h ho => ⟨ho, X, .inr (.inl ⟨v, w, hw, h⟩)⟩) (finalizes hc (honest_nonempty hn)), hM.awake, ?_, hM.genuine⟩
  intro s v hv
  rw [heard_member]
  exact hM.votes s v hv

end Consensus.Layers.Slots.EpbsRun
end

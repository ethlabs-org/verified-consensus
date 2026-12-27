module
public import ConsensusLeanTest.Layers.Slots.EpbsGoodObligations

public section

/-! # Others whose vote reaches nobody can be left out

The rules of the level name the others only where a node has their vote. So a run of the level stays
one when all other others are left out (`heardRuns`). -/

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks Chain Epbs TodayEpbs

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
  {r : (epbsSystem ep V).Run}

section Others

variable {B : Type} [PartialOrder B] [OrderBot B] {R : Chain.Run V B} {o : Nat → Set V}
  {Λ : Locks V B} {Φ : V → Nat → Framed.Limits B} {e : Fresh B} {q : Quick V B}
  {b : Ballot V B}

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

end Others

section Heard

variable [Ordered r] {c W η : Time}

theorem heard_head {v : V} {s : Nat} {S : Look V (Spot r)} {H : Spot r}
    (h : (run r c W η).Head (parts r c W η) v s S H) :
    (heardRun r c W η).Head (parts r c W η) v s S H := by
  have e : (parts r c W η).binds (heardRun r c W η) = (parts r c W η).binds (run r c W η) :=
    binds_others
  unfold Chain.Run.Head
  rw [e]
  exact h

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
  refine ⟨ho, ?_, hM.awake, ?_, hM.genuine⟩
  on_goal 2 =>
    intro s v hv
    rw [heard_member]
    exact hM.votes s v hv
  have f := hR.chain.chain
  have q := hR.quick
  exact
    { chain :=
        { ranks := hR.chain.ranks
          chain :=
            { tree := f.tree
              start := f.start
              genuine := fun v s d x X h => ⟨(f.genuine v s d x X h).1.imp_right
                fun ho => ⟨ho, X, .inl ⟨v, d, h⟩⟩, (f.genuine v s d x X h).2⟩
              before := f.before
              keeps := f.keeps
              stores := f.stores
              roots := f.roots
              climbs := f.climbs
              joined := f.joined
              results := f.results
              asleep := f.asleep
              onParent := f.onParent
              votes := fun s v hv => let ⟨H, h1, h2⟩ := f.votes s v hv; ⟨H, heard_head h1, h2⟩
              proposes := fun s p Q hQ =>
                let ⟨h1, h2, h3, H, h4, h5⟩ := f.proposes s p Q hQ
                ⟨h1, h2, h3, H, heard_head h4, h5⟩ }
          placed := ⟨hR.chain.placed.genesis, hR.chain.placed.later, hR.chain.placed.proposal,
            hR.chain.placed.start, hR.chain.placed.missed, hR.chain.placed.fits,
            hR.chain.placed.listed, hR.chain.placed.height, hR.chain.placed.justified,
            hR.chain.placed.leaving⟩
          keeps := hR.chain.keeps
          finality := hR.chain.finality
          tied := ⟨hR.chain.tied.grows, hR.chain.tied.justifies, hR.chain.tied.same,
            hR.chain.tied.knows, hR.chain.tied.genesis, hR.chain.tied.root, hR.chain.tied.pair,
            fun v t b hb h T u hu ht =>
              let ⟨t', h1, w, h2⟩ := hR.chain.tied.signed v t b hb h T u hu ht
              ⟨t', h1, w, h2.imp_left heard_locked⟩⟩
          enough := hR.chain.enough }
      quick :=
        { members := fun s => Set.union_subset (Set.subset_union_left.trans (q.members s))
            ((Set.sep_subset _ _).trans (Set.subset_union_right.trans (q.members s)))
          direct := q.direct
          start := q.start
          genuine := fun v s w hw => ⟨(q.genuine v s w hw).1, fun x X h =>
            ⟨((q.genuine v s w hw).2 x X h).1.imp_right
                fun ho => ⟨ho, X, .inr (.inl ⟨v, w, hw, h⟩)⟩,
              ((q.genuine v s w hw).2 x X h).2⟩⟩
          own := q.own
          may := fun v s => by
            have h := q.may v s
            have key : ∀ S, S = (quick r).stock (Today.locks (fun _ A => A.ncard)
                (committee r c W η) ep.k ep.c) (bounds r) (TodayEpbsQuick.fresh ep.k ep.c)
                (parts r c W η).ballot (run r c W η) v s →
                S.AllowsAll (fun _ A => A.ncard) (committee r c W η)
                    (TodayEpbsQuick.fresh ep.k ep.c) (s + 1) (quick r v (s + 1) 1) ∧
                  ((quick r).after (Today.locks (fun _ A => A.ncard) (committee r c W η)
                    ep.k ep.c) (bounds r) (TodayEpbsQuick.fresh ep.k ep.c)
                    (parts r c W η).ballot (run r c W η) v s S).AllowsAll (fun _ A => A.ncard)
                    (committee r c W η) (TodayEpbsQuick.fresh ep.k ep.c) (s + 1)
                    (quick r v (s + 1) 2) := by
              rintro S rfl
              exact h
            exact key _ (heard_stock v s)
          must := fun v s h1 h2 C h3 h4 h5 => q.must v s h1 h2 C h3 h4 fun M hM =>
            h5 M ((congrArg (fun S : Stock (Spot r) => M ∈ S.all) (heard_stock v s)).mpr hM)
          order := q.order }
      timed := ⟨fun v s d hd w hw =>
        let ⟨N, B, e⟩ := hR.timed.moments v s d hd w hw
        ⟨N, ⟨B.blocks, B.below, B.climbs, B.root, B.pair⟩, e⟩, fun v t b hb h T u hu ht =>
          let ⟨t', h1, b', h2, h3⟩ := hR.timed.finalizes v t b hb h T u hu ht
          ⟨t', h1, b', h2, fun x hx hl =>
            let ⟨t'', h4, w, h5⟩ := h3 x hx hl
            ⟨t'', h4, w, h5.imp_left heard_locked⟩⟩⟩
      fits := hR.fits }

end Consensus.Layers.Slots.EpbsRun
end

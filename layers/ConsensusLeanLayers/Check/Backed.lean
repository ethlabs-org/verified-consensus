module
public import ConsensusLeanLayers.Combined.TodayEpbsBacked

public section

/-! # From any quorum rule to a fixed set

Not part of the design and not measured.

The proofs about early confirmation and ePBS count votes for finality by number, among a fixed set
of validators. They use these votes only to conclude that one of them was honest. So take the
record in which everybody voted for what a chain decided (`Record.byAll`), and call everybody
honest. Then a run for any quorum rule is one for a fixed set. What the honest votes were good for
is now said of decisions (`Backed.backed`, `BackedTimed.finalized`).

Heights and what is finalized are the same in both records. So nodes have the same limits, and a
claim about nodes and chains is the same claim for both. -/

namespace Consensus.Layers

open Chain Finality Framed

section
variable {V B : Type} [PartialOrder B] {f : Record V B} {justified : B → Option (Nat × B)}
  {enough : B → Set V → Prop}

/-- **The same record, with the votes of everybody for what a chain decided**, and no others. -/
@[expose] def Finality.Record.byAll (f : Record V B) (justified : B → Option (Nat × B))
    (enough : B → Set V → Prop) : Record V B where
  height := f.height
  final := f.final
  leaving b := {x | f.Decided justified enough b x.2}
  finalizing b := {x | f.final b = some x.2}

omit [PartialOrder B] in
/-- Everybody is enough, by number. -/
private theorem passed_all [Finite V] {votes : Set (V × Nat × B)} {p : Nat × B}
    (h : ∀ v, (v, p) ∈ votes) : Record.Passed (twoThirds V B) votes p := by
  change 2 * Nat.card V ≤ 3 * {v | (v, p) ∈ votes}.ncard
  rw [Set.eq_univ_of_forall (s := {v | (v, p) ∈ votes}) h, Set.ncard_univ]
  omega

/-- What a chain decided, two thirds voted for in this record. -/
theorem Finality.Record.Decided.byAll [Finite V] {b : B} {p : Nat × B}
    (h : f.Decided justified enough b p) :
    Record.Passed (twoThirds V B) ((f.byAll justified enough).leaving b) p :=
  passed_all fun _ => h

/-- **The rules hold by number**, if they do for the rule. -/
theorem Finality.Record.Rules.byAll [Finite V] (h : f.Rules enough) :
    (f.byAll justified enough).Rules (twoThirds V B) where
  tree := h.tree
  leave b i h1 h2 :=
    let ⟨T, h3, h4, h5⟩ := h.leave b i h1 h2
    ⟨T, h3, h4, passed_all fun _ => ⟨h3, h5, .inl ⟨h4, h2⟩⟩⟩
  finalize b i T hT :=
    let ⟨h1, h2, h3, _⟩ := h.finalize b i T hT
    ⟨h1, h2, h3, passed_all fun _ => h.decided hT, passed_all fun _ => hT⟩

/-- **Nobody offends**, if no chain decided on another block where one is finalized. -/
theorem Finality.Record.Sole.byAll [Finite V] [Nonempty V] (h : f.Sole justified enough) :
    3 * {v | (f.byAll justified enough).Offends v}.ncard < Nat.card V := by
  rw [Set.eq_empty_of_forall_notMem (s := {v | (f.byAll justified enough).Offends v})
    fun _ ⟨b, b', i, T, T', hne, h1, h2⟩ => hne (h b b' i T T' h1 h2), Set.ncard_empty]
  exact Nat.card_pos

variable [OrderBot B] {K : V → Nat → Known B} {r : Run V B}

/-- What ties nodes to the record, with everybody honest. -/
theorem Framed.Backed.byAll [Finite V] {locked : V → Nat → B → Prop}
    (h : Backed f justified K locked r enough) :
    Tied (f.byAll justified enough) justified K locked r Set.univ :=
  { h with
    justifies := fun b i J hJ =>
      let ⟨h1, h2, _⟩ := h.justifies b i J hJ
      ⟨h1, h2, passed_all fun _ => h.decided hJ⟩
    signed := fun v t b hb i T _ _ hd => h.backed v t b hb (i, T) hd }

/-- What nodes know when they confirm early, with everybody honest. -/
theorem Optimistic.BackedTimed.byAll [Finite V] {committee : Nat → Set V} {P : Parts V B}
    {q : Quick V B}
    (h : Optimistic.BackedTimed committee P q r f justified K enough) (hf : f.Rules enough) :
    Optimistic.Timed committee P q r (f.byAll justified enough) justified K Set.univ where
  moments v s d hd w hw :=
    let ⟨N, hN, e⟩ := h.moments v s d hd w hw
    ⟨N, { hN with }, e⟩
  first s v hv b hb i T _ _ hd := h.voted s v hv b hb (i, T) hd
  finalizes v t b hb i T _ _ hF :=
    let ⟨t', h1, h2⟩ := h.finalized v t b hb (i, T) hF
    ⟨t', h1, b, passed_all fun _ => hf.decided hF, fun _ _ _ => h2⟩

omit [PartialOrder B] [OrderBot B] in
theorem all_honest [Finite V] [Nonempty V] :
    3 * (Set.univ : Set V)ᶜ.ncard < 2 * Nat.card V := by
  rw [Set.compl_univ, Set.ncard_empty]
  have := Nat.card_pos (α := V)
  omega

/-- **A run for any quorum rule is one for a fixed set.** -/
theorem Optimistic.BackedRuns.toRuns [Finite V] [Nonempty V] {k c : Nat} {committee : Nat → Set V}
    {rank : B → Nat} {q : Quick V B}
    (h : Optimistic.BackedRuns k c committee rank r f justified K enough q) :
    Optimistic.Runs k c committee rank r (f.byAll justified enough) justified K Set.univ q :=
  { h.toBackedTimed.byAll h.finality with
    ranks := h.ranks, chain := h.chain, quick := h.quick, finality := h.finality.byAll
    tied := h.tied.byAll, enough := all_honest }

end

/-- **The same for ePBS.** -/
theorem TodayEpbsQuick.BackedRuns.toRuns {V B : Type} [PartialOrder B] [OrderBot B] [Finite V]
    [Nonempty V] {onPayload : B → Prop} {k c : Nat} {committee : Nat → Set V} {slot rank : B → Nat}
    {r : Run V (Epbs.Place onPayload)} {P : TodayEpbs.Mail V B}
    {f : Record V (Epbs.Place onPayload)}
    {justified : Epbs.Place onPayload → Option (Nat × Epbs.Place onPayload)}
    {K : V → Nat → Known (Epbs.Place onPayload)} {enough : Epbs.Place onPayload → Set V → Prop}
    {q : Quick V (Epbs.Place onPayload)}
    (h : TodayEpbsQuick.BackedRuns k c committee slot rank r P f justified K enough q) :
    TodayEpbsQuick.Runs k c committee slot rank r P (f.byAll justified enough) justified K
      Set.univ q where
  chain :=
    { ranks := h.ranks, chain := h.chain, keeps := h.keeps, finality := h.finality.byAll
      tied := h.tied.byAll, enough := all_honest
      placed :=
        { h.placed with
          leaving := fun X _ i T hd =>
            let ⟨_, h1⟩ := Set.nonempty_iff_ne_empty.2 fun e => h.needs T (e ▸ hd.2.1)
            h.placed.leaving X _ i T h1 } }
  quick := h.quick
  timed := h.timed.byAll h.finality
  fits := h.fits

end Consensus.Layers
end

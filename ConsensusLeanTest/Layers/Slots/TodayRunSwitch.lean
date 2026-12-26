module
public import ConsensusLeanTest.Layers.Optimistic.NodesLevel
public import ConsensusLeanTest.Layers.Slots.TodayRunObligations

@[expose] public section

/-! # Today's engine, with optimistic confirmation on or off: the statements

`on` is the switch of the protocol, `S.optimistic` (`Clean`). For `on = false` these are the
statements of `TodayRunObligations` and `Check/TodayEngine`, and those are special cases. For
`on = true` the nodes are those of `Optimistic/NodesLevel`, which need `Optimistic.Assumed`.

What users see is not part of this. -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

/-- What `v` signs to finalize at the time of step `T`: the pairs that its attestations of that time
name beside their target. -/
def finals (v : V) (T : Nat) : Set (Nat × Name S rho hn) :=
  let tr := simTraceAt S rho hn
  {p | ∃ k a, tr.SignAt (rho.ownKey v) k a ∧ tr.time k = time E T ∧
    ∃ q, a.fin = some q ∧ p = (q.1, ⟨q.2⟩)}

/-- **A run of today's engine is a run of nodes**, with the same switch. With optimistic
confirmation the run also has what nodes that confirm early need. -/
def EngineRunsWith (on : Bool) : Prop := ∀ c W η : Time, Clean S rho on → 4 * E.ΔAC ≤ W →
  (η ≤ 0 ∨ 2 * E.ΔAC ≤ η) → ∃ _ : Ordered S rho hn, let r := run S rho hn c W η on
    let committee := fun s => (today S rho c W η).committee s
    (text S rho hn).Valid ∧ r.Follows ∧
      (∀ s, (params (E := E) S hn).committeeSize = (committee s).card) ∧
        (on = true → Optimistic.Assumed r (fun s => ↑(committee s)) (finals S rho hn))

section Outcomes

variable {S rho hn} [Ordered S rho hn] {c W η : Time}

/-- **The outcome of the run.** With optimistic confirmation a slot is good only if what a node had
when it confirmed a block early reaches the others (`Optimistic.outcome`). -/
noncomputable def outcomeOf : (on : Bool) → TodayCalls.Run (protocol S rho hn c W η on) →
    Chain.Outcome V (Name S rho hn)
  | false, r => r.outcome
  | true, r => Optimistic.outcome r

/-- **What is claimed of the run.** Without optimistic confirmation this is what
`TodayCalls.Claims` says, and with it what `Optimistic.NodeClaims` says. The size of a committee is
the engine's number.

With optimistic confirmation safety too needs the others to be fewer than half of each committee.
**This asks nothing new of good slots**: there voters outnumber the others, and both are members.
Only the slot after the last good one needs it, since a voter can confirm a block early on the votes
of its own slot just before it votes (`Optimistic.Claims`). -/
def Keeps : (on : Bool) → TodayCalls.Run (protocol S rho hn c W η on) → Prop
  | false, r =>
    let few := ∀ s, 2 * (r.others s).ncard < (params (E := E) S hn).committeeSize
    r.outcome.Safe S.k 0 ∧ r.outcome.Live S.k 0 ∧
      (few → r.outcome.Survives S.k S.k ∧ r.FinalStays S.k) ∧
        (3 * {v | (text S rho hn).record.Offends v}.ncard < Nat.card V →
          (∀ X : Name S rho hn, ({Y | Y ≤ X} : Set _).Finite) → ∀ v s, r.outcome.hasHead v s)
  | true, r =>
    let o := Optimistic.outcome r
    let q := Optimistic.writes r
    (∀ s, 2 * (r.others s).ncard < (params (E := E) S hn).committeeSize) →
      o.Safe S.k 0 ∧ o.Live S.k 0 ∧ o.Survives S.k S.k ∧ Optimistic.FinalStays r S.k ∧
        q.Safe o S.k 0 ∧
          q.Live (fun _ A => A.ncard) (fun s => ↑((today S rho c W η).committee s)) o S.k 0 ∧
            q.Survives o S.k S.k ∧
              (3 * {v | (text S rho hn).record.Offends v}.ncard < Nat.card V →
                (∀ X : Name S rho hn, ({Y | Y ≤ X} : Set _).Finite) → ∀ v s, o.hasHead v s)

end Outcomes

/-- **Today's engine keeps the claims**, with either setting, if more than a third of the validators
are never compromised in the run. -/
def EngineClaims (on : Bool) : Prop := ∀ c W η : Time, Clean S rho on → 4 * E.ΔAC ≤ W →
  (η ≤ 0 ∨ 2 * E.ΔAC ≤ η) → ∃ _ : Ordered S rho hn, let r := run S rho hn c W η on
    3 * r.honestᶜ.ncard < 2 * Nat.card V → Keeps on r

/-- **A good slot of the world is a good slot of the run**, if its votes are due before the run
ends. The good slots of the world are the same for both settings. -/
def GoodReadWith (on : Bool) : Prop := ∀ [Ordered S rho hn] (c W η : Time), Clean S rho on →
  let r := run S rho hn c W η on; let w := today S rho c W η
  ∀ s, w.time s 2 ≤ rho.horizon →
    (∀ d ≤ 6, w.time s d ≤ rho.horizon → r.upTo s d = w.up s d) ∧
    (w.OnTime s → (outcomeOf on r).onTime s) ∧ (w.Good s → (outcomeOf on r).good s)

/-! ## The case without optimistic confirmation is what `TodayRunObligations` says -/

theorem engineRunsWith_off (h : EngineRuns S rho hn) : EngineRunsWith S rho hn false :=
  fun c W η hc hW hη => by
    obtain ⟨o, h1, h2, h3⟩ := h c W η hc hW hη
    exact ⟨o, h1, h2, h3, nofun⟩

theorem engineRuns_of (h : EngineRunsWith S rho hn false) : EngineRuns S rho hn :=
  fun c W η hc hW hη => by
    obtain ⟨o, h1, h2, h3, -⟩ := h c W η hc hW hη
    exact ⟨o, h1, h2, h3⟩

theorem goodRead_iff : GoodReadWith S rho hn false ↔ GoodRead S rho hn := Iff.rfl

end Consensus.Layers.Slots.TodayRun
end

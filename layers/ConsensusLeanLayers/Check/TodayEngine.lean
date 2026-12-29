module
public import ConsensusLeanLayers.Slots.TodayRunObligations
import ConsensusLeanLayers.Check.All
import ConsensusLeanLayers.Slots.TodayRunAssumed
import ConsensusLeanLayers.Slots.TodayRunEngine
public import ConsensusLeanLayers.Slots.TodayRunSwitch

public section

/-! # The claims of today's Goldilocks hold for today's engine

Every run of today's engine, read as a run of nodes (`Slots/TodayRun`), keeps what
`Combined/TodayCalls` claims. This puts the two steps together: from the engine to nodes
(`engineRuns`) and from nodes to the paper level (`todayCalls_ok`).

The claims speak of good slots of this run and of what its nodes confirm. `GoodReadWith` says what
this means for the network. `engineClaims` holds with optimistic confirmation on or off. What users
see (`OutputsRead`) is proved for off only. -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation

/-- The claims for nodes, with the size of each committee given as a number. -/
private theorem claims_size {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c n : Nat}
    {committee : Nat → Set V} {x : TodayCalls.Text V B}
    {r : TodayCalls.Run (TodayCalls.goldilocks k c committee x)} (hn : ∀ s, (committee s).ncard = n)
    (hk : 2 ≤ k) (hc : 2 ≤ c) (hv : x.Valid) (hf : r.Follows)
    (hq : 3 * r.honestᶜ.ncard < 2 * Nat.card V) :
    let few := ∀ s, 2 * (r.others s).ncard < n
    r.outcome.Safe k 0 ∧ r.outcome.Live k 0 ∧
      (few → r.outcome.Survives k k ∧ r.FinalStays k) ∧
        (3 * {v | x.record.Offends v}.ncard < Nat.card V →
          (∀ X : B, ({Y | Y ≤ X} : Set B).Finite) → ∀ v s, r.outcome.hasHead v s) := by
  obtain ⟨h1, h2, h3, h4⟩ := todayCalls_ok committee x r hk hc hv hf hq
  exact ⟨h1, h2, fun few => h3 fun s _ => (few s).trans_eq (hn s).symm, h4⟩

/-- **Today's engine keeps the claims**: from a good start the output is safe and live, and it
survives an outage and agrees with finality if the others are fewer than half of each committee.
With fewer than a third of offenders there is always a head. More than a third of the validators
must never be compromised in the run. -/
theorem engine_claims {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
    (rho : Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V) (c W η : Time)
    (hc : Clean S rho) (hW : 4 * E.ΔAC ≤ W) (hη : η ≤ 0 ∨ 2 * E.ΔAC ≤ η) :
    ∃ _ : Ordered S rho hn, let r := run S rho hn c W η
      3 * r.honestᶜ.ncard < 2 * Nat.card V →
        let few := ∀ s, 2 * (r.others s).ncard < (params (E := E) S hn).committeeSize
        r.outcome.Safe S.k 0 ∧ r.outcome.Live S.k 0 ∧
          (few → r.outcome.Survives S.k S.k ∧ r.FinalStays S.k) ∧
            (3 * {v | (text S rho hn).record.Offends v}.ncard < Nat.card V →
              (∀ X : Name S rho hn, ({Y | Y ≤ X} : Set _).Finite) →
                ∀ v s, r.outcome.hasHead v s) := by
  obtain ⟨o, hv, hf, hs⟩ := engineRuns (S := S) (rho := rho) (hn := hn) c W η hc hW hη
  exact ⟨o, claims_size (fun s => (Set.ncard_coe_finset _).trans (hs s).symm)
    (params (E := E) S hn).two_le_k (params (E := E) S hn).two_le_c hv hf⟩

/-- **With either setting** the claims follow if runs of the engine are runs of nodes. -/
theorem engineClaims_of {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
    {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} :
    ∀ {on : Bool}, EngineRunsWith S rho hn on → EngineClaims S rho hn on
  | false, h => fun c W η hc hW hη => by
    obtain ⟨o, hv, hf, hs, -⟩ := h c W η hc hW hη
    exact ⟨o, claims_size (fun s => (Set.ncard_coe_finset _).trans (hs s).symm)
      (params (E := E) S hn).two_le_k (params (E := E) S hn).two_le_c hv hf⟩
  | true, h => fun c W η hc hW hη => by
    obtain ⟨o, hv, hf, hs, ha⟩ := h c W η hc hW hη
    refine ⟨o, fun hq few => ?_⟩
    exact optimisticNodes_ok _ _ _ _ (params (E := E) S hn).two_le_k
      (params (E := E) S hn).two_le_c hv hf (ha rfl) hq fun s _ => by
        beta_reduce
        rw [Set.ncard_coe_finset, ← hs s]
        exact few s

/-- **Today's engine keeps the claims, with optimistic confirmation on or off.** -/
theorem engineClaims {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
    {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} {on : Bool} :
    EngineClaims S rho hn on := engineClaims_of engineRunsWith

end Consensus.Layers.Slots.TodayRun
end

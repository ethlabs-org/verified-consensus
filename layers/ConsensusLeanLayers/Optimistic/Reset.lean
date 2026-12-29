module
public import ConsensusLeanLayers.Combined.TodayReset
public import ConsensusLeanLayers.Optimistic.Backed
public import ConsensusLeanLayers.Optimistic.Finality

@[expose] public section

/-! # A healthy run is renewed in time, with optimistic confirmation: the statement

`Combined/TodayReset` for the level with early confirmations, with the same conditions and the same
numbers. The lock that renews the chain may be an optimistic one, as in `Optimistic/Recovery`. The
certified default has early confirmation on, so this is the claim that the link to today's engine
needs. -/

namespace Consensus.Layers.Optimistic

open Chain Finality Framed Today

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-- **A healthy run is renewed in time**, as `Today.RenewsInTime`, if the others are few in every
committee from slot `g` on. The chain is renewed by a lock or by an early confirmation
(`Optimistic.Renewed`), not before slot `g`. -/
def RenewsInTime (V B : Type) [PartialOrder B] [OrderBot B] (k c : Nat) : Prop :=
  ∀ (committee : Nat → Set V) (rank : B → Nat) (r : Run V B) (f : Record V B)
    (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : Set V) (q : Quick V B)
    (e : FinalityRun V B) (g H z X : Nat),
      let P := goldilocks k c committee rank (fun v t => (K v t).limits f) r.domain q
      let o := q.outcome P r
      let n := g + resetSlots k X e.timeout
      Runs k c committee rank r f justified K honest q → (∀ s, (committee s).Nonempty) →
        Today.FewOthers committee r g →
        Growing committee (signerLocks k c committee rank f K q r) r f justified K honest e g z →
          Settling rank (signerLocks k c committee rank f K q r) r f justified K (fun _ => honest)
              e o g H X n →
            o.GoodFrom g n → 4 * n + 6 ≤ z →
            1 ≤ X → 6 + e.wait + e.way ≤ 4 * e.timeout → 8 + e.wait ≤ 4 * e.timeout →
            2 ≤ k → 2 ≤ c → ∃ a, g ≤ a ∧ a ≤ n ∧ Renewed f P q r g H a o

/-- **`RenewsInTime` for any quorum rule**, such as one that a chain gives and changes. Who is
honest can change with time. Where a block is finalized, no chain decided on another (`Sole`). -/
def BackedRenewsInTime (V B : Type) [PartialOrder B] [OrderBot B] (k c : Nat) : Prop :=
  ∀ (committee : Nat → Set V) (rank : B → Nat) (r : Run V B) (f : Record V B)
    (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : (time : Nat) → Set V)
    (q : Quick V B) (e : FinalityRun V B) (enough tested : B → Set V → Prop) (g H z X : Nat),
      let P := goldilocks k c committee rank (fun v t => (K v t).limits f) r.domain q
      let o := q.outcome P r
      let n := g + resetSlots k X e.timeout
      BackedRuns k c committee rank r f justified K enough q → (∀ s, (committee s).Nonempty) →
        Today.FewOthers committee r g → f.Sole justified enough →
        BackedGrowing committee (signerLocks k c committee rank f K q r) r f justified K honest e
          enough tested g z →
          Settling rank (signerLocks k c committee rank f K q r) r f justified K honest e o g H X
              n →
            o.GoodFrom g n → 4 * n + 6 ≤ z →
            1 ≤ X → 6 + e.wait + e.way ≤ 4 * e.timeout → 8 + e.wait ≤ 4 * e.timeout →
            2 ≤ k → 2 ≤ c → ∃ a, g ≤ a ∧ a ≤ n ∧ Renewed f P q r g H a o

end Consensus.Layers.Optimistic
end

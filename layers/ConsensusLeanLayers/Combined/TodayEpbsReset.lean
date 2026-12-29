module
public import ConsensusLeanLayers.Combined.TodayEpbsBacked
public import ConsensusLeanLayers.Combined.TodayEpbsFinality
public import ConsensusLeanLayers.Optimistic.Reset

@[expose] public section

/-! # Today's ePBS is renewed in time: the statement

`Optimistic/Reset` on places, with the same conditions and the same numbers. Heights, the frame and
the rounds do not see payloads: a block and both ways to go on after it have the same height and
came to it with the same block, and a vote for finality names a block. In today's library the round
is the same too (`EpbsGoldilocks/Lemmas/Healing/Reset/Round.round_of_warm`).

What ePBS has to supply on its own is what the round is given: that in a frame that stays, every
vote of a slot extends the place of its sole leader's block, and that this block is at most one
height behind (`FollowedReport` and `OwnHeight` there). Voters may name different places of the
block. All of them extend its own place, which is what counts here.

`pairRank` decides between two pairs of one height. It is left open which order the nodes of this
level use. -/

namespace Consensus.Layers.TodayEpbsQuick

open Chain Epbs Finality Framed TodayEpbs

variable {V B : Type} [PartialOrder B] [OrderBot B] {onPayload : B → Prop}

/-- **A healthy run is renewed in time**, as `Optimistic.RenewsInTime`. -/
def RenewsInTime (V B : Type) [PartialOrder B] [OrderBot B] (onPayload : B → Prop) (k c : Nat) :
    Prop :=
  ∀ (committee : Nat → Set V) (slot rank : B → Nat) (pairRank : Place onPayload → Nat)
    (r : Run V (Place onPayload)) (P : Mail V B) (f : Record V (Place onPayload))
    (justified : Place onPayload → Option (Nat × Place onPayload))
    (K : V → Nat → Known (Place onPayload)) (honest : Set V) (q : Quick V (Place onPayload))
    (e : Today.FinalityRun V (Place onPayload)) (g H z X : Nat),
      let G := protocol slot rank k c committee (fun v t => (K v t).limits f) r P q
      let o := heeding (q.outcome G r) r P
      let n := g + Today.resetSlots k X e.timeout
      Runs k c committee slot rank r P f justified K honest q → (∀ s, (committee s).Nonempty) →
        Today.FewOthers committee r g →
        Today.Growing committee (signerLocks slot rank k c committee f K q r P) r f justified K
            honest e g z →
          Today.Settling pairRank (signerLocks slot rank k c committee f K q r P) r f justified
              K (fun _ => honest) e o g H X n →
            o.GoodFrom g n → 4 * n + 6 ≤ z → 1 ≤ X → 6 + e.wait + e.way ≤ 4 * e.timeout →
            8 + e.wait ≤ 4 * e.timeout → 2 ≤ k → 2 ≤ c →
              ∃ a, g ≤ a ∧ a ≤ n ∧ Optimistic.Renewed f G q r g H a o

/-- **`RenewsInTime` for any quorum rule**, as `Optimistic.BackedRenewsInTime`. Who is honest can
change with time. Where a block is finalized, no chain decided on another (`Sole`). -/
def BackedRenewsInTime (V B : Type) [PartialOrder B] [OrderBot B] (onPayload : B → Prop)
    (k c : Nat) : Prop :=
  ∀ (committee : Nat → Set V) (slot rank : B → Nat) (pairRank : Place onPayload → Nat)
    (r : Run V (Place onPayload)) (P : Mail V B) (f : Record V (Place onPayload))
    (justified : Place onPayload → Option (Nat × Place onPayload))
    (K : V → Nat → Known (Place onPayload)) (honest : (time : Nat) → Set V)
    (q : Quick V (Place onPayload)) (e : Today.FinalityRun V (Place onPayload))
    (enough tested : Place onPayload → Set V → Prop) (g H z X : Nat),
      let G := protocol slot rank k c committee (fun v t => (K v t).limits f) r P q
      let o := heeding (q.outcome G r) r P
      let n := g + Today.resetSlots k X e.timeout
      BackedRuns k c committee slot rank r P f justified K enough q →
        (∀ s, (committee s).Nonempty) → Today.FewOthers committee r g →
        f.Sole justified enough →
        Today.BackedGrowing committee (signerLocks slot rank k c committee f K q r P) r f
            justified K honest e enough tested g z →
          Today.Settling pairRank (signerLocks slot rank k c committee f K q r P) r f justified
              K honest e o g H X n →
            o.GoodFrom g n → 4 * n + 6 ≤ z → 1 ≤ X → 6 + e.wait + e.way ≤ 4 * e.timeout →
            8 + e.wait ≤ 4 * e.timeout → 2 ≤ k → 2 ≤ c →
              ∃ a, g ≤ a ∧ a ≤ n ∧ Optimistic.Renewed f G q r g H a o

end Consensus.Layers.TodayEpbsQuick
end

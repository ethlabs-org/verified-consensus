module
public import ConsensusLeanLayers.Combined.TodayEpbsRecovery
public import ConsensusLeanLayers.Optimistic.Finality

@[expose] public section

/-! # Finality of today's ePBS keeps growing: the statement

`Optimistic/Finality` on places, with the same claim and the same numbers. What is different in
ePBS:

* **A vote for finality names a block, never a payload.** It names the block with which the chain
  came to its height, and that block's place has an open payload. So has all that is justified or
  finalized.
* **A validator signs for a place.** This can be a block with its payload, since locks are on
  places. The payload is in no vote: a block and both ways to go on after it have the same height
  and came to it with the same block.
* **The final ledger ends before a payload.** When a block is final, what it contains itself is
  final. Its payload becomes final with the next final block, if that one builds on it. So the claim
  is about blocks, and holds even if every payload is withheld. That a payload is below a final
  block needs a good slot (`Slots/EpbsRunFinalProof`).
* **Nothing moves from a block to its payload.** The slot is the same, and so are the height and
  what is justified (`Today.Moves`).
* **Nobody waits for a turn.** Each validator looks for a block to sign for at every full delay. In
  the engine `wait` is 0. -/

namespace Consensus.Layers.TodayEpbsQuick

open Chain Epbs Finality Framed TodayEpbs

variable {V B : Type} [PartialOrder B] [OrderBot B] {onPayload : B → Prop}

/-- **The locks of this level**, for signing. A new lock stays where it is written, and a voter
treats proposals as in `votes`. -/
noncomputable def signerLocks (slot rank : B → Nat) (k c : Nat) (committee : Nat → Set V)
    (f : Record V (Place onPayload)) (K : V → Nat → Known (Place onPayload))
    (q : Quick V (Place onPayload)) (r : Run V (Place onPayload)) (P : Mail V B) :
    Today.SignerLocks V (Place onPayload) :=
  let Φ := fun v t => (K v t).limits f
  let b := votes slot rank Φ r P
  { holds := q.signs (protocol slot rank k c committee Φ r P q) r
    writes := fun v j C => ∃ L ∈ Optimistic.newLocks k c committee Φ (fresh k c) b q r v j,
      C ≤ L.block
    early := fun v s => {l | ∃ w ∈ q.all v s, l = w.limits}
    ballot := b }

/-- **Finality keeps growing** once the chain is renewed, as `Optimistic.FinalityGrows`. After a
first leader and a timeout, let leaders come in time (`Today.Timely`). The block of the first of
them is final at every node that has the block of a late one (`Today.Finalizes`). -/
def FinalityGrows (V B : Type) [PartialOrder B] [OrderBot B] (onPayload : B → Prop) (k c : Nat) :
    Prop :=
  ∀ (committee : Nat → Set V) (slot rank : B → Nat) (r : Run V (Place onPayload))
    (P : Mail V B) (f : Record V (Place onPayload))
    (justified : Place onPayload → Option (Nat × Place onPayload))
    (K : V → Nat → Known (Place onPayload)) (honest : Set V) (q : Quick V (Place onPayload))
    (e : Today.FinalityRun V (Place onPayload)) (g H a z : Nat),
      let G := protocol slot rank k c committee (fun v t => (K v t).limits f) r P q
      let o := heeding (q.outcome G r) r P
      Runs k c committee slot rank r P f justified K honest q → (∀ s, (committee s).Nonempty) →
        Today.FewOthers committee r g →
        Today.Growing committee (signerLocks slot rank k c committee f K q r P) r f justified K
            honest e g z →
          Optimistic.Renewed f G q r g H a o → Today.Finalizes o r f K e g a z

end Consensus.Layers.TodayEpbsQuick
end

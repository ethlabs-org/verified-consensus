module
public import ConsensusLeanTest.Layers.Combined.TodayEpbsRecovery
public import ConsensusLeanTest.Layers.Optimistic.Moments

@[expose] public section

/-! # What nodes of today's ePBS show to their users

As in `Optimistic/Output`, a node shows the common part of its record and its head, here on places.
So it can show that a payload came, or that the chain goes on without it. The claims are those of
Goldilocks, from a good start (`OutputClaims`) and once the chain is renewed (`OutputRecovers`).

**They hold at every moment**, not only at full delays (`Optimistic/Moments`). The certified
guarantees are about reads after every event, and ePBS has no level of nodes and calls that could
carry the claims from full delays to the times between them.

**The head** is that of `outputHead` in the Lean specification:
* It starts from the highest live lock, moved back to where finality now lets a head cross.
* It uses the votes that the node itself has, and no vote that only a proposal lists.
* It looks among all blocks that the node knows. No block comes too late for it.
* It enters a block of the slot of the moment also without a majority, and leaves its payload open.
* It settles the payload of the block of the slot before by more votes. If as many are for it as
  against it, the payload committee decides. **What the committee says is left open here** (`tie`):
  nothing that is claimed depends on it.

**What the certified guarantees of a healthy run take from `OutputRecovers`:**
* `healedSafe` is `Display.Safe` from the first new block on. A block of a sole honest proposer
  after the renewal is one.
* `healthyLive` is `Display.Live`: every reader sees the block of a sole honest proposer from the
  count of its slot on. The transactions are in the block, so nothing is asked of payloads.

Nothing here is proved yet. -/

namespace Consensus.Layers.TodayEpbsQuick

open Chain Epbs Finality Framed TodayEpbs
open Optimistic (Moments)

variable {V B T : Type} [PartialOrder B] [OrderBot B] {onPayload : B → Prop}

/-! ## The head -/

/-- **A node takes the payload of `b`** at a moment of slot `n`, given its votes `S`. This is the
rule of the payload committee (`TodayEpbs.Weighs`), with any decision `tie` where the votes for a
block of slot `n - 1` are even. In the first 2 delays of slot `n` they always are: votes of the same
slot say nothing about its payload. -/
def Pays (slot rank : B → Nat) (tie : B → Prop) (n : Nat) (S : Look V (Place onPayload))
    (b : B) : Prop :=
  let g := plain rank Set.univ Set.univ n S
  (slot b + 1 = n → g.score ⟨b, .missed⟩ < g.score ⟨b, .paid⟩ ∨
    g.score ⟨b, .missed⟩ = g.score ⟨b, .paid⟩ ∧ tie b) ∧
  (slot b + 1 ≠ n → g.counts ⟨b, .paid⟩ ∧ g.score ⟨b, .missed⟩ ≤ g.score ⟨b, .paid⟩)

/-- **The head that a node computes** at a moment of slot `n`, if its live locks are on the places
`live`, its limits are `L`, and it has the votes `S`. -/
def HeadFrom (slot rank : B → Nat) (tie : B → Prop) (L : Limits (Place onPayload))
    (live : Set (Place onPayload)) (n : Nat) (S : Look V (Place onPayload))
    (H : Place onPayload) : Prop :=
  (entering slot n (settling slot rank n (Pays slot rank tie n S) L.cross L.stop n S)).IsEnd
    (insert L.root (highestUpTo L.Fits '' live)) H

/-- **A run at moments**: it fits the run at full delays, votes fit their slot (`Runs.fits`), and
whoever is asked has the head that its node computes. -/
structure Asks [Preorder T] (k c : Nat) (committee : Nat → Set V) (slot rank : B → Nat)
    (r : Run V (Place onPayload)) (P : Mail V B) (f : Record V (Place onPayload))
    (justified : Place onPayload → Option (Nat × Place onPayload))
    (K : V → Nat → Known (Place onPayload)) (q : Quick V (Place onPayload))
    (M : Moments V (Place onPayload) T) (head : V → T → Place onPayload) : Prop extends
    M.Fit q r f justified K where
  fits : ∀ v m, M.asked v m → ∀ x X, (x, X) ∈ M.votes v m → (∃ u t, X ∈ r.has u t) →
    X.Fits slot (slotAt (M.time m))
  heads : ∀ v m, M.asked v m → ∃ tie,
    let Φ := fun v t => (K v t).limits f
    HeadFrom slot rank tie ((M.known v m).limits f)
      (M.live q r (Today.locks (fun _ A => A.ncard) committee k c) Φ (fresh k c)
        (votes slot rank Φ r P) v m) (M.time m / 4) (M.view v m) (head v m)

/-! ## The claims -/

/-- **What is claimed of the output from a good start**, as `Optimistic.OutputClaims`. -/
def OutputClaims (V B : Type) [PartialOrder B] [OrderBot B] (onPayload : B → Prop) (k c : Nat) :
    Prop :=
  ∀ (T : Type) [Preorder T] (committee : Nat → Set V) (slot rank : B → Nat)
    (r : Run V (Place onPayload)) (P : Mail V B) (f : Record V (Place onPayload))
    (justified : Place onPayload → Option (Nat × Place onPayload))
    (K : V → Nat → Known (Place onPayload)) (honest : Set V) (q : Quick V (Place onPayload))
    (M : Moments V (Place onPayload) T) (head : V → T → Place onPayload),
      let G := protocol slot rank k c committee (fun v t => (K v t).limits f) r P q
      let o := heeding (q.outcome G r) r P
      let d := M.display q r G head
      Runs k c committee slot rank r P f justified K honest q → Today.FewOthers committee r →
        Asks k c committee slot rank r P f justified K q M head →
          d.Guarantees (q.either o) k k (outages := True) ∧ d.AtOnce q o k 0

/-- **Recovery of the output**, as `Optimistic.OutputRecovers`. Once the chain is renewed in slot
`a`, the output has all that is confirmed and is live. It is safe from the first new block on, one
that all confirm and nobody confirmed before, not even early. A node shows its early confirmations
at once from slot `a + 1` on. -/
def OutputRecovers (V B : Type) [PartialOrder B] [OrderBot B] (onPayload : B → Prop) (k c : Nat) :
    Prop :=
  ∀ (T : Type) [Preorder T] (committee : Nat → Set V) (slot rank : B → Nat)
    (r : Run V (Place onPayload)) (P : Mail V B) (f : Record V (Place onPayload))
    (justified : Place onPayload → Option (Nat × Place onPayload))
    (K : V → Nat → Known (Place onPayload)) (honest : Set V) (q : Quick V (Place onPayload))
    (M : Moments V (Place onPayload) T) (head : V → T → Place onPayload) (g H a : Nat),
      let G := protocol slot rank k c committee (fun v t => (K v t).limits f) r P q
      let o := heeding (q.outcome G r) r P
      let d := M.display q r G head
      Runs k c committee slot rank r P f justified K honest q → (∀ s, (committee s).Nonempty) →
        (∀ s ≥ g, 2 * (r.others s).ncard < (committee s).ncard) →
        3 * {v | f.Offends v}.ncard < Nat.card V → Today.Renewed f G r g H a (o := o) →
          Asks k c committee slot rank r P f justified K q M head →
            d.Recovered (q.either o) a ∧ d.AtOnce q o 1 (a + 1)

end Consensus.Layers.TodayEpbsQuick
end

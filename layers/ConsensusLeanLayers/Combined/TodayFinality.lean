module
public import ConsensusLeanLayers.Combined.TodayRecovery

@[expose] public section

/-! # Finality of today's Goldilocks on paper keeps growing: the statement

`Combined/Today` says that finality never leaves the confirmed chain. It does not say that anything
gets finalized, because its rules of finality only forbid: a height is left *only* with enough
votes. This file adds what makes finality move, and when votes are cast and arrive.

**Why it grows.** The block of a sole honest leader gets confirmed, and every honest validator locks
it. Within `G` delays each has its turn to sign, and signs for a block above it. At most `D` delays
later all honest nodes have these votes, and the next leader puts them on the chain. So the chain
leaves the height. After three such rounds, which are too short for a timeout, it has finalized a
block above the first one.

**The number.** Rounds of `m` slots will do if `6 + G + D ≤ 4 m`: 6 delays until all have locked
the block, `G` for the wait, `D` for the way. With leaders `m` slots apart a leader's block is
final once a node has the block of the one `3 m` slots later. The leaders can be anywhere, as long
as they leave every height before its timeout (`Timely`). If such a pattern of four leaders starts
in every `X` slots, a transaction waits for at most `4 (X + 3 m) + 2` delays. Today's certified
number is 1 less: here the last slot has to be good, and that is known only when it is counted, 2
delays after the last leader has proposed.

| Here | In today's certified proof |
| --- | --- |
| `Moves` | the state transition of the finality part |
| `Signing.speaks`, `timeout`, `finality` | the validator client and its record of what it signed |
| `Signing.highest` | the block for which a validator signs (`ac_to_fg`) |
| `Signing.turns`, `carried` | `sign_liveness`, `release_liveness`, the slow messages of `Healthy` |
| `FinalityGrows` | the window of leaders in time (`TimelyLeaders`) after a first one |

Left out: weights. With deep sources a validator without a new fast lock can sign for an old block.
`highest` does not exclude this. Optimistic confirmation is in `Optimistic/Finality`: signing needs
three facts about locks (`SignerLocks`), and all else here is the same with it. -/

namespace Consensus.Layers.Today

open Chain Finality Framed

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-! ## What moves finality -/

/-- A vote for finality. -/
structure FinalityVote (B : Type) where
  /-- The height that the validator votes to leave, and the block with which it does so. -/
  height : Nat
  block : B
  /-- It is a timeout: it helps to leave the height, but not to justify the block. -/
  timeout : Bool
  /-- The pair that it votes to finalize, if any. -/
  final : Option (Nat × B)

/-- **What a run says about finality** beside the record on its chains: blocks have slots, and votes
are cast and travel. All of today's numbers are in message delays, but `timeout` is in slots. -/
structure FinalityRun (V B : Type) where
  /-- The slot of a block. -/
  slot : B → Nat
  /-- The votes on the chain of a block. -/
  votes : B → Set (V × FinalityVote B)
  /-- What a validator knows when it signs at a time. -/
  knows : V → Nat → Known B
  /-- It is the validator's turn to sign. -/
  turn : V → Nat → Prop
  /-- The block for which it signs at its turn, if there is one. -/
  source : V → Nat → Option B
  /-- The votes that it signs at a time. -/
  sends : V → Nat → Set (FinalityVote B)
  /-- After so many slots a chain can leave a height without justifying a block. -/
  timeout : Nat
  /-- The longest wait for a turn to sign. -/
  wait : Nat
  /-- The longest time from signing a vote until all honest nodes have it. -/
  way : Nat

/-- **Chain `b` came to its height with block `T`**: the first block on it of this height. -/
def _root_.Consensus.Layers.Finality.Record.Enters (f : Record V B) (b T : B) : Prop :=
  T ≤ b ∧ f.height T = f.height b ∧ ∀ a < T, f.height a < f.height b

/-- **What a block does to finality**, given the votes on its chain. `tested a` says which votes the
chain of `a` takes for enough when its next block counts them. If the set of validators is fixed,
these are two thirds of all, for every chain. -/
structure Moves (f : Record V B) (justified : B → Option (Nat × B)) (e : FinalityRun V B)
    (tested : B → Set V → Prop := twoThirds V B) : Prop where
  finite : ∀ b : B, ({a | a ≤ b} : Set B).Finite
  /-- No block has an earlier slot than one below it. Two places of one block have the same slot in
  ePBS, and then nothing moves from one to the other: the height stays. -/
  later : ∀ a b, a < b → e.slot a ≤ e.slot b
  rises : ∀ a b, a < b → f.height a < f.height b → e.slot a < e.slot b
  /-- The votes to leave a height are these. -/
  leaving : ∀ b u h T, (u, h, T) ∈ f.leaving b ↔
    ∃ x, (u, x) ∈ e.votes b ∧ x.height = h ∧ x.block = T
  /-- **A block leaves the height of its parent or not.** If it does, it justifies the block with
  which the chain came to this height, or the height has timed out. It justifies two heights in a
  row only if the first is finalized. -/
  step : ∀ a b, a ⋖ b → ∀ T, f.Enters a T →
    f.height b = f.height a ∧ justified b = justified a ∨
    f.height b = f.height a + 1 ∧ (justified b = some (f.height a, T) ∧
        (∀ h J, justified a = some (h, J) → h + 1 = f.height a → ∃ F, f.final b = some (h, F)) ∨
      justified b = justified a ∧ e.slot T + e.timeout ≤ e.slot b)
  /-- The height that is finalized never goes back. -/
  keeps : ∀ a b, a ≤ b → ∀ p, f.final a = some p → ∃ q, f.final b = some q ∧ p.1 ≤ q.1
  /-- **Enough votes move the chain** when the next block counts them, if none of them is a timeout,
  and if they also finalize what the chain justified at the height before. -/
  enough : ∀ a b, a ⋖ b → e.slot a < e.slot b → ∀ T, f.Enters a T →
    tested a {u | ∃ x, (u, x) ∈ e.votes b ∧ x.height = f.height a ∧ x.block = T ∧
      x.timeout = false ∧ ∀ h J, justified a = some (h, J) → h + 1 = f.height a →
        x.final = some (h, J)} → f.height a < f.height b
  /-- **After the timeout any votes for the height will do.** -/
  timesOut : ∀ a b, a ⋖ b → e.slot a < e.slot b → ∀ T, f.Enters a T →
    e.slot T + e.timeout ≤ e.slot b →
    tested a {u | (u, f.height a, T) ∈ f.leaving b} → f.height a < f.height b

omit [OrderBot B] in
/-- What a rule moves, a rule that takes fewer votes for enough moves too. -/
theorem Moves.stricter {f : Record V B} {justified : B → Option (Nat × B)} {e : FinalityRun V B}
    {tested tested' : B → Set V → Prop} (h : Moves f justified e tested)
    (ht : ∀ a S, tested' a S → tested a S) : Moves f justified e tested' :=
  { h with
    enough := fun a b h1 h2 T hT h3 => h.enough a b h1 h2 T hT (ht _ _ h3)
    timesOut := fun a b h1 h2 T hT h3 h4 => h.timesOut a b h1 h2 T hT h3 (ht _ _ h4) }

/-! ## Who votes, and when -/

/-- **What signing needs to know of the locks** of a level. -/
structure SignerLocks (V B : Type) where
  /-- At a time a node holds a lock on the block, or above it (`Framed.Tied`). -/
  holds : V → (time : Nat) → B → Prop
  /-- When it counts a slot, a node writes a new fast lock on the block, or above it. -/
  writes : V → (slot : Nat) → B → Prop
  /-- What a node knew of finality when it confirmed a block early in a slot. It then stores all its
  locks where these limits move them. -/
  early : V → (slot : Nat) → Set (Limits B)
  /-- What a voter does with proposals. Its votes can move its locks. -/
  ballot : Ballot V B := twoProposals

/-- **The fast locks that node `v` writes** when it counts slot `j`. -/
def newLocks (k c : Nat) (committee : Nat → Set V) (Φ : V → Nat → Limits B) (P : Parts V B)
    (r : Run V B) (v : V) (j : Nat) : Set (Lock B) :=
  let size := fun (_ : Nat) (A : Set V) => A.ncard
  let Λ := (locks size committee k c).within Φ
  let D := r.diary P.ballot v
  fastLocks size committee (addsUp k c) j (fun i _ => D.notes i)
    (Λ.trims v j '' Λ.next v D j (Λ.held v D j))

/-- **The locks of this level.** Nobody confirms a block early. -/
noncomputable def signerLocks (k c : Nat) (committee : Nat → Set V) (rank : B → Nat)
    (f : Record V B) (K : V → Nat → Known B) (r : Run V B) : SignerLocks V B :=
  let Φ := fun v t => (K v t).limits f
  let P := goldilocks k c committee rank Φ r.domain
  { holds := P.locked r
    writes := fun v j C => ∃ L ∈ newLocks k c committee Φ P r v j, C ≤ L.block
    early := fun _ _ => ∅ }

/-- **How honest validators sign**, on any network. Honest at a time is who was honest until
then. -/
structure SignedByRules (locks : SignerLocks V B) (r : Run V B) (f : Record V B)
    (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : (time : Nat) → Set V)
    (e : FinalityRun V B) : Prop where
  /-- It signs after it has taken its own block of this time, if any. -/
  knows : ∀ u t, r.has u t ⊆ (e.knows u t).chains ∧ (e.knows u t).chains ⊆ r.has u (t + 1) ∧
    (K u t).root ≤ (e.knows u t).root ∧ (e.knows u t).root ≤ (K u (t + 1)).root
  /-- It knows a chain with all that is below, and its justified pair comes from such a chain. -/
  below : ∀ u t, ∀ b ∈ (e.knows u t).chains, ∀ a ≤ b, a ∈ (e.knows u t).chains
  pair : ∀ u t p, (e.knows u t).justified = some p → ∃ b ∈ (e.knows u t).chains,
    justified b = some p
  /-- **It votes to leave the height of its source**, now or before, with the block that brought the
  chain there. It does not if it has voted to finalize another block of this height. -/
  speaks : ∀ t, ∀ u ∈ honest t, ∀ X, e.source u t = some X → ∀ T, f.Enters X T →
    (∃ t' ≤ t, ∃ x ∈ e.sends u t', x.height = f.height X ∧ x.block = T) ∨
      ∃ t' < t, ∃ x ∈ e.sends u t', ∃ F ≠ T, x.final = some (f.height X, F)
  /-- **It votes for its source only**, and then for a block on which it holds or held a lock, or
  for one below its root (`Framed.Tied.signed`). -/
  only : ∀ t, ∀ u ∈ honest t, ∀ x ∈ e.sends u t, ∃ X ∈ (e.knows u t).chains, e.source u t = some X ∧
    x.height = f.height X ∧ f.Enters X x.block ∧
      ((∃ t' ≤ t, locks.holds u t' x.block) ∨ x.block ≤ (K u (t + 1)).root)
  /-- **A timeout is a second vote**: it voted for another block of this height before. -/
  timeout : ∀ t, ∀ u ∈ honest t, ∀ x ∈ e.sends u t, x.timeout = true →
    ∃ t' < t, ∃ y ∈ e.sends u t', y.height = x.height ∧ y.block ≠ x.block
  /-- **It votes to finalize what its source has justified at the height before**, unless an older
  vote of its own speaks against it. -/
  finality : ∀ t, ∀ u ∈ honest t, ∀ X, e.source u t = some X → ∀ x ∈ e.sends u t, ∀ h J,
    justified X = some (h, J) → h + 1 = f.height X → x.final = some (h, J) ∨
      ∃ t' < t, ∃ y ∈ e.sends u t', y.height = h ∧ (y.block ≠ J ∨ y.timeout = true) ∨
        ∃ F ≠ J, y.final = some (h, F)
  /-- It votes to finalize only what its source has justified. -/
  pending : ∀ t, ∀ u ∈ honest t, ∀ x ∈ e.sends u t, ∀ p, x.final = some p →
    ∃ X, e.source u t = some X ∧ ∃ b ≤ X, justified b = some p
  /-- **Nobody forges votes**: one on a chain that a node knows was signed before. -/
  signed : ∀ v t, ∀ b ∈ r.has v t, ∀ u ∈ honest t, ∀ x, (u, x) ∈ e.votes b →
    ∃ t' < t, x ∈ e.sends u t'
  /-- An honest leader proposes a block of its slot, right above the parent. -/
  proposes : ∀ s p Q, (p, Q) ∈ r.leaders (s + 1) →
    Q.parent ⋖ Q.block ∧ e.slot Q.parent < e.slot Q.block

/-- **The votes for finality of the honest validators**, from time `t₀` to time `z`: they sign by
the rules, everybody has a turn soon, and votes arrive. -/
structure Signing (committee : Nat → Set V) (locks : SignerLocks V B) (r : Run V B)
    (f : Record V B) (justified : B → Option (Nat × B)) (K : V → Nat → Known B)
    (honest : (time : Nat) → Set V) (e : FinalityRun V B) (t₀ z : Nat) : Prop
    extends SignedByRules locks r f justified K honest e where
  /-- Everybody honest is awake. -/
  awake : ∀ s d, t₀ ≤ 4 * s → d ≤ 6 → 4 * s + d ≤ z →
    honest (4 * s + d) ⊆ r.up s d
  turns : ∀ t, t₀ ≤ t → t + e.wait ≤ z → ∀ u ∈ honest (t + e.wait),
    ∃ t', t ≤ t' ∧ t' ≤ t + e.wait ∧ e.turn u t'
  /-- **At its turn a validator signs for the highest block that a new fast lock holds.** So it
  signs for a block at or above `C`, if its last count wrote a fast lock there, if `C` has fitted
  what it knows since then, also each time when it confirmed a block early, and if few oppose `C` in
  the votes that it used to vote since then. Slot `j` is the last that it has counted. A lock from
  an early confirmation can only bring it higher. -/
  highest : ∀ t, t₀ ≤ t → t ≤ z → ∀ u ∈ honest t, e.turn u t → ∀ j, 4 * j + 6 ≤ t → t ≤ 4 * j + 9 →
    ∀ C, locks.writes u j C →
      (∀ t', 4 * j + 6 ≤ t' → t' ≤ t → C ∈ ((K u t').limits f).cross) →
        C ∈ ((e.knows u t).limits f).cross →
        (4 * j + 8 ≤ t → (∀ l ∈ locks.early u (j + 2), C ∈ l.cross) ∧
          Tolerated (fun _ A => A.ncard) committee (j + 1) (r.view locks.ballot u (j + 1)) C) →
        ∃ X, e.source u t = some X ∧ C ≤ X
  /-- **An honest leader puts all votes on the chain** that it has and that speak about the height
  of this chain. It has all that were signed long enough before. -/
  carried : ∀ s, 4 * (s + 1) ≤ z → ∀ p Q, (p, Q) ∈ r.leaders (s + 1) →
    ∀ u ∈ honest (4 * (s + 1)), ∀ t, max t t₀ + e.way ≤ 4 * (s + 1) → ∀ x ∈ e.sends u t,
      x.height = f.height Q.parent → f.Enters Q.parent x.block → (u, x) ∈ e.votes Q.block

/-! ## The claim -/

/-- **What moves finality in a healthy run**, from slot `g` to time `z`. At least two thirds of the
validators are honest throughout, and the voters are more than half of each committee. -/
structure Growing (committee : Nat → Set V) (locks : SignerLocks V B) (r : Run V B)
    (f : Record V B) (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : Set V)
    (e : FinalityRun V B) (g z : Nat) : Prop where
  members : ∀ s, r.voters s ∪ r.others s ⊆ committee s
  half : ∀ s ≥ g, 4 * s + 2 ≤ z → (committee s).ncard < 2 * (r.voters s).ncard
  few : 3 * {v | f.Offends v}.ncard < Nat.card V
  most : 3 * honestᶜ.ncard ≤ Nat.card V
  /-- The slot of a proposal is that of its leader. -/
  slots : ∀ s p Q, (p, Q) ∈ r.leaders (s + 1) → e.slot Q.block = s + 1
  moves : Moves f justified e
  signing : Signing committee locks r f justified K (fun _ => honest) e (4 * g) z
  /-- **The root is the newest finalized block** that a node knows of. Today it is so unless
  finality conflicts. -/
  newest : ∀ v t, ∀ b ∈ r.has v t, ∀ p, f.final b = some p → p.2 ≤ (K v t).root

/-- **Leaders in time.** `O` says in which slots there is a leader, counted from the first one.
Leaders `m` slots apart or more are far enough for a round of votes. Two rounds lead from the first
leader to one at `m₂`. And no height lasts for a timeout: for each slot `i` until then, there is a
leader in this slot or later, and one a round after it that comes less than a timeout after `i`.

For example, leaders at `0`, `m`, `2 m` and `3 m` are in time if two rounds fit into a timeout. With
a leader in every slot it is enough that a timeout is longer than one round. -/
structure Timely (O : Set Nat) (m timeout : Nat) : Prop where
  first : 0 ∈ O
  served : ∃ m₁ ∈ O, ∃ m₂ ∈ O, m ≤ m₁ ∧ m₁ + m ≤ m₂ ∧
    ∀ i, 1 ≤ i → i ≤ m₂ → ∃ a ∈ O, ∃ b ∈ O, i ≤ a ∧ a + m ≤ b ∧ b < i + timeout

/-- **Leaders' blocks become final**, in a run with outcome `o` that is renewed in slot `a`. Let the
slots stay good. Let slot `s₁ + 1` have a sole honest leader, after slot `a`. Let other slots have
one too, a timeout later or more: `s + 1`, and those `j` slots after it, for the `j` in `O`. Let
them be in time (`Timely`). Then the chain gains a height from each leader to every one that comes a
round later or more. From some leader `M` of them on, each is three heights above the first. And
every node that has its block has finalized the first one's block, with all below it.

The first leader and the timeout are the time in which the chain leaves the heights of the
disturbance, by a timeout if need be. After that the claim holds for every such `s`. A round of `m`
slots pays for the count, the turn and the way of a vote. -/
def Finalizes (o : Outcome V B) (r : Run V B) (f : Record V B) (K : V → Nat → Known B)
    (e : FinalityRun V B) (g a z : Nat) : Prop :=
  ∀ (s₁ s m l : Nat) (O : Set Nat) (p₁ : V) (Q₁ : Proposal V B) (p : Nat → V)
    (Q : Nat → Proposal V B),
    4 * (s + l + 1) ≤ z → Timely O m e.timeout → (∀ j ∈ O, j ≤ l) →
      6 + e.wait + e.way ≤ 4 * m → 7 + e.wait ≤ 4 * m →
      a ≤ s₁ → s₁ + e.timeout ≤ s → o.GoodFrom g (s + l) →
      o.onlyLeader s₁ p₁ Q₁ → (∀ j ∈ O, o.onlyLeader (s + j) (p j) (Q j)) →
        (∀ i ∈ O, ∀ j ∈ O, i + m ≤ j → f.height (Q i).block < f.height (Q j).block) ∧
          ∃ M ∈ O, ∀ j ∈ O, M ≤ j → f.height (Q 0).block + 3 ≤ f.height (Q j).block ∧
            ∀ v t, (Q j).block ∈ r.has v t → (Q 0).block ≤ (K v t).root

/-- **Finality keeps growing** once the chain is renewed, as a healthy run is
(`Combined/TodayReset`). -/
def FinalityGrows (V B : Type) [PartialOrder B] [OrderBot B] (k c : Nat) : Prop :=
  ∀ (committee : Nat → Set V) (rank : B → Nat) (r : Run V B) (f : Record V B)
    (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : Set V)
    (e : FinalityRun V B) (g H a z : Nat),
      let P := goldilocks k c committee rank (fun v t => (K v t).limits f) r.domain
      Runs k c committee rank r f justified K honest →
        Growing committee (signerLocks k c committee rank f K r) r f justified K honest e g z →
          Renewed f P r g H a → Finalizes (r.outcome P) r f K e g a z

/-- **This happens**: a run meets all these conditions, with one leader after the other. -/
def GrowthHappens : Prop := ∃ (V B : Type) (_ : Finite V) (_ : PartialOrder B) (_ : OrderBot B)
  (k c : Nat) (committee : Nat → Set V) (rank : B → Nat) (r : Run V B) (f : Record V B)
  (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : Set V)
  (e : FinalityRun V B) (g H a m : Nat),
    let P := goldilocks k c committee rank (fun v t => (K v t).limits f) r.domain
    let o := r.outcome P
    2 ≤ k ∧ 2 ≤ c ∧ 2 ≤ m ∧ 3 * m ≤ e.timeout ∧ 6 + e.wait + e.way ≤ 4 * m ∧ 7 + e.wait ≤ 4 * m ∧
      1 ≤ e.way ∧ 1 ≤ H ∧ Runs k c committee rank r f justified K honest ∧
        (∀ z, Growing committee (signerLocks k c committee rank f K r) r f justified K honest e g
          z) ∧
        Renewed f P r g H a ∧ (∀ s ≥ g, o.good s ∧ ∃ p Q, o.onlyLeader s p Q)

end Consensus.Layers.Today
end

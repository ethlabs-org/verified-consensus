module
public import ConsensusLeanLayers.Combined.Today
public import ConsensusLeanLayers.Epbs.Blocks

@[expose] public section

/-! # Today's ePBS Goldilocks on paper

**Not certified**: what we certify is in `Challenge.lean` (`layers/DESIGN.md`).

The rules of `Combined/Today`, where a builder sends the payload of a block later than the block, or
never. Counting, results, locks, giving up, finality and its limits, and taking votes from proposals
are used as they are, on the places of `Epbs/Blocks`. What changes:

* **The walk** settles the payload of each block that it passes (`guide`). It does not ask for a
  majority there. For the block of the slot just counted a *payload committee* decides (`Says`), and
  for an older one the votes do (`Settles`).
* **A voter** takes the payload of that last block only if it came in time, or if the proposal is on
  it (`ready`).
* **A second block of the slot**, even one that the node cannot take, cancels the proposal
  (`Mail.lone`). The voter takes no votes from it, and does not take the payload for its sake.
* **A voter** never leaves the payload of an older block open (`ballot`).

The rules are those of the Lean specification of ePBS Goldilocks, but for two things. This level has
no optimistic confirmation, and it moves a new lock when it is written, as `Combined/Today` does.
So no engine runs it: ePBS has no switch for optimistic confirmation. `Combined/TodayEpbsQuick` has
the rules that its nodes run.

Left out: builders, bids and payments, and whether a payload is valid. How the payload committee
votes is in `Combined/TodayEpbsMembers`. -/

namespace Consensus.Layers.TodayEpbs

open Chain Epbs Finality Framed

variable {V B : Type} [PartialOrder B] [OrderBot B] {onPayload : B → Prop}

/-! ## The payload committee -/

/-- A vote of the payload committee names a block, and says whether its payload came. -/
abbrev PayloadVotes (V B : Type) := Votes V (B × Bool)

/-- **What a node gets besides blocks and votes.** -/
structure Mail (V B : Type) where
  /-- The votes of the payload committee of slot `s` that a node has after `d` delays. -/
  votes : V → (s d : Nat) → PayloadVotes V B
  /-- By this time the node has got at most one signed block of the slot. It notes a second one when
  it comes, also if it never takes this block. -/
  lone : V → (time : Nat) → Prop

instance : CoeFun (Mail V B) fun _ => V → (s d : Nat) → PayloadVotes V B := ⟨Mail.votes⟩

/-- The members that count for a side: those with a vote for it, and those that voted twice. -/
def favoured (now : PayloadVotes V B) (side : Set (B × Bool)) : Set V :=
  {x | (∃ y ∈ side, (x, y) ∈ now) ∨ x ∈ votedTwice now}

/-- **The committee says that the payload of `b` came**: more members say so than not. If the only
proposal is on this payload (`bound`), late votes and those who voted twice count for it, and else
against it. For the other side only members count that were heard before the cut, with no vote for
the favoured side. So a voter that had less than the proposer decides as the proposer did. -/
def Says (bound : Prop) (cut now : PayloadVotes V B) (b : B) : Prop :=
  let F := favoured now {y | y = (b, true) ↔ bound}
  let G := heard cut \ F
  (bound → G.ncard < F.ncard) ∧ (¬ bound → F.ncard < G.ncard)

/-! ## The walk -/

section Rules

variable (slot : B → Nat) (rank : B → Nat)
  (came : V → (s time : Nat) → B → Prop) (Φ : V → Nat → Limits (Place onPayload))
  (dom : V → Nat → Set (Place onPayload))

/-- The walk of `Combined/Today`. -/
noncomputable abbrev plain (cross stop : Set (Place onPayload)) (s : Nat)
    (S : Look V (Place onPayload)) : Guide (Place onPayload) :=
  byScore (fun _ A => A.ncard) (fun X => rank X.block) cross stop s S

/-- **Node `v` takes the payload of `b`**, given votes of slot `s`. If `b` is of this slot, `came`
says so. Of an older block it takes the payload if more than half voted for this, and not more
against it. -/
def Settles (v : V) (s : Nat) (S : Look V (Place onPayload)) (b : B) : Prop :=
  let g := plain rank Set.univ Set.univ s S
  (slot b = s → came v s S.time b) ∧
    (slot b ≠ s → g.counts ⟨b, .paid⟩ ∧ g.score ⟨b, .missed⟩ ≤ g.score ⟨b, .paid⟩)

open Classical in
/-- **The walk.** From block to block it is that of `Combined/Today`. At a block before slot `n` it
goes on to the block with its payload if `paid` says so, and else without it. If only one of these
may be crossed, it takes that one. -/
noncomputable def settling (n : Nat) (paid : B → Prop) (cross stop : Set (Place onPayload))
    (s : Nat) (S : Look V (Place onPayload)) : Guide (Place onPayload) :=
  let g := plain rank cross stop s S
  { g with
    counts := fun D => if D.payload = .open then g.counts D else slot D.block < n
    score := fun D => if D.payload = .open then g.score D else
      if D.payload = .paid ↔ paid D.block then 1 else 0 }

/-- The walk of a proposer and of a voter of slot `s + 1`. -/
noncomputable abbrev guide (v : V) (cross stop : Set (Place onPayload)) (s : Nat)
    (S : Look V (Place onPayload)) : Guide (Place onPayload) :=
  settling slot rank (s + 1) (Settles slot rank came v s S) cross stop s S

/-- **Counting.** Only heads are found in another way. -/
noncomputable def count : Count V (Place onPayload) :=
  { byWalkIn (fun _ A => A.ncard) (fun X => rank X.block) Φ dom with
    heads := fun v s locks S => {H | let L := forHead Φ dom v s S.time
      (guide slot rank came v L.cross L.stop s S).IsEnd (insert L.root locks) H} }

/-- **Votes from a proposal** count as before, but only if the voter got no other block of the slot
(`Mail.lone`). -/
def taking (lone : V → (time : Nat) → Prop) : Ballot V (Place onPayload) :=
  { twoProposals with takes := fun s v S => {Q | S = {Q} ∧ lone v (4 * s + 1)} }

/-- **Two proposals**, as before. If no proposal sits on the head, a voter votes for its head, and
settles the payload of this block. The walk has done so, unless it ended at a lock beyond which it
may not go. `view v s` are the votes that `v` uses. -/
noncomputable def ballot (lone : V → (time : Nat) → Prop)
    (view : V → Nat → Look V (Place onPayload)) : Ballot V (Place onPayload) :=
  { taking lone with
    picks := fun s v S H X => (∃ Q ∈ S, Q.parent = H ∧ X = Q.block) ∨ (∀ Q ∈ S, Q.parent ≠ H) ∧
      (guide slot rank came v {D ∈ (Φ v (4 * (s - 1) + 5)).cross | D.payload ≠ .open} Set.univ
        (s - 1) (view v (s - 1))).IsEnd {H} X }

/-- **The protocol of the chain.** The locks are those of `Combined/Today`. -/
noncomputable def goldilocks (k c : Nat) (committee : Nat → Set V)
    (lone : V → (time : Nat) → Prop) (view : V → Nat → Look V (Place onPayload)) :
    Parts V (Place onPayload) :=
  (count slot rank came Φ dom).with ((Today.locks (fun _ A => A.ncard) committee k c).within Φ)
    (ballot slot rank came Φ lone view)

end Rules

/-! ## The rules for a run -/

/-- The only proposal that `v` received in slot `s + 1` is on the payload of `b`, and `v` got no
other block of that slot. -/
def bound (r : Run V (Place onPayload)) (P : Mail V B) (v : V) (s : Nat) (b : B) : Prop :=
  P.lone v (4 * s + 5) ∧ ∃ Q, r.received (s + 1) v = {Q} ∧ ⟨b, .paid⟩ ≤ Q.block

/-- **The payload of `b`, a block of slot `s`, came**, for a voter of slot `s + 1`: the proposal is
on it, or the node had it 3 delays after the start of slot `s`; and the committee says so, cut at
that time. A proposer knows no proposal, and uses all that it has. `P v s d` are the votes of the
payload committee of slot `s` that `v` has after `d` delays. -/
def ready (r : Run V (Place onPayload)) (P : Mail V B) (v : V)
    (s time : Nat) (b : B) : Prop :=
  if time = 4 * s + 5 then (bound r P v s b ∨ ⟨b, .paid⟩ ∈ r.has v (4 * s + 3)) ∧
    Says (bound r P v s b) (P v s 3) (P v s 5) b
  else ⟨b, .paid⟩ ∈ r.has v (4 * s + 4) ∧ Says False (P v s 4) (P v s 4) b

/-- **The vote domain**, as before. With a block it has the place without the payload. -/
def domain (r : Run V (Place onPayload)) (v : V) (s : Nat) : Set (Place onPayload) :=
  r.domain v s ∪ {X | X.payload = .missed ∧ ⟨X.block, .open⟩ ∈ r.domain v s}

/-- The protocol for a run `r` with the mail `P`. -/
noncomputable def protocol (slot rank : B → Nat) (k c : Nat) (committee : Nat → Set V)
    (Φ : V → Nat → Limits (Place onPayload)) (r : Run V (Place onPayload))
    (P : Mail V B) : Parts V (Place onPayload) :=
  goldilocks slot rank (ready r P) Φ (domain r) k c committee P.lone
    (r.view (taking P.lone))

/-- **What places are**, for a run and finality. -/
structure Placed (slot : B → Nat) (r : Run V (Place onPayload)) (f : Record V (Place onPayload))
    (justified : Place onPayload → Option (Nat × Place onPayload)) : Prop where
  genesis : slot ⊥ = 0
  later : StrictMono slot
  /-- A proposal is a block of its slot, and its payload is open. -/
  proposal : ∀ s v, ∀ Q ∈ r.received s v, slot Q.block.block = s ∧ Q.block.payload = .open
  /-- No block is there before its slot has begun. -/
  start : ∀ v t, ∀ X ∈ r.has v t, X.block = ⊥ ∨ 4 * slot X.block < t
  /-- Who has a block can also go on without its payload. -/
  missed : ∀ v t b, ⟨b, .open⟩ ∈ r.has v t → ⟨b, .missed⟩ ∈ r.has v t
  /-- A vote for a place that some node ever has fits its slot. One that does not fit is as good as
  one for a block that nobody has, and is read like this. -/
  fits : ∀ v s d x X, (x, X) ∈ r.seen v s d → (∃ w t, X ∈ r.has w t) → X.Fits slot s
  /-- So does each vote that a proposal lists. -/
  listed : ∀ s v, ∀ Q ∈ r.received (s + 1) v, ∀ x X, (x, X) ∈ Q.votes.all →
    (∃ w t, X ∈ r.has w t) → X.Fits slot s
  /-- Finality speaks of blocks, not of payloads. -/
  height : ∀ X, f.height X = f.height ⟨X.block, .open⟩
  justified : ∀ X h J, justified X = some (h, J) → J.payload = .open
  leaving : ∀ X u h T, (u, h, T) ∈ f.leaving X → T.payload = .open

/-- **The rules for a run**, for a chain with protocol `G`. `locked` says which locks a node can use
for finality at a time. -/
structure RunsOf (G : Parts V (Place onPayload))
    (locked : V → (time : Nat) → Place onPayload → Prop) (slot rank : B → Nat)
    (r : Run V (Place onPayload)) (P : Mail V B)
    (f : Record V (Place onPayload))
    (justified : Place onPayload → Option (Nat × Place onPayload))
    (K : V → Nat → Known (Place onPayload)) (honest : Set V) : Prop where
  ranks : rank.Injective
  chain : r.Follows G
  placed : Placed slot r f justified
  /-- An awake node forgets no vote of a payload committee until it has voted in the next slot. -/
  keeps : ∀ s d', d' ≤ 5 → ∀ v ∈ r.up s d', ∀ d ≤ d', P v s d ⊆ P v s d'
  finality : f.Rules (twoThirds V (Place onPayload))
  tied : Tied f justified K locked r honest
  enough : 3 * honestᶜ.ncard < 2 * Nat.card V

/-- **A run of the level.** -/
abbrev Runs (k c : Nat) (committee : Nat → Set V) (slot rank : B → Nat)
    (r : Run V (Place onPayload)) (P : Mail V B)
    (f : Record V (Place onPayload))
    (justified : Place onPayload → Option (Nat × Place onPayload))
    (K : V → Nat → Known (Place onPayload)) (honest : Set V) : Prop :=
  let G := protocol slot rank k c committee (fun v t => (K v t).limits f) r P
  RunsOf G (G.locked r) slot rank r P f justified K honest

/-! ## The claims -/

/-- The votes of the payload committee of slot `s` go round within one delay, like other votes. -/
def Passed (r : Run V (Place onPayload)) (P : Mail V B) (s : Nat) :
    Prop :=
  ∀ d, 3 ≤ d → d ≤ 4 → ∀ v ∈ r.up s d, ∀ w ∈ r.up s (d + 1),
    (d = 4 → w ∉ r.early (s + 1)) → Backed (P v s d) (P w s (d + 1))

/-- **The outcome `o` of the chain, for ePBS.** For progress the votes of the payload committee have
to go round too, and no voter gets a second block of the slot. The link to the nodes has to prove
this: a sole honest proposer signs one block, and nobody can sign in its name. Safety, outages and
finality ask neither. -/
def heeding (o : Outcome V (Place onPayload)) (r : Run V (Place onPayload))
    (P : Mail V B) : Outcome V (Place onPayload) :=
  { o with onlyLeader := fun s p Q => o.onlyLeader s p Q ∧ Passed r P s ∧
    ∀ v ∈ r.voters (s + 1), P.lone v (4 * s + 5) }

/-- **The outcome of the level.** -/
abbrev outcome (G : Parts V (Place onPayload)) (r : Run V (Place onPayload))
    (P : Mail V B) : Outcome V (Place onPayload) :=
  heeding (r.outcome G) r P

/-- **A payload gets in** from slot `g` on, as long as the slots are good. With `g = 0` this is from
a good start. After trouble it holds once the chain is renewed (`TodayEpbsQuick.PayloadsReturn`).
Slots `s + 1` and `s + 2` each have a sole honest proposer. When the second one proposes, it has the
payload of the first block `a`, and of the payload committee more members told it that the payload
came than not. Then it builds on the payload, and every awake node confirms the payload one slot
after the block. -/
def PayloadIn (G : Parts V (Place onPayload)) (r : Run V (Place onPayload))
    (P : Mail V B) (o : Outcome V (Place onPayload) := outcome G r P) (g : Nat := 0) :
    Prop :=
  ∀ s p Q p' Q' a, g ≤ s → o.GoodFrom g (s + 2) → o.onlyLeader s p Q →
    o.onlyLeader (s + 1) p' Q' → Q.block = ⟨a, .open⟩ → ready r P p' (s + 1) (4 * (s + 1) + 4) a →
      Q'.parent = ⟨a, .paid⟩ ∧ ∀ v ∈ r.awake (s + 2), r.Confirms G v (s + 2) ⟨a, .paid⟩

/-- **What is claimed**: the guarantees of `Combined/Today`, for places. So a confirmed payload is
safe and survives an outage like a block, and so is the decision to go on without one. And payloads
get in. -/
def Claims (V B : Type) [PartialOrder B] [OrderBot B] (onPayload : B → Prop) (k c : Nat) : Prop :=
  ∀ (committee : Nat → Set V) (slot rank : B → Nat) (r : Run V (Place onPayload))
    (P : Mail V B) (f : Record V (Place onPayload))
    (justified : Place onPayload → Option (Nat × Place onPayload))
    (K : V → Nat → Known (Place onPayload)) (honest : Set V),
      Runs k c committee slot rank r P f justified K honest →
        let G := protocol slot rank k c committee (fun v t => (K v t).limits f) r P
        Guarantees f K G r k (outages := Today.FewOthers committee r) (frozen := True)
          (o := outcome G r P) ∧ PayloadIn G r P

/-- **The rules can be followed, and both ways to go on occur.** There is a run in which every slot
is good, nobody is faulty and a new block comes in every slot. The payload of block `a` comes after
the votes for `a`, and that of block `b` never comes. The chain goes on with the first and without
the second, and all nodes confirm both decisions. -/
def BothOccur : Prop := ∃ (V B : Type) (_ : Finite V) (_ : PartialOrder B) (_ : OrderBot B)
  (onPayload : B → Prop) (committee : Nat → Set V) (slot rank : B → Nat)
  (r : Run V (Place onPayload)) (P : Mail V B)
  (f : Record V (Place onPayload)) (justified : Place onPayload → Option (Nat × Place onPayload))
  (K : V → Nat → Known (Place onPayload)),
    let G := protocol slot rank 2 2 committee (fun v t => (K v t).limits f) r P
    let o := outcome G r P
    Runs 2 2 committee slot rank r P f justified K Set.univ ∧
    (∀ s, o.good s ∧ r.others s = ∅ ∧ ∃ p Q, o.onlyLeader s p Q) ∧ ∃ a b,
      (∀ v, ⟨a, .open⟩ ∈ r.has v (4 * slot a + 1) ∧ ⟨a, .paid⟩ ∉ r.has v (4 * slot a + 1)) ∧
      (∀ v t, ⟨b, .paid⟩ ∉ r.has v t) ∧ ∃ s, ∀ v, r.Confirms G v s ⟨a, .paid⟩ ∧
        r.Confirms G v s ⟨b, .missed⟩

/-- **A second block changes a vote, also if the voter never takes it.** There is a run in which
every slot is good, and in some slot `s + 1`
* a voter receives one proposal, which is on the payload of block `a` of slot `s`;
* it has this payload, and if it favoured the proposal, the committee would say that it came;
* but it got a second block of the slot. So it does not favour the proposal, votes to go on without
  the payload, and confirms this. -/
def LoneActs : Prop := ∃ (V B : Type) (_ : Finite V) (_ : PartialOrder B) (_ : OrderBot B)
  (onPayload : B → Prop) (committee : Nat → Set V) (slot rank : B → Nat)
  (r : Run V (Place onPayload)) (P : Mail V B) (f : Record V (Place onPayload))
  (justified : Place onPayload → Option (Nat × Place onPayload))
  (K : V → Nat → Known (Place onPayload)) (honest : Set V),
    let G := protocol slot rank 2 2 committee (fun v t => (K v t).limits f) r P
    Runs 2 2 committee slot rank r P f justified K honest ∧ (∀ s, (outcome G r P).good s) ∧
    ∃ s Q a, ∃ w ∈ r.voters (s + 1), slot a = s ∧ Q.parent = ⟨a, .paid⟩ ∧
      r.received (s + 1) w = {Q} ∧ ¬ P.lone w (4 * s + 5) ∧ ⟨a, .paid⟩ ∈ r.has w (4 * s + 3) ∧
      Says True (P w s 3) (P w s 5) a ∧ ¬ Says False (P w s 3) (P w s 5) a ∧
      r.vote (s + 1) w = ⟨a, .missed⟩ ∧ r.Confirms G w (s + 1) ⟨a, .missed⟩

end Consensus.Layers.TodayEpbs
end

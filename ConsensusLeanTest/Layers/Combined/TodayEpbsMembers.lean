module
public import ConsensusLeanTest.Layers.Combined.TodayEpbs

@[expose] public section

/-! # How the payload committee of today's ePBS votes

`Combined/TodayEpbs` leaves the votes of the payload committee open. Here are the rules for its
members, from the Lean specification of ePBS Goldilocks. **A payload that is out in time then gets
in**, and no longer because the committee is assumed to say so.

* **When**: a member votes once, 2 delays after the start of its slot, when it has counted the slot
  before.
* **On which block**: on that of its head. It finds the head by the walk of `Combined/TodayEpbs`,
  with the votes of *this* slot that it has by then, among all blocks that it knows. It enters a
  block of this slot also without a majority (`entering`), and leaves its payload open. Of the
  block before, it takes the payload if more votes are for this than against it. If these are as
  many, which is so without votes, the committee of the slot before decides (`Weighs`).
* **What it says**: whether it has the payload of this block now.

**Its locks** are those that it has right after the count (`memberLocks`). A lock binds through its
last slot, and a member acts in the slot after the one that it has counted. So a lock whose last
slot this is still binds the member. It binds no vote any more, since that of this slot is cast.

**Why members agree on the block.** They look at votes that have just been cast. If a slot has a
sole honest proposer, all voters voted for its block, and in a good slot these votes are there after
2 delays. So nothing is asked of what members knew before.

Nothing here is needed for safety, outages or finality. -/

namespace Consensus.Layers.TodayEpbs

open Chain Epbs Finality Framed

variable {V B : Type} [PartialOrder B] [OrderBot B] {onPayload : B → Prop}

/-- **The payload committees**, slot by slot. -/
structure Members (V B : Type) where
  /-- The honest members that are awake for their vote. -/
  honest : Nat → Set V
  /-- The other members that may vote. -/
  others : Nat → Set V
  /-- The vote of an honest member: a block, and whether its payload came. -/
  tells : Nat → V → B × Bool

/-! ## The locks of a member -/

/-- **The locks of a node right after it has counted slot `s`**, those that still bind in slot
`s + 1`. `Locks.held` keeps only those that bind a later vote. -/
noncomputable def afterCount {A : Type} (Λ : Locks V A) (v : V) (D : Diary V A) (s : Nat) :
    Set (Lock A) :=
  let H := Λ.next v D s (Λ.held v D s)
  {L ∈ Λ.stored v D s (H ∪ Λ.writes s (fun i _ => D.notes i) (Λ.trims v s '' H)) | s + 1 ≤ L.last}

/-- **What binds a member** of slot `s + 1` that uses these votes of its slot: they move its locks,
as with a vote. `b` says what nodes do with proposals. -/
noncomputable def memberLocks (k c : Nat) (committee : Nat → Set V)
    (Φ : V → Nat → Limits (Place onPayload)) (b : Ballot V (Place onPayload))
    (r : Run V (Place onPayload)) :
    V → (slot : Nat) → Look V (Place onPayload) → Set (Place onPayload)
  | _, 0, _ => ∅
  | v, s + 1, S =>
    let Λ := (Today.locks (fun _ A => A.ncard) committee k c).within Φ
    Lock.block '' Λ.moved v (s + 1) S (afterCount Λ v (r.diary b v) s)

section Rules

variable (slot rank : B → Nat) (Φ : V → Nat → Limits (Place onPayload))
  (r : Run V (Place onPayload)) (P : Mail V B)

/-- As `bound`, for the only block of slot `s` that `v` has at this time. A member looks a delay
later than a voter, and can have got another block since. -/
def boundAt (v : V) (s time : Nat) (b : B) : Prop :=
  P.lone v time ∧ ∃ c, {d | slot d = s ∧ (⟨d, .open⟩ : Place onPayload) ∈ r.has v time} = {c} ∧
    (⟨b, .paid⟩ : Place onPayload) ≤ ⟨c, .open⟩

/-- **A member of slot `s` takes the payload of `b`**, given votes of slot `s`. An older block is
settled as in `Settles`. For the block of slot `s - 1` votes need no majority. If as many are for
the payload as against it, the committee of that slot decides, counted as by a voter (`boundAt`). -/
def Weighs (v : V) (s : Nat) (S : Look V (Place onPayload)) (b : B) : Prop :=
  let g := plain rank Set.univ Set.univ s S
  (slot b + 1 = s → g.score ⟨b, .missed⟩ < g.score ⟨b, .paid⟩ ∨
    g.score ⟨b, .missed⟩ = g.score ⟨b, .paid⟩ ∧
      Says (boundAt slot r P v s S.time b) (P v (s - 1) 3) (P v (s - 1) 6) b) ∧
  (slot b + 1 ≠ s → g.counts ⟨b, .paid⟩ ∧ g.score ⟨b, .missed⟩ ≤ g.score ⟨b, .paid⟩)

/-- A walk that enters the blocks of slot `s` also without enough votes. -/
def entering (s : Nat) (g : Guide (Place onPayload)) : Guide (Place onPayload) :=
  { g with counts := fun D => g.counts D ∨ slot D.block = s ∧ D.payload = .open }

/-- **The head of a member** 2 delays after the start of slot `s`. The walk starts at its highest
lock, as for a vote. `locks` are those of members. -/
def Finds (locks : V → Nat → Look V (Place onPayload) → Set (Place onPayload)) (v : V) (s : Nat)
    (H : Place onPayload) : Prop :=
  let S := r.look v s 2 (4 * s + 2)
  let L := Φ v (4 * s + 2)
  (entering slot s (settling slot rank s (Weighs slot rank r P v s S) L.cross L.stop s S)).IsEnd
    (insert L.root (locks v s S)) H

/-- **The rules of the payload committee**, from slot 1 on. `P v s d` are its votes of slot `s` that
`v` has after `d` delays. -/
structure Reports
    (locks : V → Nat → Look V (Place onPayload) → Set (Place onPayload)) (M : Members V B) :
    Prop where
  /-- An honest member has counted the slot before. -/
  awake : ∀ s, M.honest (s + 1) ⊆ r.awake s ∩ r.up (s + 1) 2
  votes : ∀ s, ∀ v ∈ M.honest (s + 1), ∃ H, Finds slot rank Φ r P locks v (s + 1) H ∧
    (M.tells (s + 1) v).1 = H.block ∧
      ((M.tells (s + 1) v).2 = true ↔ ⟨H.block, .paid⟩ ∈ r.has v (4 * (s + 1) + 2))
  /-- Only members vote, and an honest one votes once. -/
  genuine : ∀ v s d x y, (x, y) ∈ P v s d →
    (x ∈ M.honest s ∨ x ∈ M.others s) ∧ (x ∈ M.honest s → y = M.tells s x)

end Rules

/-! ## The claims -/

/-- **Honest members agree**, from a good start. If slot `s + 1` has a sole honest proposer, they
all vote on its block, and each says whether it has the payload. -/
def MembersAgree (o : Outcome V (Place onPayload)) (r : Run V (Place onPayload))
    (M : Members V B) : Prop :=
  ∀ s p Q a, o.GoodFrom 0 (s + 1) → o.onlyLeader s p Q → Q.block = ⟨a, .open⟩ →
    ∀ v ∈ M.honest (s + 1), (M.tells (s + 1) v).1 = a ∧
      ((M.tells (s + 1) v).2 = true ↔ ⟨a, .paid⟩ ∈ r.has v (4 * (s + 1) + 2))

/-- **The payload committee of slot `s` works**: more honest members are awake than there are other
members that may vote, and their votes arrive within one delay. -/
def Works (r : Run V (Place onPayload)) (P : Mail V B) (M : Members V B)
    (s : Nat) : Prop :=
  (M.others s).ncard < (M.honest s).ncard ∧
    ∀ x ∈ M.honest s, ∀ v ∈ r.up s 3, (x, M.tells s x) ∈ P v s 3

/-- **A payload that is out in time gets in**, from a good start. Slots `s + 1` and `s + 2` each
have a sole honest proposer, and the payload committee of slot `s + 1` works. If its honest members
have the payload of the first block `a` when they vote, the second proposer builds on this payload,
and every awake node confirms it one slot after the block. -/
def TimelyIn (G : Parts V (Place onPayload)) (r : Run V (Place onPayload))
    (P : Mail V B) (M : Members V B)
    (o : Outcome V (Place onPayload) := outcome G r P) : Prop :=
  ∀ s p Q p' Q' a, o.GoodFrom 0 (s + 2) → o.onlyLeader s p Q → o.onlyLeader (s + 1) p' Q' →
    Q.block = ⟨a, .open⟩ → Works r P M (s + 1) →
      (∀ v ∈ M.honest (s + 1), ⟨a, .paid⟩ ∈ r.has v (4 * (s + 1) + 2)) →
        Q'.parent = ⟨a, .paid⟩ ∧ ∀ v ∈ r.awake (s + 2), r.Confirms G v (s + 2) ⟨a, .paid⟩

/-- **What is claimed**, on every run of `Combined/TodayEpbs` whose committees follow the rules. -/
def MemberClaims (V B : Type) [PartialOrder B] [OrderBot B] (onPayload : B → Prop) (k c : Nat) :
    Prop :=
  ∀ (committee : Nat → Set V) (slot rank : B → Nat) (r : Run V (Place onPayload))
    (P : Mail V B) (f : Record V (Place onPayload))
    (justified : Place onPayload → Option (Nat × Place onPayload))
    (K : V → Nat → Known (Place onPayload)) (honest : Set V) (M : Members V B),
      let Φ := fun v t => (K v t).limits f
      let G := protocol slot rank k c committee Φ r P
      Runs k c committee slot rank r P f justified K honest →
        Reports slot rank Φ r P (memberLocks k c committee Φ G.ballot r) M →
        MembersAgree (outcome G r P) r M ∧ TimelyIn G r P M

/-- **The rule for late votes and for members that vote twice decides.** There is a run in which
every slot is good and has a sole honest proposer, and in some slot `s`
* the proposer of slot `s + 1` builds on the payload of block `a` of slot `s`;
* after the freeze a voter gets a second vote of one member, and the first vote of another, which
  says that the payload did not come;
* if it did not favour the proposal, the voter would go on without the payload, since as many
  members count for this as against it;
* with the rule it votes for the proposal, and confirms it. -/
def RuleActs : Prop := ∃ (V B : Type) (_ : Finite V) (_ : PartialOrder B) (_ : OrderBot B)
  (onPayload : B → Prop) (committee : Nat → Set V) (slot rank : B → Nat)
  (r : Run V (Place onPayload)) (P : Mail V B)
  (f : Record V (Place onPayload)) (justified : Place onPayload → Option (Nat × Place onPayload))
  (K : V → Nat → Known (Place onPayload)) (honest : Set V) (M : Members V B),
    let Φ := fun v t => (K v t).limits f
    let G := protocol slot rank 2 2 committee Φ r P
    let o := outcome G r P
    Runs 2 2 committee slot rank r P f justified K honest ∧
    Reports slot rank Φ r P (memberLocks 2 2 committee Φ G.ballot r) M ∧
    (∀ s, o.good s ∧ ∃ p Q, o.onlyLeader s p Q) ∧ ∃ s p Q a, ∃ w ∈ r.voters (s + 1),
      o.onlyLeader s p Q ∧ slot a = s ∧ Q.parent = ⟨a, .paid⟩ ∧
      (∃ x ∈ votedTwice (P w s 5), x ∉ votedTwice (P w s 3)) ∧
      (∃ x, x ∉ heard (P w s 3) ∧ (x, a, false) ∈ P w s 5) ∧
      ¬ Says False (P w s 3) (P w s 5) a ∧ Says (bound r P w s a) (P w s 3) (P w s 5) a ∧
      r.vote (s + 1) w = Q.block ∧ r.Confirms G w (s + 1) Q.block

/-- **A member votes on a block of its slot that got no votes.** There is a run in which every slot
is good, and in some slot `s` a block `b` comes after all have voted. The voters voted for a place
below it, and the honest members of the payload committee vote on `b`. -/
def LateSeen : Prop := ∃ (V B : Type) (_ : Finite V) (_ : PartialOrder B) (_ : OrderBot B)
  (onPayload : B → Prop) (committee : Nat → Set V) (slot rank : B → Nat)
  (r : Run V (Place onPayload)) (P : Mail V B) (f : Record V (Place onPayload))
  (justified : Place onPayload → Option (Nat × Place onPayload))
  (K : V → Nat → Known (Place onPayload)) (honest : Set V) (M : Members V B),
    let Φ := fun v t => (K v t).limits f
    let G := protocol slot rank 2 2 committee Φ r P
    Runs 2 2 committee slot rank r P f justified K honest ∧
    Reports slot rank Φ r P (memberLocks 2 2 committee Φ G.ballot r) M ∧
    (∀ s, (outcome G r P).good s) ∧ ∃ s b, slot b = s ∧ (r.voters s).Nonempty ∧
      (∀ v ∈ r.voters s, ⟨b, .open⟩ ∉ r.has v (4 * s + 1) ∧ r.vote s v < ⟨b, .open⟩) ∧
      (M.honest s).Nonempty ∧ ∀ v ∈ M.honest s, (M.tells s v).1 = b

end Consensus.Layers.TodayEpbs
end

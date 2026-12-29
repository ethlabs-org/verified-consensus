module
public import ConsensusLeanLayers.Combined.TodayEpbsMembers
public import ConsensusLeanLayers.Optimistic.Level

@[expose] public section

/-! # Today's ePBS Goldilocks on paper, with optimistic confirmation

**Not certified**: what we certify is in `Challenge.lean` (`layers/DESIGN.md`).

This puts `Combined/TodayEpbs` and the feature of `Optimistic/Rule` together, as today's ePBS nodes
run them. The walk, the vote and the payload committee are those of ePBS. The locks, the early
confirmations and what is claimed of them are those of the feature, on places.

**What a node confirms early** in slot `s`, from the votes of this slot:
* the block of the slot, with its payload still open. These votes say nothing about its payload;
* the block before, with or without its payload. The votes of slot `s` settle this. So users can see
  a payload 2 delays into the next slot, and not only at its count, 4 delays later.

**A new lock stays where it is written** (`fresh`), and moves when the node next stores its locks.
So a lock on a place that the limits do not let a head cross now can bind there when they do later.
This is the rule of ePBS Goldilocks. In Goldilocks a new lock moves at once.

One rule is about ePBS and the feature together: a vote that counts at an early confirmation fits
its slot too (`Runs.fits`). -/

namespace Consensus.Layers.TodayEpbsQuick

open Chain Epbs Finality Framed TodayEpbs

variable {V B : Type} [PartialOrder B] [OrderBot B] {onPayload : B → Prop}

/-- What a node does with proposals, for a run `r` with the mail `P`. -/
noncomputable abbrev votes (slot rank : B → Nat) (Φ : V → Nat → Limits (Place onPayload))
    (r : Run V (Place onPayload)) (P : Mail V B) :
    Ballot V (Place onPayload) :=
  ballot slot rank (ready r P) Φ P.lone (r.view (taking P.lone))

/-- New locks last as long as today's, and do not move when they are written. -/
noncomputable abbrev fresh (k c : Nat) : Fresh B := .fast k c (moved := false)

/-- **The protocol**: that of `Combined/TodayEpbs` with the early confirmations `q`. An optimistic
lock expires like any fast lock. -/
noncomputable def protocol (slot rank : B → Nat) (k c : Nat) (committee : Nat → Set V)
    (Φ : V → Nat → Limits (Place onPayload)) (r : Run V (Place onPayload))
    (P : Mail V B) (q : Quick V (Place onPayload)) :
    Parts V (Place onPayload) :=
  (count slot rank (ready r P) Φ (domain r)).withQuick
    (Today.locks (fun _ A => A.ncard) committee k c) Φ (fresh k c) q (votes slot rank Φ r P)

/-- **A run of the level.** -/
structure Runs (k c : Nat) (committee : Nat → Set V) (slot rank : B → Nat)
    (r : Run V (Place onPayload)) (P : Mail V B)
    (f : Record V (Place onPayload))
    (justified : Place onPayload → Option (Nat × Place onPayload))
    (K : V → Nat → Known (Place onPayload)) (honest : Set V) (q : Quick V (Place onPayload)) :
    Prop where
  chain : let G := protocol slot rank k c committee (fun v t => (K v t).limits f) r P q
    RunsOf G (q.signs G r) slot rank r P f justified K honest
  quick : let size := fun (_ : Nat) (A : Set V) => A.ncard
    q.Rule (Today.locks size committee k c) (fun v t => (K v t).limits f) (fresh k c) size
      committee (votes slot rank (fun v t => (K v t).limits f) r P) r
  timed : Optimistic.Timed committee
    (protocol slot rank k c committee (fun v t => (K v t).limits f) r P q) q r f justified K honest
  /-- A vote that a node has when it confirms early fits its slot, as in `Placed.fits`. That rule
  does not cover these votes, since the node may fall asleep and lose them. -/
  fits : ∀ v s, ∀ w ∈ q.all v s, ∀ x X, (x, X) ∈ w.votes.all →
    (∃ u t, X ∈ r.has u t) → X.Fits slot s

/-- **What binds a member of the payload committee** of slot `s + 1`: as in `TodayEpbs.memberLocks`,
the locks that a node has right after its count of slot `s` and that last through its slot, moved
with the votes that it uses. Its optimistic locks of slot `s + 1` are among them. -/
noncomputable def memberLocks (k c : Nat) (committee : Nat → Set V)
    (Φ : V → Nat → Limits (Place onPayload)) (b : Ballot V (Place onPayload))
    (r : Run V (Place onPayload)) (q : Quick V (Place onPayload)) :
    V → (slot : Nat) → Look V (Place onPayload) → Set (Place onPayload)
  | _, 0, _ => ∅
  | v, s + 1, S =>
    let Λ := Today.locks (fun _ A => A.ncard) committee k c
    let T := q.counted Λ Φ (fresh k c) b r v s (q.stock Λ Φ (fresh k c) b r v s)
    Lock.block '' {L ∈ (T.voted Λ Φ v (s + 1) S).all | s + 1 ≤ L.last}

/-! ## The claims -/

/-- **What is claimed**, if the others are fewer than half of the committee in every slot: all that
`Optimistic.Claims` says, for places, and that payloads get in. In a good slot what the writers had
must reach the others. For progress the votes of the payload committee must too, and no voter may
get a second block of the slot. -/
def Claims (V B : Type) [PartialOrder B] [OrderBot B] (onPayload : B → Prop) (k c : Nat) : Prop :=
  ∀ (committee : Nat → Set V) (slot rank : B → Nat) (r : Run V (Place onPayload))
    (P : Mail V B) (f : Record V (Place onPayload))
    (justified : Place onPayload → Option (Nat × Place onPayload))
    (K : V → Nat → Known (Place onPayload)) (honest : Set V) (q : Quick V (Place onPayload)),
      let G := protocol slot rank k c committee (fun v t => (K v t).limits f) r P q
      let o := heeding (q.outcome G r) r P
      Runs k c committee slot rank r P f justified K honest q → Today.FewOthers committee r →
        Guarantees f K G r k (frozen := True) (o := o) ∧ PayloadIn G r P (o := o) ∧
          q.Safe o k 0 ∧ q.Live G.size committee o k 0 ∧ q.Survives o k k

/-- **What is claimed of the payload committee**, whose members go by the locks of this level. -/
def MemberClaims (V B : Type) [PartialOrder B] [OrderBot B] (onPayload : B → Prop) (k c : Nat) :
    Prop :=
  ∀ (committee : Nat → Set V) (slot rank : B → Nat) (r : Run V (Place onPayload))
    (P : Mail V B) (f : Record V (Place onPayload))
    (justified : Place onPayload → Option (Nat × Place onPayload))
    (K : V → Nat → Known (Place onPayload)) (honest : Set V) (q : Quick V (Place onPayload))
    (M : Members V B),
      let Φ := fun v t => (K v t).limits f
      let G := protocol slot rank k c committee Φ r P q
      let o := heeding (q.outcome G r) r P
      Runs k c committee slot rank r P f justified K honest q → Today.FewOthers committee r →
        Reports slot rank Φ r P (memberLocks k c committee Φ G.ballot r q) M →
          MembersAgree o r M ∧ TimelyIn G r P M (o := o)

/-- **A payload can be seen early.** There is a run in which every slot is good, and in some slot
`s + 1` all nodes confirm the payload of the block `a` of slot `s` early. No count did so before. -/
def PaidEarly : Prop := ∃ (V B : Type) (_ : Finite V) (_ : PartialOrder B) (_ : OrderBot B)
  (onPayload : B → Prop) (committee : Nat → Set V) (slot rank : B → Nat)
  (r : Run V (Place onPayload)) (P : Mail V B)
  (f : Record V (Place onPayload)) (justified : Place onPayload → Option (Nat × Place onPayload))
  (K : V → Nat → Known (Place onPayload)) (honest : Set V) (q : Quick V (Place onPayload)),
    let G := protocol slot rank 2 2 committee (fun v t => (K v t).limits f) r P q
    let o := heeding (q.outcome G r) r P
    Runs 2 2 committee slot rank r P f justified K honest q ∧ Today.FewOthers committee r ∧
      (∀ s, o.good s) ∧ ∃ s a, slot a = s ∧ ∀ v, q.Shows v (s + 1) ⟨a, .paid⟩ ∧
        ∀ i ≤ s, ¬ r.Confirms G v i ⟨a, .paid⟩

end Consensus.Layers.TodayEpbsQuick
end

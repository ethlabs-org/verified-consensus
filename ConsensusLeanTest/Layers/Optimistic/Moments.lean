module
public import ConsensusLeanTest.Layers.Optimistic.Output

@[expose] public section

/-! # Asking a node at any moment

`Optimistic/Output` says what a node shows at full delays. A user can ask between two full delays
too: after a message came, or right after an early confirmation. Here a time is a *moment*, of any
ordered type `T`. A run says at each moment what the node knows, which votes it has, and how far it
is with its own slot. Its locks and its record at this moment follow from that.

With `T := Nat` and what a run says at full delays, these are the times of `Optimistic/Output`. In
an engine a moment is the state after an event. -/

namespace Consensus.Layers.Optimistic

open Chain Finality Framed

/-- **What nodes are like at the moments `T`.** A moment comes at or after the full delay `time`,
and before the next one. In the first 2 delays of slot `s` votes of slot `s - 1` give the head, and
after that votes of slot `s` (`slotAt`). -/
structure Moments (V B T : Type) where
  /-- The full delays that have passed since the start of slot 0. -/
  time : T → Nat
  /-- What a node knows of finality, and its blocks. -/
  known : V → T → Known B
  /-- The votes that a node has of the slot whose votes give the head. -/
  votes : V → T → Votes V B
  /-- The node has voted in the slot of the moment. -/
  voted : V → T → Prop
  /-- So many times the node has confirmed early in this slot: since its vote, or if it has not
  voted yet, since the slot began. -/
  since : V → T → Nat
  /-- Who is asked. -/
  asked : V → T → Prop

variable {V B T : Type} [PartialOrder B] [OrderBot B]

namespace Moments

variable (M : Moments V B T) (q : Quick V B) (r : Run V B)

/-! ## What follows for a node -/

/-- The votes by which it finds its head. A vote is resolved if the node has its block now, and this
block extends its root. -/
def view (v : V) (m : T) : Look V B where
  all := M.votes v m
  resolved := {x ∈ M.votes v m | x.2 ∈ (M.known v m).chains ∧ (M.known v m).root ≤ x.2}
  time := M.time m

open Classical in
/-- What it has confirmed early so far, in the slot of the moment. -/
noncomputable def writes (v : V) (m : T) : List (Write V B) :=
  let s := M.time m / 4
  if M.voted v m then q v s 1 ++ (q v s 2).take (M.since v m)
  else (q v s 1).take (M.since v m)

open Classical in
/-- **Its locks**, as `Quick.counted` goes through them in slot `s + 1`: with its writes before the
vote, with the vote and the writes after it, and once it has counted slot `s`. -/
noncomputable def stock (Λ : Locks V B) (Φ : V → (time : Nat) → Limits B) (e : Fresh B)
    (b : Ballot V B) (v : V) (m : T) : Stock B :=
  match M.time m / 4 with
  | 0 => ⟨∅, ∅, ∅⟩
  | s + 1 =>
    let S := q.stock Λ Φ e b r v s
    if 4 * s + 6 ≤ M.time m then q.counted Λ Φ e b r v s S
    else if M.voted v m then ((q v (s + 1) 2).take (M.since v m)).foldl (Stock.write e (s + 1))
      (q.after Λ Φ e b r v s S)
    else ((q v (s + 1) 1).take (M.since v m)).foldl (Stock.write e (s + 1)) S

/-- The blocks of its **live** locks: those that last through the slot of the moment. After the
vote of this slot some of them bind no vote any more, but a head still starts from them. -/
def live (Λ : Locks V B) (Φ : V → (time : Nat) → Limits B) (e : Fresh B) (b : Ballot V B)
    (v : V) (m : T) : Set B :=
  Lock.block '' {L ∈ (M.stock q r Λ Φ e b v m).all | M.time m / 4 ≤ L.last}

open Classical in
/-- **Its record.** In the first 2 delays of a slot it is that after the count two slots back, and
each early confirmation since the start of the slot has replaced it as in `Quick.renews`. -/
noncomputable def record (P : Parts V B) (v : V) (m : T) : B :=
  let t := M.time m
  let E := r.record P v (slotAt t) (q.renews r)
  if t % 4 < 2 then (M.writes q v m).foldl (fun E w =>
    if w.block ≤ E ∧ InTree (r.has v (4 * (t / 4) + 2)) w.limits.root E then E else w.block) E
  else E

/-- **The output** for nodes with these heads. All that is shown at a moment of slot `s` comes from
votes of slots up to `s`: a node may just have confirmed early. -/
noncomputable def display (P : Parts V B) (head : V → T → B) : Display V B T where
  record := M.record q r P
  head := head
  root v m := (M.known v m).root
  has v m := (M.known v m).chains
  reads := M.asked
  slot m := slotAt (M.time m)
  next m := M.time m / 4 + 1

/-! ## The rules -/

/-- **What a run says at moments fits what it says at full delays.** -/
structure Fit [Preorder T] (f : Record V B) (justified : B → Option (Nat × B))
    (K : V → Nat → Known B) : Prop where
  order : Monotone M.time
  /-- A node knows at least what it knew at the last full delay, and at most what it knows when it
  counts the slot whose votes give the head. -/
  knows : ∀ v m,
    Between f justified K r v (M.time m) (4 * slotAt (M.time m) + 6) (M.known v m)
  /-- It forgets no block, and its root climbs, also while it sleeps or restarts. -/
  grows : ∀ v m m', m ≤ m' → (M.known v m).chains ⊆ (M.known v m').chains ∧
    (M.known v m).root ≤ (M.known v m').root
  /-- Within a slot it votes once, and takes back no early confirmation. -/
  goes : ∀ v m m', m ≤ m' → M.time m / 4 = M.time m' / 4 → (M.voted v m → M.voted v m') ∧
    ((M.voted v m ↔ M.voted v m') → M.since v m ≤ M.since v m')
  /-- It still has each block that it confirmed early. -/
  wrote : ∀ v m, ∀ w ∈ M.writes q v m, w.block ∈ (M.known v m).chains
  /-- As on paper: who is asked is awake since the start of the slot whose votes give the head, and
  has counted the slot before. -/
  awake : ∀ v m, M.asked v m → let j := slotAt (M.time m)
    v ∈ r.up j (M.time m - 4 * j) ∧ (0 < j → v ∈ r.awake (j - 1))
  /-- It still has the votes that it had at the last full delay. -/
  hears : ∀ v m, M.asked v m → let j := slotAt (M.time m)
    r.seen v j (M.time m - 4 * j) ⊆ M.votes v m
  /-- All votes that it has are votes of the slot, and a voter votes once. -/
  genuine : ∀ v m, M.asked v m → let j := slotAt (M.time m)
    ∀ x X, (x, X) ∈ M.votes v m →
      (x ∈ r.voters j ∨ x ∈ r.others j) ∧ (x ∈ r.voters j → X = r.vote j x)

end Moments

/-- **What a node confirmed early, it shows** from 2 delays into the slot on, as `Quick.AtOnce`
says for full delays. -/
def _root_.Consensus.Layers.Chain.Display.AtOnce (d : Display V B T) (q : Quick V B)
    (o : Outcome V B) (life g : Nat) : Prop :=
  ∀ v s C, o.Settled life g s → q.Shows v s C → ∀ m, s ≤ d.slot m → d.reads v m →
    o.Settled life g (d.slot m) → d.Shows v m C

end Consensus.Layers.Optimistic
end

module
public import ConsensusLeanLayers.Optimistic.Level
public import ConsensusLeanLayers.Optimistic.Nodes

@[expose] public section

/-! # Today's Goldilocks as nodes run it, with optimistic confirmation

What is claimed of a run of `nodes`, the protocol of `Optimistic/Nodes`. The rules of a run are
those of `Combined/TodayCalls`. `Assumed` adds what they leave open and early confirmations need.

Left out: weights. -/

namespace Consensus.Layers.Optimistic

open Chain Finality Framed Node TodayCalls

variable {V B : Type} [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V}
  {x : Text V B} (r : TodayCalls.Run (nodes k c committee x))

/-! ## What nodes confirm early -/

open Classical in
/-- **What node `v` confirms early at call `i` of step `t + 1`**, if anything. The call must be a
vote, or a block that the node takes. The votes and the limits are those after the call. The locks
are those before it, since getting a message changes none. -/
noncomputable def confirmed (v : V) (t i : Nat) : Option (Write V B) :=
  let old := r.within v t i
  let now := r.within v t (i + 1)
  let s := (t + 1) / 4
  let S := now.had s ((t + 1) % 4) (t + 1)
  let checks := ∃ a, (r.step v t)[i]? = some a ∧ a ≠ .restart ∧
    ∀ b, a = .block b → ¬ Refuses x old.known (t / 4) b
  if checks ∧ ((t + 1) % 4 = 1 ∨ (t + 1) % 4 = 2) ∧ now.Joined (t + 1) then
    (pick (fun _ A => A.ncard) committee x.rank old.locks now.limits s S).map (⟨·, S, now.limits⟩)
  else none

open Classical in
/-- How many calls of the first delay of slot `s` node `v` takes until it votes, with the one that
makes it vote. These are all of them, if it does not vote early. -/
noncomputable def untilVote {P : TodayCalls.Parts V B} (r : TodayCalls.Run P) (v : V) (s : Nat) :
    Nat :=
  if h : ∃ i, (r.within v (4 * s) i).voted = s then Nat.find h else (r.step v (4 * s)).length

/-- **The early confirmations of a run**, in the form of `Optimistic/Rule`. A node's own vote comes
back to it as a call after it voted, so what this vote completes comes after the vote too. -/
noncomputable def writes : Quick V B := fun v s d =>
  let first := List.range (r.step v (4 * s)).length
  let n := untilVote r v s
  if d = 1 then (first.take n).filterMap (confirmed r v (4 * s))
  else if d = 2 then (first.drop n).filterMap (confirmed r v (4 * s)) ++
    (List.range (r.step v (4 * s + 1)).length).filterMap (confirmed r v (4 * s + 1))
  else []

/-- **The outcome.** In a good slot what a node had when it confirmed a block early must reach the
others too, as on paper (`Quick.outcome`). -/
noncomputable def outcome : Outcome V B :=
  { r.outcome with good := fun s => r.outcome.good s ∧ (writes r).Arrive r.paper s }

/-! ## What is assumed of a run -/

/-- **What the rules of `TodayCalls` leave open.** `finals u t` are the votes to finalize a block
that `u` signs at time `t`. In `Run.signs` are only the votes to leave a height. `enough` says when
votes are enough for a block, and if nothing is said, it is two thirds of all. -/
structure Assumed {P : TodayCalls.Parts V B} (r : TodayCalls.Run P) (committee : Nat → Set V)
    (finals : V → Nat → Set (Nat × B)) (enough : B → Set V → Prop := twoThirds V B) :
    Prop where
  /-- **Only members of the committee vote.** Today a node drops the vote of anybody else when it
  comes in. -/
  members : ∀ s, r.voters s ∪ r.others s ⊆ committee s
  /-- **No committee is empty.** Without a committee the check would pass for blocks that nobody
  voted for. A single member will do. It can vote for its own block, confirm it on this vote, and
  sign with the new lock, all at the start of the slot (`Quick.signs`). -/
  peopled : ∀ s, 0 < (committee s).ncard
  /-- **A block is directly on its parent.** Today a block names its parent, and all other blocks
  below it are below the parent. -/
  direct : ∀ b ≠ ⊥, (P.text.proposal b).parent ⋖ b
  /-- **Votes have an order**: a voter that has another's vote when it votes comes later. Today
  all calls of all nodes happen one after the other, and a vote is cast before anybody gets it. -/
  order : ∀ s, ∃ place : V → Nat, ∀ v ∈ r.voters s, ∀ u ∈ r.voters s, ∀ X,
    .vote s u X ∈ (r.step v (4 * s)).take (untilVote r v s) → place u < place v
  /-- **An honest validator votes for a block that it has then, and before anybody gets its vote**,
  itself included. This is also asked of one that is no voter of the slot, because it woke up late.
  In slot 0 nobody confirms a block early, so nothing rests on who votes when. -/
  casts : ∀ s, ∀ u ∈ r.honest, ∀ v t X, .vote (s + 1) u X ∈ r.calls v t →
    X ∈ (r.voting u s).known.chains ∧
      ∀ Y, .vote (s + 1) u Y ∉ (r.step u (4 * (s + 1))).take (untilVote r u (s + 1))
  /-- **An honest validator votes to finalize a block only when a chain that it has justified it.**
  This chain lies below a lock that the node holds, or below its root, as in `State.MaySign`. Today
  the node names the pair that its chain has justified last, or one that is still pending there, and
  a pair is pending only once it is justified. It has taken its own block of this time already. -/
  justified : ∀ u ∈ r.honest, ∀ t, ∀ p ∈ finals u t, ∃ i, r.OwnFirst u t i ∧
    let n := r.within u t i
    ∃ b ∈ n.known.chains, ((∃ L ∈ P.keeper.holds n.locks (t / 4), b ≤ L.block) ∨
      b ≤ n.known.root) ∧ Record.Passed enough (P.text.record.leaving b) p
  /-- **Such votes are not forged**, as `Follows.unforged` says of the others: a block brings one
  only after it was signed. -/
  unforged : ∀ v t b, r.own v t = some b ∨ .block b ∈ r.calls v t → ∀ u ∈ r.honest, ∀ p,
    (u, p) ∈ P.text.record.finalizing b → ∃ t' < t, p ∈ finals u t'
  /-- **Genesis brings no votes to finalize a block.** Every node has it from the start, so nobody
  can have signed them before. `Text.Valid.genesis` says this of votes to leave a height only. -/
  genesis : P.text.record.finalizing ⊥ = ∅

/-! ## What is claimed -/

/-- `TodayCalls.Run.FinalStays` with these good slots: finality never leaves the confirmed chain. -/
def FinalStays (k : Nat) : Prop := ∀ m e v s C, (outcome r).Outage k k m e → s + k + 1 ≤ m →
  (outcome r).confirms v s C → ∀ n, (outcome r).GoodFrom e n → ∀ u, ∀ t ≤ 4 * n + 10,
    ∀ b ∈ (r.state u t).known.chains, ∀ p, x.record.final b = some p → OneChain C p.2

/-- **What is claimed**: the same as on paper (`Optimistic.Claims`). -/
def NodeClaims (V B : Type) [PartialOrder B] [OrderBot B] (k c : Nat) : Prop :=
  ∀ (committee : Nat → Set V) (x : Text V B) (r : TodayCalls.Run (nodes k c committee x))
    (finals : V → Nat → Set (Nat × B)),
    2 ≤ k → 2 ≤ c → x.Valid → r.Follows → Assumed r committee finals →
      3 * r.honestᶜ.ncard < 2 * Nat.card V →
        Chain.FewOthers (fun _ A => A.ncard) committee r.others →
          let o := outcome r
          let q := writes r
          o.Safe k 0 ∧ o.Live k 0 ∧ o.Survives k k ∧ FinalStays r k ∧
            q.Safe o k 0 ∧ q.Live (fun _ A => A.ncard) committee o k 0 ∧ q.Survives o k k ∧
              (3 * {v | x.record.Offends v}.ncard < Nat.card V →
                (∀ X : B, ({Y | Y ≤ X} : Set B).Finite) → ∀ v s, o.hasHead v s)

end Consensus.Layers.Optimistic
end

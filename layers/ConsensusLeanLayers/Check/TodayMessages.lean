module
public import ConsensusLeanLayers.Check.TodayWalks
public import ConsensusLeanLayers.Check.TodayWalksClaims
public import ConsensusLeanLayers.Combined.TodayMessages

public section

/-! # Good slots in which dynasties spread give all claims

Not part of the design and not measured. All conditions about steps follow from messages. -/

set_option linter.style.longLine false

namespace Consensus.Layers.TodayMessages
open Chain Finality Framed ValidatorSet TodaySteps TodayWalks

variable {V B : Type} [PartialOrder B] [OrderBot B] {σ τ : Steps V} {high : V → Nat → Nat} {k c : Nat} {committee : Nat → Set V} {rank : B → Nat}
  {sets : B → Set (V → Nat)} {r : Run V B} {f : Record V B} {justified : B → Option (Nat × B)} {K : V → Nat → Known B} {honest : Set V}

/-- The step of a vote is one of the two that the voter knew. -/
theorem taken {Φ : V → Nat → Limits B} (T : Twice σ τ k c committee rank Φ r) {s v} (hv : v ∈ r.up s 5) :
    τ.step v s (4 * s + 5) = σ.step v s (4 * s + 3) ∨ τ.step v s (4 * s + 5) = σ.step v s (4 * s + 5) :=
  have ⟨h1, h2⟩ := T.second s v hv
  (Classical.em _).imp h1 h2

theorem checks_same {Φ : V → Nat → Limits B} (T : Twice σ τ k c committee rank Φ r) (v s) : τ.checks v s = σ.checks v s := by
  unfold Steps.checks; rw [T.same v s _ (by omega)]
theorem counters_same {Φ : V → Nat → Limits B} (T : Twice σ τ k c committee rank Φ r) (s) : τ.counters r s = σ.counters r s := by
  unfold Steps.counters; rw [T.settled]

variable (R : Runs σ τ high k c committee rank sets r f justified K honest)
include R

/-- It is a run of the levels below: a node checks the step by which it voted. -/
theorem steps_run : TodaySteps.Runs τ k c committee rank sets r f justified K honest where
  ranks := R.ranks
  chain := R.chain
  own s v hv := by
    have hs : σ.settled v s := R.walks.settled ▸ hv.2
    rw [checks_same R.walks]
    rcases taken R.walks (R.chain.before s 5 6 (by omega) hv.1) with h | h <;> rw [h] <;> exact ownChecked V σ high R.blocks v s hs _ (by omega) (by omega)
  finality := R.finality
  tied := R.tied
  enough := R.enough

/-- In a good slot nodes are at most one step apart. -/
theorem good_steps {s} (hs : (outcome σ τ high k c committee rank (lim f K) r).good s) : (TodaySteps.outcome τ k c committee rank (lim f K) r.domain r).good s := by
  refine ⟨hs.1, fun v hv w hw => ?_⟩
  rw [checks_same R.walks]
  rw [counters_same R.walks] at hv
  have h := closeByMessages V B σ high r s (R.chain.before s) R.blocks hs.2 v hv w hw
  rcases taken R.walks hw with h1 | h1 <;> rw [h1]
  · exact h _ le_rfl (by omega)
  · exact h _ (by omega) le_rfl

/-- **If somebody counted the slot, the proposer of the next one meets the conditions of `TodayWalks`.** -/
theorem leader_steps {s p Q} (hs : (outcome σ τ high k c committee rank (lim f K) r).good s) (hl : (outcome σ τ high k c committee rank (lim f K) r).onlyLeader s p Q) :
    (TodayWalks.outcome σ τ k c committee rank (lim f K) r).onlyLeader s p Q := by
  obtain ⟨hl, x, hx⟩ := hl
  have up := R.chain.before s
  have hp : p ∈ r.up s 4 := (R.chain.proposes s p Q (hl.1 ▸ rfl)).1
  have hx' : x ∈ σ.counters r s := counters_same R.walks s ▸ hx
  have b := R.blocks
  have sp := hs.2
  -- the proposer's step is one that the node checked
  have q1 : high x (4 * s + 2) ≤ high p (4 * s + 3) := (sp 2 le_rfl (by omega) x (up 2 6 (by omega) hx.1) p (up 3 4 (by omega) hp)).1
  have q2 := b.settled x s hx'.2
  have q3 := b.grows x (4 * s) (4 * s + 2) (by omega)
  have q4 := b.grows p (4 * s + 3) (4 * s + 4) (by omega)
  have q5 := (b.near p s (4 * s + 4)).2
  have q6 : σ.step p s (4 * s + 4) ≤ σ.step x s (4 * s + 5) := (sp 4 (by omega) (by omega) p hp x (up 5 6 (by omega) hx.1)).2
  have q7 := b.later x s (4 * s + 5) (4 * s + 6) (by omega)
  have ahead := (hs.1.2 (σ.step p s (4 * s + 4)) (Or.inl ⟨x, hx, checks_same R.walks x s ▸ ⟨by omega, by omega⟩⟩)).majority
  refine ⟨hl, ?_, fun v hv => oneOfTwo V B σ high r s up sp p hp v hv ?_⟩
  · change τ.size _ s _ < τ.size _ s _ at ahead
    unfold Steps.size at ahead ⊢
    rwa [R.walks.weigh] at ahead
  · -- a voter knows no more than the node does when it counts, and no less than that node did a delay before the freeze
    have a1 : σ.step v s (4 * s + 5) ≤ σ.step x s (4 * s + 6) := (sp 5 (by omega) le_rfl v hv x hx.1).2
    have a2 : high x (4 * s + 2) ≤ high v (4 * s + 3) := (sp 2 le_rfl (by omega) x (up 2 6 (by omega) hx.1) v (up 3 5 (by omega) hv)).1
    have a3 := (b.near v s (4 * s + 3)).2
    omega

omit R in
theorem claimed {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} : Claims V B k c := by
  intro σ τ high sets committee rank r f justified K honest R Φ
  have F := facts (steps_run R)
  have g := fun s hs => good_steps R (s := s) hs
  exact claims_of (steps_run R) { F with
    onTime := fun s hs => F.onTime s (g s hs)
    there := fun s hs => F.there s (g s hs)
    met := fun s C D hs => F.met s C D (g s hs)
    next := fun s C hC => F.next s C (hC.imp (fun h => ⟨g s h.1, h.2⟩) id)
    exact := fun s p Q hs hL hl => exact_vote (steps_run R) R.walks (g s hs) hL (leader_steps R hs hl) }

end Consensus.Layers.TodayMessages
end

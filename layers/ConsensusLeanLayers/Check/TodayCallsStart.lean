module
public import ConsensusLeanLayers.Check.TodayCallsReads
import ConsensusLeanLayers.Check.All
import ConsensusLeanLayers.Check.TodayOutput

public section

/-! # A run that was good from its start

Not part of the design and not measured.

As long as all slots were good since slot 0, nothing depends on who was awake for how long, and any
number of validators may have offended:

* All voters follow every lock, every root, and every block that has enough votes for finality on
  a chain that some node knows (`Today.StartSlot`).
* So they keep voting for what all voted for in one slot, and every node that counts confirms it. -/

namespace Consensus.Layers.Today

open Chain Finality Framed

variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat}
  {committee : Nat → Set V} {rank : B → Nat} {r : Run V B} {f : Record V B}
  {justified : B → Option (Nat × B)} {K : V → Nat → Known B}
  {enough : B → Set V → Prop}

/-- **What holds in slot `s`** if all slots before it were good. -/
structure StartSlot (P : Parts V B) (r : Run V B) (f : Record V B)
    (justified : B → Option (Nat × B)) (enough : B → Set V → Prop) (s : Nat) : Prop where
  /-- All voters voted for every lock that somebody held so far. -/
  locks : ∀ u, ∀ t ≤ s, ∀ X ∈ P.holds r u t, (r.outcome P).AllVoteFor s X
  /-- And for every root. -/
  roots : ∀ v, ∀ t ≤ 4 * s + 6, (r.outcome P).AllVoteFor s (P.root v t)
  /-- And for each block on which enough votes decided. -/
  passed : ∀ v, ∀ t ≤ 4 * s + 6, ∀ b ∈ r.has v t, ∀ p, f.Decided justified enough b p →
    (r.outcome P).AllVoteFor s p.2
  /-- Every node that counts the slot confirms what all voted for. -/
  counts : r.OnTime P.toCount s → ∀ C, (r.outcome P).AllVoteFor s C → ∀ v ∈ r.awake s,
    r.Confirms P v s C
  /-- What all voted for, all vote for in the next slot. -/
  next : r.Good P.toCount s → ∀ C, (r.outcome P).AllVoteFor s C →
    (r.outcome P).AllVoteFor (s + 1) C

variable (hr : BackedRuns k c committee rank r f justified K enough)
include hr

theorem start_all {s : Nat} :
    let P := goldilocks k c committee rank (fun v t => (K v t).limits f) r.domain
    (∀ i < s, r.Good P.toCount i) →
      StartSlot P r f justified enough s := by
  intro P gd
  set Φ := fun v t => (K v t).limits f
  have size := Paper.numbersCount V
  have h : r.Follows P := hr.chain
  have hk := hr.tied.knows
  have hf : ∀ v t, (Φ v t).cross.Finite := fun v t => (hk.finite v t).subset
    fun _ ⟨_, _, hW, hC⟩ => hk.below v t _ (hr.tied.same v t ▸ hW.1) _ hC
  have law : Lawful Φ P r := fromEnough V B f justified K P r enough hr.finality hr.tied
    h.stores (by rintro v _ ⟨L, hL, -⟩; exact hL.elim)
  have hc : r.Counted P := countingWorks V B P r size h
  have hb := (TwoProposers.twoProposalsOk V B).1
  have hdom := (domains V B P r h hk).1
  obtain ⟨q, -⟩ := framedReads V B _ rank Φ r.domain _ twoProposals r size hdom hk hf h law
  have rest : r.Resting P := (holdingWorks V B (byWalkIn (fun _ A => A.ncard) rank Φ r.domain) _
    twoProposals r k h.tree (today_sound (k := k) (c := c) (committee := committee) (Φ := Φ))
      today_lowers).resting
  have lf := lock0 h hc q rest hb gd
  have rf := roots_followed q lf
  have roots : ∀ v, ∀ t ≤ 4 * s + 6, (r.outcome P).AllVoteFor s (P.root v t) :=
    fun v t ht => followed_at h rf (by omega)
  refine ⟨lf, roots, fun v t ht b hb' p hp => ?_, fun on C hC v hv => ?_,
    fun good C hC v hv => ?_⟩
  · obtain ⟨t', h1, w, ⟨h2, X, hX, h3⟩ | h3⟩ := hr.tied.backed v t b hb' p hp
    · exact fun x hx => h3.trans (lf w _ (by omega) X hX x hx)
    · exact fun x hx => h3.trans (roots w t' (by omega) x hx)
  · have one : ∀ {X}, (r.outcome P).AllVoteFor s X → OneChain C X := fun hX => both h hc on hC hX
    exact ⟨in_output h hc q on hC (q.isClear _ _ fun u i hi X hX => one (lf u i (by omega) X hX))
      (one (roots v _ (by omega))) hv,
        fun X hX => one (bind0 h hc q rest hb gd X (.inr (.inr hX)))⟩
  · have one : ∀ {X}, (r.outcome P).AllVoteFor s X → OneChain C X :=
      fun hX => both h hc good.toOnTime hC hX
    exact in_vote h hc q hb good.toOnTime hC (fun u i hi X hX => one (lf u i (by omega) X hX)) hv
      (ready_of h hc good.toOnTime lf rf (h.joined s hv))
        (fun X hX => one (bind0 h hc q rest hb gd X (.inr (.inl ⟨_, hX⟩))))

end Consensus.Layers.Today

namespace Consensus.Layers.TodayCalls

open Chain Finality Framed Node

variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat}
  {committee : Nat → Set V} {x : Text V B} {r : Run (goldilocks k c committee x)}

/-- **What holds in slot `j` for a block `C` that all voted for**, if the slot is on time and all
slots before it were good. -/
structure Seen (r : Run (goldilocks k c committee x)) (j : Nat) (C : B) : Prop where
  /-- Whoever asks a node sees nothing against `C`. -/
  fits : ∀ v t i, Reader r v t i j → Fits r v t i C
  /-- Every node that counts the slot confirms it. -/
  counts : ∀ v ∈ r.outcome.awake j, r.outcome.confirms v j C

/-- **From a good start, nodes see what all voted for**, whatever the number of offenders. -/
theorem start_reads (hk : 2 ≤ k) (hc : 2 ≤ c) {enough : B → Set V → Prop} (hx : x.Valid enough)
    (h : r.Follows) {honest : Nat → Set V} (hq : r.Backed honest enough) {j : Nat}
    (gd : ∀ i < j, r.outcome.good i) :
    (∀ v, ∀ t ≤ 4 * j + 5, ∀ i, r.outcome.AllVoteFor j (r.within v t i).known.root) ∧
      ∀ C, r.outcome.AllVoteFor j C → (r.outcome.onTime j → Seen r j C) ∧
        (r.outcome.good j → r.outcome.AllVoteFor (j + 1) C) := by
  obtain ⟨runs, ref, -⟩ := nodesRun V B k c committee x r _ _ hk hc hx h hq
  have S := Today.start_all runs gd
  refine ⟨fun v t ht i y hy => (grows_count ht).2.trans (S.roots v _ le_rfl y hy), fun C hC =>
    ⟨fun on => ⟨fun v t i R => ?_, fun v hv => (ref.confirms ..).2
      (S.counts on C hC v ((awake_eq j).ge hv))⟩, fun good => S.next good C hC⟩⟩
  have cn : r.paper.Counted (Pp k c committee x r) :=
    countingWorks V B _ r.paper (Paper.numbersCount V) runs.chain
  have one : ∀ {X}, r.outcome.AllVoteFor j X → OneChain C X := fun hX =>
    both runs.chain cn on hC hX
  exact fits_from hk hc hx h R.slot.1 R.slot.2 (fun u s hs X hX => one (S.locks u s hs X hX))
    (fun t ht => one (S.roots v t ht)) fun t ht b hb p hp => one (S.passed v t ht b hb p hp)

end Consensus.Layers.TodayCalls
end

module
public import ConsensusLeanTest.Refinement.Simplest
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Fintype.Prod

@[expose] public section

/-! # Weighted votes are votes of seats

An experiment, not used by any other module. If all nodes give a validator the same weight in a
slot, a weighted run is a run of the simplest level whose voters are seats: a validator of weight
`w` holds `w` of them. So that level needs no weights. The weights may differ from slot to slot, and
a committee chosen by lottery is the case in which most weights are zero. -/

namespace Consensus.Goldilocks.Test.Seats
open Simplest

variable {V B : Type} [PartialOrder B] {N : Nat}

/-- The seats of the validators in `A`: `w v` for each `v`, out of `N` possible ones. -/
def seats (w : V → Nat) (A : Set V) : Set (V × Fin N) := {p | p.1 ∈ A ∧ p.2 < w p.1}

private theorem card_below {k : Nat} (hk : k ≤ N) :
    (Finset.univ.filter fun i : Fin N => i.val < k).card = k := by
  rw [show (Finset.univ.filter fun i : Fin N => i.val < k) =
    Finset.univ.map (Fin.castLEEmb hk) by
      ext i
      simp only [Finset.mem_filter_univ, Finset.mem_map, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨⟨i, h⟩, rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.isLt⟩]
  simp

/-- A set's weight is its number of seats. -/
theorem seats_card (w : V → Nat) (hw : ∀ v, w v ≤ N) (A : Finset V) :
    (seats (N := N) w (A : Set V)).ncard = ∑ v ∈ A, w v := by
  have h : seats (N := N) w (A : Set V) =
      ((A.sigma fun v => Finset.univ.filter fun i : Fin N => i < w v).map
        (Equiv.sigmaEquivProd V (Fin N)).toEmbedding : Finset (V × Fin N)) := by
    ext ⟨v, i⟩
    simp [seats]
  rw [h, Set.ncard_coe_finset, Finset.card_map, Finset.card_sigma]
  exact Finset.sum_congr rfl fun v _ => card_below (hw v)

/-- A count of votes as a count of the votes of the seats. -/
def seatCount (w : V → Nat) (c : Count V B) : Count (V × Fin N) B :=
  ⟨{p | (p.1.1, p.2) ∈ c.inTime ∧ p.1.2 < w p.1.1}, {p | (p.1.1, p.2) ∈ c.all ∧ p.1.2 < w p.1.1}⟩

omit [PartialOrder B] in
theorem voters_seats (w : V → Nat) (c : Count V B) :
    (seatCount (N := N) w c).voters = seats w c.voters := by
  ext p
  exact ⟨fun ⟨X, h, hp⟩ => ⟨⟨X, h⟩, hp⟩, fun ⟨⟨X, h⟩, hp⟩ => ⟨X, h, hp⟩⟩

theorem supporters_seats (w : V → Nat) (c : Count V B) (C : B) :
    (seatCount (N := N) w c).supporters C = seats w (c.supporters C) := by
  ext p
  constructor
  · rintro ⟨hd, X, ⟨h, hp⟩, hC⟩
    exact ⟨⟨fun ⟨Y, Z, hY, hZ, hne⟩ => hd ⟨Y, Z, ⟨hY, hp⟩, ⟨hZ, hp⟩, hne⟩, X, h, hC⟩, hp⟩
  · rintro ⟨⟨hd, X, h, hC⟩, hp⟩
    exact ⟨fun ⟨Y, Z, hY, hZ, hne⟩ => hd ⟨Y, Z, hY.1, hZ.1, hne⟩, X, ⟨h, hp⟩, hC⟩

/-- A run in which a validator holds `w s v` seats in slot `s`, as a run of the seats. -/
def seatRun (w : Nat → V → Nat) (r : Run V B) : Run (V × Fin N) B where
  honest s := seats (w s) (r.honest s)
  faulty s := seats (w s) (r.faulty s)
  vote s p := r.vote s p.1
  atVote s p := seatCount (w s) (r.atVote s p.1)
  atConfirm s := seatCount (w s) '' r.atConfirm s
  proposal := r.proposal

/-- **The rules of the simplest level by weight**: only the honest majority and the voting rule
mention it. A validator without a seat does not vote. -/
structure WeightedGood (N : Nat) (w : Nat → V → Nat) (r : Run V B) (last : Nat) : Prop where
  /-- There are enough possible seats, so that seats are weights (`seats_card`). -/
  enough : ∀ s v, w s v ≤ N
  tree : ∀ a b c : B, a ≤ c → b ≤ c → a ≤ b ∨ b ≤ a
  honestMajority : ∀ s < last,
    (seats (N := N) (w s) (r.faulty s)).ncard < (seats (N := N) (w s) (r.honest s)).ncard
  members : ∀ s < last, ∀ c, r.Counts s c → c.voters ⊆ r.honest s ∪ r.faulty s
  oneVote : ∀ s < last, ∀ c, r.Counts s c → ∀ v ∈ r.honest s, ∀ X, (v, X) ∈ c.all → X = r.vote s v
  arrives : ∀ s < last, ∀ c, r.Counts s c → ∀ v ∈ r.honest s, (v, r.vote s v) ∈ c.inTime
  relayed : ∀ s < last, ∀ c ∈ r.atConfirm s, ∀ v ∈ r.honest (s + 1),
    c.inTime ⊆ (r.atVote s v).inTime ∧ (r.atVote s v).all ⊆ c.all
  heard : ∀ s < last, ∀ c, r.Counts s c → c.inTime ⊆ c.all
  followMajority : ∀ s < last, ∀ C, (∀ p ∈ seats (N := N) (w (s + 1)) (r.honest (s + 1)),
      (seats (N := N) (w s) (r.atVote s p.1).voters).ncard <
        2 * (seats (N := N) (w s) ((r.atVote s p.1).supporters C)).ncard) →
    ∀ p ∈ seats (N := N) (w (s + 1)) (r.honest (s + 1)), C ≤ r.vote (s + 1) p.1
  followProposal : ∀ s < last, ∀ P, r.proposal s = some P → ∀ v ∈ r.honest s, P ≤ r.vote s v

/-- **A weighted run is a run of the simplest level.** -/
theorem seatRun_good {w : Nat → V → Nat} {r : Run V B} {last : Nat}
    (h : WeightedGood N w r last) : (seatRun (N := N) w r).Good last := by
  have back : ∀ s c, (seatRun (N := N) w r).Counts s c → ∃ c', r.Counts s c' ∧
      c = seatCount (w s) c' := by
    rintro s c (⟨c', hc, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact ⟨c', Or.inl hc, rfl⟩
    · exact ⟨_, Or.inr ⟨p.1, hp.1, rfl⟩, rfl⟩
  refine ⟨h.tree, h.honestMajority, fun s hs c hc => ?_, fun s hs c hc p hp X hX => ?_,
    fun s hs c hc p hp => ?_, fun s hs c hc p hp => ?_, fun s hs c hc => ?_,
    fun s hs C hC p hp => ?_, fun s hs P hP p hp => h.followProposal s hs P hP p.1 hp.1⟩
  · obtain ⟨c, hc', rfl⟩ := back s c hc
    rw [voters_seats]
    exact fun p ⟨hv, hp⟩ => (h.members s hs c hc' hv).imp (⟨·, hp⟩) (⟨·, hp⟩)
  · obtain ⟨c, hc', rfl⟩ := back s c hc
    exact h.oneVote s hs c hc' p.1 hp.1 X hX.1
  · obtain ⟨c, hc', rfl⟩ := back s c hc
    exact ⟨h.arrives s hs c hc' p.1 hp.1, hp.2⟩
  · obtain ⟨c, hc, rfl⟩ := hc
    exact ⟨fun _ hx => ⟨(h.relayed s hs c hc p.1 hp.1).1 hx.1, hx.2⟩,
      fun _ hx => ⟨(h.relayed s hs c hc p.1 hp.1).2 hx.1, hx.2⟩⟩
  · obtain ⟨c, hc', rfl⟩ := back s c hc
    exact fun _ hx => ⟨h.heard s hs c hc' hx.1, hx.2⟩
  · refine h.followMajority s hs C (fun q hq => ?_) p hp
    have := hC q hq
    unfold Count.Majority at this
    rwa [show (seatRun (N := N) w r).atVote s q = seatCount (w s) (r.atVote s q.1) from rfl,
      voters_seats, supporters_seats] at this

end Consensus.Goldilocks.Test.Seats
end

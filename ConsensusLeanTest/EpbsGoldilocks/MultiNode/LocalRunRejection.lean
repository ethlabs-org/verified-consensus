module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.Model

public section

/-! # With honest validators only, the node run model cannot represent ePBS builder bids

The engine signs the builder's offer outside the AC interface, but the receiver's AC processes it as
a message. In a `Growing.LocalRun` an honest signer's message comes from its own AC, so no honest
builder's bid can arrive. The theorem assumes that every validator is honest; it says nothing
about a run with a faulty builder. -/

namespace Consensus.EpbsGoldilocks.MultiNode

open Goldilocks

variable {sp : Goldilocks.AC.ACParams}

private theorem tryHead_no_bid (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (y : Fin sp.n) (b : Bid sp.n) (e : AC.Em sp) :
    e ∈ (AC.tryHead sp A Φ t y).2 → e.msg ≠ .bid b := by
  classical
  unfold AC.tryHead
  dsimp only
  split <;> try exact fun h => (List.not_mem_nil h).elim
  split <;> try exact fun h => (List.not_mem_nil h).elim
  split <;> intro he hb
  · exact List.not_mem_nil he
  · rw [List.mem_singleton] at he
    cases he
    cases hb

private theorem step_no_bid (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (y : Fin sp.n) (c : (epbsAC sp).Call) (b : Bid sp.n) (e : AC.Em sp) :
    e ∈ ((epbsAC sp).step y A Φ t c).2 → e.msg ≠ .bid b := by
  classical
  cases c with
  | message m => exact tryHead_no_bid _ _ _ _ _ _
  | block B => exact tryHead_no_bid _ _ _ _ _ _
  | proposal | toFG | restart => exact fun h => (List.not_mem_nil h).elim
  | tick =>
    change e ∈ (AC.tick sp (eraseState A) (eraseFrame Φ) t y).2 → _
    unfold AC.tick
    dsimp only
    split <;> try exact fun h => (List.not_mem_nil h).elim
    split
    · exact tryHead_no_bid _ _ _ _ _ _
    · split <;> try exact fun h => (List.not_mem_nil h).elim
      generalize (if sp.slot t = 0 then eraseState A else
        AC.regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)) = U
      split <;> intro he hb
      · rw [List.mem_singleton] at he
        cases he
        cases hb
      · exact List.not_mem_nil he

/-- No AC handler can have emitted the bid that the run law requires for this receipt. -/
theorem no_bid_call_in_all_honest_localRun
    (tr : RunTrace (epbsAC sp)) (proposer : Nat → Fin sp.n)
    (dg : Digest (List (FG.Att sp.n)) (Header sp.n))
    (sg : Message sp.n → Fin sp.n) (ini : Fin sp.n → State sp.n)
    (h : Growing.LocalRun proposer dg (fun _ => Set.univ) sg tr ini)
    (y : Fin sp.n) (i : Nat) (b : Bid sp.n) : ¬ tr.MsgCallAt y i (.bid b) := by
  intro hc
  obtain ⟨j, -, ℓ, hℓ, e, he, hb⟩ :=
    h.msg_unforgeable y i (.bid b) (Set.mem_univ _) hc (Set.mem_univ _)
  have hs := (h.cutLaw _ _ _ hℓ (Set.mem_univ _)).2.1
  refine step_no_bid (tr.state (sg (.bid b)) j).ac ℓ.frame (tr.time j)
    (sg (.bid b)) ℓ.call b e ?_ hb
  rwa [hs]

end Consensus.EpbsGoldilocks.MultiNode

end

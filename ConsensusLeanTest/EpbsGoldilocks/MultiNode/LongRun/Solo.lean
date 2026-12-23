module
public import ConsensusLeanTest.EpbsGoldilocks.MultiNode.LongRun.Run
public import ConsensusLeanTest.EpbsGoldilocks.RunKit.Solo.Released

@[expose] public section

/-! # The long two-validator run as a solo run

`solo`: the run is one node's ticks, so `RunKit/Solo` applies. The names below are the kit's, at
this run. -/

namespace Consensus.EpbsGoldilocks.MultiNode.LongRun

open Goldilocks Kit Model SoloRun

/-- A duty of times `5` to `14` that validator `0` executes is a basic one; the proposals of
slots `2` and `3` belong to validator `1`. -/
theorem duties_late (t : Nat) (h5 : 5 ≤ t) (h14 : t ≤ 14) : ∀ d ∈ P1.duties t,
    run1.ownKey 0 ∈ run1.sel (P1.role d) →
    d = .tick (t : Int) ∨ d = .receive (t : Int) ∨ d = .release ∨ d = .attest ∨
      d = .retry ∨ ∃ s, d = .offer s := by
  intro d hd hsel
  have key : ∀ (l : List Duty), (∀ d ∈ l, (d = .tick (t : Int) ∨ d = .receive (t : Int) ∨
      d = .release ∨ d = .attest ∨ d = .retry ∨ ∃ s, d = .offer s) ∨ ∃ s, s ≠ 1 ∧ d = .propose s) →
      P1.duties t = l →
      d = .tick (t : Int) ∨ d = .receive (t : Int) ∨ d = .release ∨ d = .attest ∨
        d = .retry ∨ ∃ s, d = .offer s := by
    intro l hl he
    rcases hl d (he ▸ hd) with h | ⟨s, hs, rfl⟩
    · exact h
    · exfalso
      change run1.ownKey 0 ∈ sel1 (.proposer s) at hsel
      simp only [sel1, hs, ↓reduceIte, Finset.mem_singleton] at hsel
      exact absurd hsel (by decide)
  rcases (show t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨
      t = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact key [.tick 5, .receive 5, .release, .attest, .retry] (by simp) rfl
  · exact key [.tick 6, .offer 2, .receive 6, .release, .attest, .retry] (by simp) rfl
  · exact key [.tick 7, .receive 7, .release, .attest, .retry] (by simp) rfl
  · exact key [.tick 8, .propose 2, .receive 8, .release, .attest, .retry] (by simp) rfl
  · exact key [.tick 9, .receive 9, .release, .attest, .retry] (by simp) rfl
  · exact key [.tick 10, .offer 3, .receive 10, .release, .attest, .retry] (by simp) rfl
  · exact key [.tick 11, .receive 11, .release, .attest, .retry] (by simp) rfl
  · exact key [.tick 12, .propose 3, .receive 12, .release, .attest, .retry] (by simp) rfl
  · exact key [.tick 13, .receive 13, .release, .attest, .retry] (by simp) rfl
  · exact key [.tick 14, .offer 4, .receive 14, .release, .attest, .retry] (by simp) rfl

/-- The run is made only of validator `0`'s ticks. -/
noncomputable abbrev solo : SoloRun where
  V := V1
  awake := env1.awake
  run := run1
  valid := run1_valid
  me := 0
  awake_me _ := rfl
  last := 14
  last_ge := by decide
  length := evs_length
  tick i hi := evs_get i (Nat.lt_succ_of_le hi)
  key_me := rfl
  sel_me := fun r hr => by
    cases r with
    | proposer s =>
      by_cases hs : s = 1
      · subst hs; exact Finset.mem_singleton_self _
      · exact absurd rfl (hr s hs)
    | _ => first | exact Finset.mem_singleton_self _ | exact Finset.mem_univ _
  late t h5 hl d hd hsel := duties_late t h5 hl d hd hsel

noncomputable abbrev pub1 : Model.Public := solo.pub1
noncomputable abbrev sp1 : Goldilocks.AC.ACParams := solo.sp1
noncomputable abbrev ac1 : NodeAC sp1.toParams := solo.ac1
noncomputable abbrev Blk := solo.Blk

/-- Genesis. -/
noncomputable abbrev G1 : Blk := solo.G1

/-- The node's key. -/
noncomputable abbrev k0 : Fin pub1.n := solo.k0

/-- The proposed item, its beacon, and the envelope and payload the node releases for it. -/
noncomputable abbrev it1 : Wire.Item pub1.n := solo.it1
noncomputable abbrev B1 : Blk := solo.B1
noncomputable abbrev P4 : Envelope pub1.n := solo.P4
noncomputable abbrev obs1 : SampleObs := solo.obs1
noncomputable abbrev oEnv (P : Envelope pub1.n) : Wire.Object pub1.n := solo.oEnv P

/-- What the proposed item satisfies. -/
abbrev ItemOK (it : Wire.Item pub1.n) : Prop := solo.ItemOK it

/-- The node holds its own envelope `P4`, first received at time `4`, at the cut after the tick
of time `4` and at the final cut; every envelope it holds at the final cut is `P4`, stamped from
time `4`. -/
theorem run1_envelopeReceipts :
    (P4, (4 : Time)) ∈ (Reads.atCut R1 0 5).node.ac.envelopes ∧
    (P4, (4 : Time)) ∈ (Reads.atCut R1 0 R1.2.events.length).node.ac.envelopes ∧
    ∀ P τ, (P, τ) ∈ (Reads.atCut R1 0 R1.2.events.length).node.ac.envelopes → P = P4 ∧ 4 ≤ τ :=
  solo.envelopeReceipts

/-- Every honestly released envelope is the proposed block's, released from time `4`. -/
theorem released_envelope {b : PayloadId} {t : Time} (h : releasedAvail R1 b t) :
    ∃ P : Envelope pub1.n, b = ⟨P.slot, P.root, P.payload⟩ ∧ P.root = B1.root ∧ 4 ≤ t :=
  SoloRun.released_envelope (S := solo) h

theorem v1_cases (v : V1) : v = 0 ∨ v = 1 := by revert v; decide

/-- Validator `1` has no event: its node stays initial. -/
theorem sb_one : ∀ i, run1.stateBefore i 1 = run1.initWorld 1
  | 0 => rfl
  | i + 1 => by
    by_cases hi : i < 15
    · rw [Run.stateBefore_succ run1 (evs_get i hi)]
      simp only [Run.step, ev]
      rw [Function.update_of_ne (by decide)]
      exact sb_one i
    · unfold Run.stateBefore
      rw [List.take_of_length_le (by rw [evs_length]; omega)]
      have := sb_one 15
      unfold Run.stateBefore at this
      rwa [List.take_of_length_le (by rw [evs_length])] at this

end Consensus.EpbsGoldilocks.MultiNode.LongRun

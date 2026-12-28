module
public import ConsensusLeanTest.EpbsGoldilocks.RunKit.Solo.Step4

@[expose] public section

/-! # A solo run: the invariant at every cut

The facts of the tick of time `4` (`inv_event4`) persist through the later ticks (`run_facts`,
`inv_late`): those ticks only vote, tally and attest (`SoloRun.late`). Every cut satisfies the
invariant (`inv_cut`) and every released object is good in the phase after its event
(`released_good`). -/

namespace Consensus.EpbsGoldilocks.SoloRun

open Goldilocks Kit Model

variable {S : SoloRun}

/-- A tick after time `4` keeps the phase-`1` invariant. -/
theorem Inv.tick_late {R : S.Req} {nd : Model.Node S.P} {T : Time}
    (h : S.Inv S.it1 true T (S.Rs R nd.seen) nd.st) {t : Nat} (hT : T ≤ t) (h5 : 5 ≤ t)
    (hl : t ≤ S.last) :
    S.Inv S.it1 true t (S.Rs R (S.run.tick nd S.me t).1.seen) (S.run.tick nd S.me t).1.st ∧
      ∀ o ∈ (S.run.tick nd S.me t).2, S.ObjGood S.it1 true o :=
  h.tick hT (fun _ => ⟨by exact_mod_cast (show 4 ≤ t by omega), by exact_mod_cast hl⟩)
    (fun h => by cases h)
    (fun d hd hsel R L hL => hL.act_basic (fun h => by cases h) (S.late t h5 hl d hd hsel))

/-- The facts the witness uses: the proposal, the envelope and the sample at time `4`, and the
invariant after the ticks of time `4` and `5`. -/
theorem run_facts (S : SoloRun) : ∃ u ≤ (4 : Time), ∃ P : Envelope S.pub1.n,
    (P.slot = 1 ∧ P.root = S.B1.root ∧ P.payload = S.B1.acPayload.bid.digest ∧ P.signer = S.k0) ∧
    S.Inv S.it1 true 4 (S.Rs (S.R4 u) (S.run.stateBefore 5 S.me).seen)
      (S.run.stateBefore 5 S.me).st ∧
    S.Inv S.it1 true 5 (S.Rs (S.R4 u) (S.run.stateBefore 6 S.me).seen)
      (S.run.stateBefore 6 S.me).st ∧
    (show S.P.Object from S.o4) ∈ S.run.releasesAt 4 ∧
    (show S.P.Object from S.oEnv P) ∈ S.run.releasesAt 4 ∧
    (∀ o ∈ S.run.releasesAt 4, S.ObjGood S.it1 true o) ∧
    ∀ o ∈ S.run.releasesAt 5, S.ObjGood S.it1 true o := by
  obtain ⟨u, hu, P, hP, h4, hr1, hr2, hg⟩ := inv_event4 S
  have h5 := h4.tick_late (t := 5) (by decide) le_rfl S.last_ge
  refine ⟨u, hu, P, hP, h4, ?_, hr1, hr2, hg, ?_⟩
  · rw [node_succ 5 S.last_ge]; exact h5.1
  · rw [releasesAt_eq 5 S.last_ge]; exact h5.2

/-- The phase-`1` invariant at the cuts after the ticks from time `5` on. -/
theorem inv_late (S : SoloRun) : ∃ u ≤ (4 : Time), ∀ j, j + 5 ≤ S.last →
    S.Inv S.it1 true ((j + 5 : Nat) : Int) (S.Rs (S.R4 u) (S.run.stateBefore (j + 6) S.me).seen)
      (S.run.stateBefore (j + 6) S.me).st ∧
    ∀ o ∈ S.run.releasesAt (j + 5), S.ObjGood S.it1 true o := by
  obtain ⟨u, hu, -, -, -, h6, -, -, -, g5⟩ := run_facts S
  refine ⟨u, hu, fun j => ?_⟩
  induction j with
  | zero => intro _; exact ⟨h6, g5⟩
  | succ j ih =>
    intro hj
    have h := (ih (by omega)).1
    have := h.tick_late (t := j + 6) (Int.ofNat_le.2 (by omega)) (by omega) (by omega)
    refine ⟨?_, ?_⟩
    · rw [show j + 1 + 6 = (j + 6) + 1 by omega, node_succ (j + 6) (by omega)]
      exact this.1
    · rw [show j + 1 + 5 = j + 6 by omega, releasesAt_eq (j + 6) (by omega)]
      exact this.2

theorem inv_cut (S : SoloRun) : ∀ i ≤ S.last + 1, ∃ ph T R,
    S.Inv S.it1 ph T R (S.run.stateBefore i S.me).st := by
  obtain ⟨u, -, P, -, h4, -⟩ := run_facts S
  obtain ⟨u', -, hl⟩ := inv_late S
  intro i hi
  rcases (show i ≤ 4 ∨ i = 5 ∨ 6 ≤ i by omega) with hi | rfl | hi
  · exact ⟨_, _, _, inv_slot0 i hi⟩
  · exact ⟨_, _, _, h4⟩
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 6 := ⟨i - 6, by omega⟩
    exact ⟨_, _, _, (hl j (by omega)).1⟩

theorem released_good (S : SoloRun) : ∀ i ≤ S.last, ∀ o ∈ S.run.releasesAt i,
    S.ObjGood S.it1 (decide (4 ≤ i)) o := by
  obtain ⟨u, -, P, -, -, -, -, -, hg4, -⟩ := run_facts S
  obtain ⟨u', -, hl⟩ := inv_late S
  intro i hi o ho
  rcases (show i < 4 ∨ i = 4 ∨ 5 ≤ i by omega) with hi4 | rfl | hi5
  · rw [releasesAt_eq i hi] at ho
    have h := inv_slot0 (S := S) i hi4.le
    have hT : (if i = 0 then (0 : Time) else ((i - 1 : Nat) : Int)) ≤ ((i : Nat) : Int) := by
      split
      · exact Int.natCast_nonneg i
      · exact Int.ofNat_le.2 (Nat.sub_le i 1)
    have := (h.tick (t := i) hT (by simp) (fun _ => Or.inl (slot_lt4 i hi4))
      (fun d hd _ R L hL => hL.act_basic (fun _ => Or.inl (slot_lt4 i hi4))
        (duties_basic i (by omega) d hd))).2 o ho
    exact this.mono
  · exact hg4 o ho
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 5 := ⟨i - 5, by omega⟩
    rw [show decide (4 ≤ j + 5) = true from decide_eq_true (by omega)]
    exact (hl j (by omega)).2 o ho

/-- The invariant at the final cut. -/
theorem inv_final (S : SoloRun) : ∃ u ≤ (4 : Time),
    S.Inv S.it1 true S.last (S.Rs (S.R4 u) (S.run.stateBefore (S.last + 1) S.me).seen)
      (S.run.stateBefore (S.last + 1) S.me).st := by
  obtain ⟨u, hu, hl⟩ := inv_late S
  refine ⟨u, hu, ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, S.last = j + 5 := ⟨S.last - 5, by have := S.last_ge; omega⟩
  rw [hj]
  exact (hl j hj.ge).1

/-- The node holds its own envelope `P4`, first received at time `4`, at the cut after the tick
of time `4` and at the final cut; every envelope it holds at the final cut is `P4`, stamped from
time `4`. -/
theorem envelopeReceipts (S : SoloRun) :
    (S.P4, (4 : Time)) ∈ (Reads.atCut S.R S.me 5).node.ac.envelopes ∧
    (S.P4, (4 : Time)) ∈ (Reads.atCut S.R S.me S.R.2.events.length).node.ac.envelopes ∧
    ∀ P τ, (P, τ) ∈ (Reads.atCut S.R S.me S.R.2.events.length).node.ac.envelopes → P = S.P4 ∧
      4 ≤ τ := by
  obtain ⟨u, -, P, -, h5, -⟩ := run_facts S
  obtain ⟨u', -, h15⟩ := inv_final S
  have hit := h15.item rfl
  have key : ∀ P τ, (P, τ) ∈ (S.run.stateBefore (S.last + 1) S.me).st.node.ac.envelopes → P = S.P4 ∧
    4 ≤ τ := by
    intro P τ hm
    obtain ⟨-, hb, h4⟩ := h15.env _ hm
    refine ⟨?_, h4⟩
    obtain ⟨s, sl, r, d⟩ := P
    obtain ⟨e0, e1, e2, e3⟩ := hb
    change sl = S.it1.slot at e1
    change r = S.B1.root at e2
    change d = S.it1.header.bid.digest at e3
    change s = S.it1.header.bid.builder at e0
    rw [hit.slot] at e1
    rw [hit.bid] at e3 e0
    subst e0 e1 e2 e3
    rfl
  have e : S.R.2.events.length = S.last + 1 := S.length
  rw [e]
  exact ⟨h5.reqE _ List.mem_cons_self, h15.reqE _ List.mem_cons_self, key⟩

end Consensus.EpbsGoldilocks.SoloRun

end

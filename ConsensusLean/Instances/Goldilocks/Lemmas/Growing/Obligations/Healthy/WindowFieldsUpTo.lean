module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.WindowAnchorsUpTo
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.FinalWindowDefs
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The fields of a final window from honest anchors, under growing faults

`finalWindow_data_of_honest_anchors_at`: on the canonical growing trace, a `FinalWindowDataAt` at
the leader slots of the window, with the readiness and carrier fields as explicit premises. -/

namespace Consensus.Goldilocks.Obligations.Growing
open AsChainShape Simulation

open AC (Payload)

open Blocks Shape

variable {S : Setup} {A : HealthyAssumptions S} {V : Type} [Fintype V] [DecidableEq V]

/-- **`FinalWindowDataAt` from honest anchors** at the slots `start + j`, for the leader slots `j`
of the window. Derived: `slots`, `proposals`, `accepted`, `chain`; `fresh` from `hq`, `bounded` from
`hD`. Explicit: `hready` (`ready`) and `hcarrier` (`carrierProcessed`). Two anchors in neighbouring
slots are on one chain because the earlier one is not in the last slot but one. -/
theorem finalWindow_data_of_honest_anchors_at (Q : FinalQueryAt S A V)
    {proposer : Nat → Fin Q.params.n}
    {dg : Digest (List (FG.Att Q.params.n)) (Payload Q.params.n)} {g a b : Time}
    (hp : Healing.Growing.ResetPremisesUpTo Q.trace Q.keys proposer dg g a b) (start : Nat)
    {O : Set Nat} (hO : ProtocolBlocks.TimelyLeaders O A.finalSlots S.δt)
    (hin : ∀ i ∈ O, i ≤ A.span ∧ i + 1 ≠ A.span) {l : Nat} (hl : l ∈ O) (hlO : ∀ i ∈ O, i ≤ l)
    {P : Nat → AC.Blk Q.params.n (List (FG.Att Q.params.n))}
    (hP : ∀ i ∈ O,
      Healing.Growing.HonestProposalRun Q.trace Q.keys proposer (start + i) (P i))
    (hR : Healing.drainTime Q.params a ≤ Q.params.ts start)
    (hb : Q.params.ts (start + A.span) ≤ b)
    (hq : Q.query < Q.params.toParams.slotTime start)
    (hD : Q.params.toParams.slotTime (start + A.span) ≤ Q.deadline)
    (hready : ∀ i ∈ O, Regimes.Growing.ReadyAt Q.trace Q.keys
      ((Sys (goldilocks S) V).cDur (K S A) Q.run) (P i).proposer
      (Q.params.toParams.slotTime (start + i)))
    (hcarrier : ∀ y, Regimes.Growing.ReadyAt Q.trace Q.keys
      ((Sys (goldilocks S) V).cDur (K S A) Q.run) y Q.deadline →
      ∃ j, Q.trace.BlockCallAt y j (P l) ∧ Q.trace.time j ≤ Q.deadline) :
    ∃ W : FinalWindowDataAt S A V Q, W.start = start ∧ W.leaders = O ∧ W.last = l ∧
      W.block = P := by
  have hsl := fun i hi => honestProposalRun_slot_at (hP i hi)
  have hex : ∀ i, ∃ k, i ∈ O → Q.trace.ProposesAt (proposer (start + i)) k (P i) := by
    intro i
    by_cases hi : i ∈ O
    · exact (proposesAt_of_honestProposalRun_at hp.run (hP i hi)).imp fun _ h _ => h
    · exact ⟨0, fun h => absurd h hi⟩
  choose cut hcut using hex
  have hmem := fun i hi => proposer_mem_of_proposesAt_at hp.run (hP i hi) (hcut i hi)
  have hpr := fun i hi => (hcut i hi).2.1
  have ht := fun i hi => (hcut i hi).2.2.trans (congrArg _ (hsl i hi))
  have hmono := Q.params.toParams.slotTime_strictMono
  have h0 := hO.first
  refine ⟨⟨start, O, hO, hin, l, hl, hlO, P, cut, hsl, fun i hi => (hpr i hi).symm ▸ hcut i hi,
    fun i hi => (hpr i hi).symm ▸
      (accept_of_proposesAt_at hp.run hp.noColl (hmem i hi) (hcut i hi)).1,
    fun i hi => ht i hi ▸ hready i hi, (ht 0 h0).symm ▸ hq, fun i hi => ?_, fun i hi j hj hij => ?_,
    hcarrier⟩, rfl, rfl, rfl, rfl⟩
  · rw [ht i hi]
    exact (hmono.monotone (Nat.add_le_add_left ((hin i hi).1) start)).trans hD
  · rcases hij.eq_or_lt with rfl | hlt
    · exact .refl
    have hjL := (hin j hj).1
    have hi' := (hin i hi).2
    refine anchors_chain_upTo_at hp (hP i hi) (hR.trans ((AC.ts_le_iff _).2 (by omega))) (hP j hj)
      (by omega) (((AC.ts_le_iff _).2 (by omega)).trans hb) fun hadj => ?_
    have h2 : Q.params.ts (start + i + 2 : Nat) ≤ Q.params.ts (start + A.span : Nat) :=
      (AC.ts_le_iff _).2 (by omega)
    have hΔ := Q.params.toParams.hΔ
    refine le_trans ?_ (h2.trans hb)
    simp only [AC.ACParams.ts]
    push_cast
    linarith

end Consensus.Goldilocks.Obligations.Growing

end

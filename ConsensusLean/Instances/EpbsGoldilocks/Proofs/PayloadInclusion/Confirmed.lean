module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Confirmed
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.PayloadInclusion.Main
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Continuation.Regime
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Read
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Genesis
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Adopt
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Main
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The payload of an honest, self-building proposer is confirmed, in every regime

A proposer that is ready at its slot start, honest one delay later, and carries its own bid gets
its payload into the ledger: every ready read from ten delays after the slot start on is at or above
FULL of its block. The voting committees need an honest majority, as the regimes say. The one
further premise is `PayloadCommittee`: more than half of the block's payload committee is ready two
delays into the slot and honest five delays into it. The next proposer may be faulty, and may sign
two blocks. Payments and bids of other builders are not covered. -/

namespace Consensus.EpbsGoldilocks

open Model Correct

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  {rho : Model.Run (epbsFamily ep) E}

/-- **In a sleepy run.** -/
theorem payload_confirmed_sleepy {r : (epbsSystem ep V).Run} (hrun : RunSleepy r) {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B)
    (hready : ReadyRead ep r (r.2.key B.proposer) (4 * r.1.ΔAC * B.slot))
    (hhold : r.2.point.HonestAt (r.2.key B.proposer) (4 * r.1.ΔAC * B.slot + r.1.ΔAC))
    (hown : B.acPayload.bid.builder = B.proposer) (hc : PayloadCommittee r B)
    {y : V} {u : Time} (hu : 4 * r.1.ΔAC * B.slot + 10 * r.1.ΔAC ≤ u) (hy : ReadyRead ep r y u) :
    RunExtends r ⟨B.root, .full⟩ (confirmedRead r y u) :=
  payload_confirmed_from sleepyReadInputs hrun.fromGenesis
    (sleepyRowInputs.service r hrun.clean.1 hrun.clean.2 hrun.sleepy) hB (Proposed.slot_pos hB)
    hready hhold hown hc hu hy

/-- **From the heal point on in a run that hands over within its horizon**, if a leader pattern of
the available output recurs up to the heal point. -/
theorem payload_confirmed_handover [ep.Stock] (ht : 3 * ep.fgSlots ≤ ep.timeout)
    (hv : rho.ExecutionValid) (hnc : ¬ rho.HashCollision) {g T : Time}
    (h : Handover (epbsLeaders ep) (epbsAdvert ep) rho g T) (hT : T ≤ rho.horizon) {X : ℕ+}
    (hheal : healFrom (epbsAdvert ep) rho .available X g ≤ T)
    (hled : LedOn (epbsLeaders ep) (epbsAdvert ep) rho .available X
      (readyFrom (epbsAdvert ep) rho g) (healFrom (epbsAdvert ep) rho .available X g))
    {i : Nat} {B : Beacon (Fintype.card V)} {y : V} {u : Time} :
    let r : (epbsSystem ep V).Run := ⟨E, rho⟩
    Proposed ep r i B → healFrom (epbsAdvert ep) rho .available X g ≤ 4 * E.ΔAC * B.slot →
      ReadyRead ep r (rho.key B.proposer) (4 * E.ΔAC * B.slot) →
      rho.point.HonestAt (rho.key B.proposer) (4 * E.ΔAC * B.slot + E.ΔAC) →
      B.acPayload.bid.builder = B.proposer → PayloadCommittee r B →
      4 * E.ΔAC * B.slot + 10 * E.ΔAC ≤ u → ReadyRead ep r y u →
      RunExtends r ⟨B.root, .full⟩ (confirmedRead r y u) := by
  intro r hB hs hready hhold hown hc hu hy
  have hΔ := E.ΔAC_pos
  obtain ⟨-, C, s, -, hsC, -, -, -, hsh, sleepy, svc⟩ :=
    exists_start (cap := .available) resetHealBudgetSupply ht hv hnc h hT nofun hheal hled
  refine payload_confirmed_from sleepyReadInputs sleepy svc hB ?_ hready hhold hown hc hu hy
  change 4 * E.ΔAC * (C.slot : Int) + 6 * E.ΔAC + 2 ≤ _ at hsh
  have hlt : 4 * E.ΔAC * (C.slot : Int) < 4 * E.ΔAC * B.slot := by linarith
  rw [hsC]
  exact_mod_cast lt_of_mul_lt_mul_left hlt (by linarith : (0 : Int) ≤ 4 * E.ΔAC)

/-- **From the heal point on in a healthy run**, if a leader pattern of the available output recurs
up to the heal point. -/
theorem payload_confirmed_healthy [ep.Stock] (ht : 3 * ep.fgSlots ≤ ep.timeout)
    (hv : rho.ExecutionValid) (hnc : ¬ rho.HashCollision) {g : Time}
    (h : Healthy (epbsLeaders ep) (epbsAdvert ep) rho g) {X : ℕ+}
    (hled : LedOn (epbsLeaders ep) (epbsAdvert ep) rho .available X
      (readyFrom (epbsAdvert ep) rho g) (healFrom (epbsAdvert ep) rho .available X g))
    {i : Nat} {B : Beacon (Fintype.card V)} {y : V} {u : Time} :
    let r : (epbsSystem ep V).Run := ⟨E, rho⟩
    Proposed ep r i B → healFrom (epbsAdvert ep) rho .available X g ≤ 4 * E.ΔAC * B.slot →
      ReadyRead ep r (rho.key B.proposer) (4 * E.ΔAC * B.slot) →
      rho.point.HonestAt (rho.key B.proposer) (4 * E.ΔAC * B.slot + E.ΔAC) →
      B.acPayload.bid.builder = B.proposer → PayloadCommittee r B →
      4 * E.ΔAC * B.slot + 10 * E.ΔAC ≤ u → ReadyRead ep r y u →
      RunExtends r ⟨B.root, .full⟩ (confirmedRead r y u) := by
  intro r hB hs hready
  have hheal : healFrom (epbsAdvert ep) rho .available X g ≤ rho.horizon := hs.trans hready.2.1
  exact payload_confirmed_handover ht hv hnc (handover_of_healthy ht hv h hheal) le_rfl hheal hled
    hB hs hready

end Consensus.EpbsGoldilocks

end

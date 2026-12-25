module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Defs
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.StockStatements
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Continuation
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Continuation.Regime
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Sleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.NonFraming
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Main
import ConsensusLean.Lemmas.Model.Handover
import ConsensusLean.Lemmas.Model.OneRun
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.NormNum

public section

/-! # The payload committee votes for a self-built payload in sleepy, healthy and handed-over runs

`PayloadVoted r B`: the payload comes out with the block `B`, and every ready member of the payload
committee votes YES for it. It holds for each proposer that is ready at its slot start, honest one
delay later, and carries its own bid: in a sleepy run (`payloadVoted_sleepy`), and from the heal
point on in a run that hands over within its horizon (`payloadVoted_handover`) or that is healthy
(`payloadVoted_healthy`). The sleepy and the healthy theorem take the regimes of the certified
statements; `Handover` is the regime of `Milestones/Continuation`.

An honest proposer carries its own bid exactly when it holds no other builder's bid for the slot:
otherwise it takes the first one (`AC.proposal`). So the premise is about the builders as much as
about the proposer.

What is open: the runs with an outage, in and after the window; and a YES majority, since
`PayloadVoted` is about the ready members only and the others may be faulty or not ready. Nothing
here says what the voters of the next slot do with the votes. -/

namespace Consensus.EpbsGoldilocks

open Model Correct

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  {rho : Model.Run (epbsFamily ep) E}

/-- **In a sleepy run.** -/
theorem payloadVoted_sleepy [ep.Stock] (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision)
    (h : Sleepy (epbsLeaders ep) (epbsAdvert ep) rho) {i : Nat} {B : Beacon (Fintype.card V)} :
    let r : (epbsSystem ep V).Run := ⟨E, rho⟩
    Proposed ep r i B → ReadyRead ep r (rho.key B.proposer) (4 * E.ΔAC * B.slot) →
      rho.point.HonestAt (rho.key B.proposer) (4 * E.ΔAC * B.slot + E.ΔAC) →
      B.acPayload.bid.builder = B.proposer → PayloadVoted r B := by
  intro r hB hready hhold hown
  have hsl := (sleepy_iff (F := epbsFamily ep) (K := epbsAdvert ep) epbsLeaders_observes rho).2 h
  have hclean : CleanRun r := ⟨hv, hc⟩
  exact payloadVoted_of_sleepy sleepyRowInputs sleepyReadInputs (runSleepy_of_sleepy hclean hsl)
    hB hready hhold hown

/-- **From the heal point on in a run that hands over within its horizon**, if a leader pattern of
the available output recurs up to the heal point. -/
theorem payloadVoted_handover [ep.Stock] (ht : 3 * ep.fgSlots ≤ ep.timeout)
    (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision) {g T : Time}
    (h : Handover (epbsLeaders ep) (epbsAdvert ep) rho g T) (hT : T ≤ rho.horizon) {X : ℕ+}
    (hheal : healFrom (epbsAdvert ep) rho .available X g ≤ T)
    (hled : LedOn (epbsLeaders ep) (epbsAdvert ep) rho .available X
      (readyFrom (epbsAdvert ep) rho g) (healFrom (epbsAdvert ep) rho .available X g))
    {i : Nat} {B : Beacon (Fintype.card V)} :
    let r : (epbsSystem ep V).Run := ⟨E, rho⟩
    Proposed ep r i B → healFrom (epbsAdvert ep) rho .available X g ≤ 4 * E.ΔAC * B.slot →
      ReadyRead ep r (rho.key B.proposer) (4 * E.ΔAC * B.slot) →
      rho.point.HonestAt (rho.key B.proposer) (4 * E.ΔAC * B.slot + E.ΔAC) →
      B.acPayload.bid.builder = B.proposer → PayloadVoted r B := by
  intro r hB hs hready hhold hown
  have hΔ := E.ΔAC_pos
  obtain ⟨-, C, s, -, hsC, -, -, -, hsh, sleepy, svc⟩ :=
    exists_start (cap := .available) resetHealBudgetSupply ht hv hc h hT nofun hheal hled
  refine payloadVoted_from sleepyReadInputs sleepy svc hB ?_ hready hhold hown
  change 4 * E.ΔAC * (C.slot : Int) + 6 * E.ΔAC + 2 ≤ _ at hsh
  have hlt : 4 * E.ΔAC * (C.slot : Int) < 4 * E.ΔAC * B.slot := by linarith
  rw [hsC]
  exact_mod_cast lt_of_mul_lt_mul_left hlt (by linarith : (0 : Int) ≤ 4 * E.ΔAC)

/-- What honest nodes see convicts only validators that are faulty by the horizon. -/
private theorem convictedBelow_of_faults (hv : rho.ExecutionValid) {α : ℚ}
    (hf : (rho.point.faultCount rho.horizon : ℚ) < α * Fintype.card V) : ConvictedBelow α rho := by
  classical
  intro u v i j hi hj _ _
  refine lt_of_le_of_lt ?_ hf
  refine Nat.cast_le.mpr (Finset.card_le_card fun x hx => ?_)
  obtain ⟨o, ho, o', ho', hs, hs', hcf⟩ := (by
    unfold Consensus.convicted at hx
    exact (Finset.mem_filter.mp hx).2 : rho.Slashable _ x)
  by_contra hH
  have released {w} (hw : w ∈ rho.ViewIdx u i ∪ rho.ViewIdx v j) (hsw : rho.signerOf w = some x) :
      ∃ k, w ∈ rho.releasesAt k := by
    have aux {y : V} {n : Nat} (hn : n ≤ rho.events.length) (hw : w ∈ rho.ViewIdx y n) :
        ∃ k, w ∈ rho.releasesAt k := by
      obtain ⟨k, -, -, -, hk⟩ := rho.signed_seen_released hv hn hw (fun hf => hH
        (rho.faultyAt_mono (((sysOf_laws epbsSchema (epbsFamily ep) V).trace ⟨E, rho⟩
          hv).cutTime_le_horizon n hn) hf)) hsw
      exact ⟨k, hk⟩
    exact hw.elim (aux hi) (aux hj)
  obtain ⟨k, hk⟩ := released ho hs
  obtain ⟨m, hm⟩ := released ho' hs'
  exact releases_not_conflict rho hv hk hm hcf

/-- **From the heal point on in a healthy run**, if a leader pattern of the available output recurs
up to the heal point. -/
theorem payloadVoted_healthy [ep.Stock] (ht : 3 * ep.fgSlots ≤ ep.timeout)
    (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision) {g : Time}
    (h : Healthy (epbsLeaders ep) (epbsAdvert ep) rho g) {X : ℕ+}
    (hled : LedOn (epbsLeaders ep) (epbsAdvert ep) rho .available X
      (readyFrom (epbsAdvert ep) rho g) (healFrom (epbsAdvert ep) rho .available X g))
    {i : Nat} {B : Beacon (Fintype.card V)} :
    let r : (epbsSystem ep V).Run := ⟨E, rho⟩
    Proposed ep r i B → healFrom (epbsAdvert ep) rho .available X g ≤ 4 * E.ΔAC * B.slot →
      ReadyRead ep r (rho.key B.proposer) (4 * E.ΔAC * B.slot) →
      rho.point.HonestAt (rho.key B.proposer) (4 * E.ΔAC * B.slot + E.ΔAC) →
      B.acPayload.bid.builder = B.proposer → PayloadVoted r B := by
  intro r hB hs hready hhold hown
  have hΔ := E.ΔAC_pos
  have hheal : healFrom (epbsAdvert ep) rho .available X g ≤ rho.horizon := hs.trans hready.2.1
  have hr : readyFrom (epbsAdvert ep) rho g ≤ rho.horizon := by
    refine le_trans ?_ hheal
    have hk := resetCoeff_fits ep X .available ht
    have hc : (20 : Time) ≤ ((epbsContract ep).params.heal .available X : Time) := by
      exact_mod_cast (by omega : 20 ≤ (epbsContract ep).params.heal .available X)
    have hm := mul_le_mul_of_nonneg_right hc hΔ.le
    have h1 : (1 : Time) ≤ E.ΔAC := hΔ
    change max g 0 + 19 * E.ΔAC + 1 ≤
      max g 0 + ((epbsContract ep).params.heal .available X : Time) * E.ΔAC
    linarith
  exact payloadVoted_handover ht hv hc (Handover.of_healthy h hr
    (by change (1 / 3 : ℚ) ≤ 1 - 1 / 2; norm_num) (by change (1 / 2 : ℚ) ≤ 1 - 1 / 2; norm_num)
    (by change (1 / 2 : ℚ) ≤ 1 / 2; norm_num) (convictedBelow_of_faults hv h.2.1.1)) le_rfl hheal
    hled hB hs hready hhold hown

end Consensus.EpbsGoldilocks

end

module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.PayloadInclusion.Main
public import ConsensusLean.Lemmas.Model.Canonical.Inject
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Bids
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Trace
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ReadSource
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Lemmas.Blocks.Facts
import ConsensusLean.Lemmas.Model.Adequate
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.NormNum

public section

/-! # A healthy run in which nobody bids

An example that the premises of `submitted_confirmed_healthy`, and so those of
`payload_confirmed_healthy`, hold together (`healthy_payload_confirmed`), and those of
`submitted_finalized_healthy` (`healthy_payload_finalized`). **It is not the normal
case**: with the default parameters every validator bids, and an honest proposer takes the first
bid of another builder that it holds.

* The bid value is 1 and the collateral is 0, so nobody bids (`released_bid_afforded`) and every
  proposer builds its own payload (`own_bid`). The other parameters are ordinary: lock window 2, two
  slots of finality delay, timeout 6, the stock quorum rule.
* Four honest validators, awake throughout, propose in turn, and all four sit in every committee.
* `Δ` is 2 and every message takes 1. The run is healthy from time 0 (`healthy`).
* A transaction is submitted at time 0. Slot 92 starts after the heal point, 367 delays. Its
  payload is confirmed ten delays later and finalized 29 delays later.
* Every slot is a good slot for a payload, so the run meets the premises of `EpbsPayloadLive` too
  (`healthy_payload_live`).

The block's own `input` lists the transaction too, so the run does not tell the two routes to the
ledger apart. -/

namespace Consensus.EpbsGoldilocks.PayloadHealthy
open Model Blocks

/-- Everybody sits in every committee, and nobody can afford to bid. -/
def par : EpbsParams where
  k := 2
  two_le_k := le_rfl
  c := 2
  two_le_c := le_rfl
  fgSlots := 2
  two_le_fgSlots := le_rfl
  timeout := 6
  genesisRoot := 0
  headSeats := 4
  ptcSeats := 4
  headSeats_pos := by decide
  ptcSeats_pos := by decide
  collateral _ := 0

instance : par.Stock := ⟨fun _ => rfl⟩

def env : Env (Fin 4) := ⟨2, by decide, fun _ _ => true⟩

/-- The validators propose in turn. -/
def sel : Role → Finset (Fin 4)
  | .proposer s => {Fin.ofNat 4 s}
  | _ => Finset.univ

/-- Transaction `7` is submitted to validator `0` at time 0. -/
def submit (v : Fin 4) (t : Time) : List Tx := if v = 0 ∧ t = 0 then [7] else []

/-- The data of the run. It ends at the first time that `EpbsPayloadLive` covers for the finalized
ledger at gaps 1: 34 delays after the heal point. -/
noncomputable def base : Model.Run (epbsFamily par) env :=
  Model.Run.mk (F := epbsFamily par) (E := env) (fun _ => ∅) (fun _ _ _ => le_rfl) 802
    [] (Equiv.refl (Fin 4)) sel submit (eagerRelay env (fun _ => ∅) submit)
    (Classical.choose (Countable.exists_injective_nat (Wire.Item 4)))

/-- The run: every message takes one time unit. -/
noncomputable def run : Model.Run (epbsFamily par) env := base.injectRun (fun _ => 1) fun _ _ => []

theorem faulty (t : Time) : run.faultyAt t = ∅ := by
  rw [run, Run.withEvents_faultyAt]; rfl

theorem honest (v : Fin 4) (t : Time) : run.point.HonestAt v t := by
  change v ∉ run.faultyAt t
  rw [faulty]; exact Finset.notMem_empty _

theorem horizon : run.horizon = 802 := Run.withEvents_horizon _ _

theorem run_sel : run.sel = sel := Run.withEvents_sel _ _

theorem valid : run.ExecutionValid := by
  refine base.injectEvents_valid _ _ ?_ ?_ (fun _ => by decide)
    (fun _ _ _ h => absurd h List.not_mem_nil) fun _ _ _ h => absurd h List.not_mem_nil
  · change (0 : Int) ≤ 802; decide
  · intro r
    cases r <;> rfl

theorem clean : ¬ run.HashCollision :=
  Run.not_hashCollision_of_injective (Run.injectiveHash_iff.2 (by
    simp only [run, Run.injectRun, Run.withEvents_eq]
    exact Classical.choose_spec (Countable.exists_injective_nat (Wire.Item 4))))

theorem sync : run.log.PSync run.point 0 :=
  base.injectEvents_psync _ _ (fun _ _ _ h => absurd h List.not_mem_nil)
    (by change (0 : Int) ≤ 802; decide) (by decide) (fun _ => by decide)
    (eagerRelay_txs _ (by rw [Run.injectRun, Run.withEvents_eq]; rfl))

theorem healthy : Healthy (epbsLeaders par) (epbsAdvert par) run 0 := by
  refine ⟨sync, ⟨?_, fun _ _ _ _ _ => rfl⟩, ?_, fun t _ _ hK => ?_⟩
  · change ((run.faultyAt run.horizon).card : ℚ) < 1 / 3 * Fintype.card (Fin 4)
    rw [faulty]; norm_num
  · unfold CommLog.SlowWithin
    rw [show run.point.horizon = base.horizon from horizon]
    exact base.injectEvents_arrives (fun _ => 1) (fun _ _ => [])
      (fun _ _ _ h => absurd h List.not_mem_nil) (by change (0 : Int) ≤ 802; decide)
      (by decide) (fun _ => by decide) _
  · change ((run.faultyAt run.horizon ∩ committee (epbsLeaders par) run t).card : ℚ) < _
    rw [faulty, Finset.empty_inter, Finset.card_empty, Nat.cast_zero]
    exact mul_pos (by change (0 : ℚ) < 1 / 2; norm_num) (by exact_mod_cast hK.card_pos)

theorem led (cap : Capability) (a b : Time) :
    LedOn (epbsLeaders par) (epbsAdvert par) run cap (1 : ℕ+) a b :=
  patternRecurrence_of_all fun s j _ => by
    unfold HonestReadyIn
    change (run.sel (.proposer (s + j))).Nonempty ∧ ∀ k ∈ run.sel (.proposer (s + j)), _
    rw [run_sel]
    exact ⟨Finset.singleton_nonempty _, fun k _ =>
      ⟨⟨honest _ _, fun _ _ _ => rfl⟩, honest _ _⟩⟩

/-- **Nobody bids, so a proposer takes its own bid.** -/
theorem own_bid {i : Nat} {B : Beacon 4}
    (hB : Proposed par (⟨env, run⟩ : (epbsSystem par (Fin 4)).Run) i B) :
    B.acPayload.bid.builder = B.proposer := by
  let r : (epbsSystem par (Fin 4)).Run := ⟨env, run⟩
  by_contra hne
  have hv : (epbsSystem par (Fin 4)).Valid r := valid
  have hBt := proposal_held_after hv clean ⟨hB, honest _ _⟩ (proposed_slot_pos hB)
  have hi : i + 1 ≤ run.events.length := (List.getElem?_eq_some_iff.1 hB.1).1
  have hn : 0 < (pubOf env).n := by decide
  rcases FGProjection.Calls.prov_iff.1
    ((FGProjection.Calls.treeFrom_stateBefore run (hn' := hn) (i + 1) _).prov hBt) with
    h | ⟨o, ho, -, -, -, -, -, hbid⟩
  · exact (proposed_slot_pos hB).ne' (congrArg Goldilocks.Block.slot h)
  obtain ⟨j, -, t, hs, hr⟩ := run.signed_seen_released valid hi
    (part_in_view run ho (hbid hne)) (honest _ _) rfl
  obtain ⟨k, hk⟩ := released_bid_afforded run ⟨j, hs, hr⟩ rfl
  exact absurd hk (by change ¬ (1 ≤ 0); decide)

theorem ready (v : Fin 4) {t : Time} (h0 : 0 ≤ t) (h : t ≤ 802) :
    ReadyRead par (⟨env, run⟩ : (epbsSystem par (Fin 4)).Run) v t :=
  ⟨h0, horizon ▸ h, honest v t, fun _ _ _ => rfl⟩

/-- Slot 92 has a block that carries its proposer's own bid. -/
private theorem slot_92 : ∃ i B, Proposed par (⟨env, run⟩ : (epbsSystem par (Fin 4)).Run) i B ∧
    4 * env.ΔAC * B.slot = 736 := by
  let r : (epbsSystem par (Fin 4)).Run := ⟨env, run⟩
  have hv : (epbsSystem par (Fin 4)).Valid r := valid
  have h736 : 4 * r.1.ΔAC * ((92 : Nat) : Time) = 736 := by decide
  obtain ⟨i, B, hB, -, hs, -⟩ := ready_proposer_proposes (r := r) (s := 92) (k := 0) hv
    (by decide) (by change (0 : Fin 4) ∈ run.sel _; rw [run_sel]; exact Finset.mem_singleton_self _)
    (by rw [h736]; exact ready _ (by decide) (by decide))
  exact ⟨i, B, hB, by change 4 * r.1.ΔAC * B.slot = 736; rw [hs]; exact h736⟩

private theorem submitted : run.point.SubmittedToSome 7 0 := by
  refine ⟨0, 0, le_rfl, le_rfl, honest _ _, rfl, ?_⟩
  rw [show run.point.submit = submit from congrArg EnvPoint.submit (Run.withEvents_point _ _)]
  exact List.mem_singleton_self _

private theorem committee_ok (s : Nat) :
    PayloadCommittee (⟨env, run⟩ : (epbsSystem par (Fin 4)).Run) s := by
  classical
  have hsel : run.sel (.ptc s) = Finset.univ := by rw [run_sel]; rfl
  change (run.sel (.ptc s)).card < 2 * ((run.sel (.ptc s)).filter _).card
  rw [hsel, Finset.filter_true_of_mem fun k _ => ⟨⟨honest _ _, fun _ _ _ => rfl⟩, honest _ _⟩]
  decide

/-- **The transaction is in every confirmed ledger** ten delays after the start of slot 92. -/
theorem healthy_payload_confirmed (y : Fin 4) :
    PayloadLists (⟨env, run⟩ : (epbsSystem par (Fin 4)).Run) .confirmed y 756 7 := by
  obtain ⟨i, B, hB, ht⟩ := slot_92
  exact submitted_confirmed_healthy (rho := run) (g := 0) (s := 0) (by decide) valid clean healthy
    (led _ _ _) submitted (by rw [ht]; decide) hB (by rw [ht]; decide)
    (by rw [ht]; exact ready _ (by decide) (by decide)) (honest _ _) (own_bid hB)
    (committee_ok _) (by rw [ht]; decide) (ready y (by decide) (by decide))

/-- **The transaction is in every finalized ledger** 29 delays after the start of slot 92. -/
theorem healthy_payload_finalized (y : Fin 4) :
    PayloadLists (⟨env, run⟩ : (epbsSystem par (Fin 4)).Run) .finalized y 794 7 := by
  obtain ⟨i, B, hB, ht⟩ := slot_92
  exact submitted_finalized_healthy (rho := run) (g := 0) (s := 0) (by decide) valid clean healthy
    (led _ _ _) submitted (by rw [ht]; decide) hB (by rw [ht]; decide)
    (by rw [ht]; exact ready _ (by decide) (by decide)) (honest _ _) (own_bid hB)
    (committee_ok _) (by rw [ht]; decide) (ready y (by decide) (by decide))

/-- **Every slot of the run is good for a payload.** -/
theorem payloadSlots (a b : Time) : PayloadSlotsOn run (1 : ℕ+) a b := by
  intro t ht hb hh
  obtain ⟨s, h1, h2, h3⟩ := led .available a b t ht hb hh
  have hs : (s : Time) * (4 * env.ΔAC) = 4 * env.ΔAC * s := mul_comm _ _
  exact ⟨s, h1.trans_eq hs, hs.ge.trans h2,
    by have := h3 0 List.mem_cons_self; change HonestReadyIn _ _ _ _ _ (_ * (4 * _)) _ at this
       rw [← hs]; exact this,
    fun _ _ hB _ => own_bid hB, committee_ok s⟩

/-- **The premises of `EpbsPayloadLive` hold together**, and its two healthy claims put the
transaction in every confirmed and every finalized ledger by the end of the run. -/
theorem healthy_payload_live (y : Fin 4) :
    PayloadLists (⟨env, run⟩ : (epbsSystem par (Fin 4)).Run) .confirmed y 802 7 ∧
      PayloadLists (⟨env, run⟩ : (epbsSystem par (Fin 4)).Run) .finalized y 802 7 := by
  have live := (epbs_payload_live par (fun _ => rfl) (Fin 4) env run valid.toStructuralValid
    ).resolve_right (not_or.2 ⟨valid.unforged, clean⟩)
  have hy := (ready y (t := 802) (by decide) le_rfl).2.2
  have hh : (802 : Time) ≤ run.horizon := horizon.ge
  exact ⟨live.healthyConfirmed (by decide) 1 0 healthy (payloadSlots _ _) 7 0 802 submitted
      (by decide) hh y hy,
    live.healthyFinalized (by decide) 1 1 0 healthy (payloadSlots _ _) (led _ _ _) 7 0 802
      submitted (by decide) hh y hy⟩

end Consensus.EpbsGoldilocks.PayloadHealthy

set_option linter.style.longLine false

/-- info: 'Consensus.EpbsGoldilocks.PayloadHealthy.healthy_payload_confirmed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Consensus.EpbsGoldilocks.PayloadHealthy.healthy_payload_confirmed

/-- info: 'Consensus.EpbsGoldilocks.PayloadHealthy.healthy_payload_finalized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Consensus.EpbsGoldilocks.PayloadHealthy.healthy_payload_finalized

/-- info: 'Consensus.EpbsGoldilocks.PayloadHealthy.healthy_payload_live' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Consensus.EpbsGoldilocks.PayloadHealthy.healthy_payload_live

/-- info: 'Consensus.EpbsGoldilocks.epbs_payload_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Consensus.EpbsGoldilocks.epbs_payload_live

end

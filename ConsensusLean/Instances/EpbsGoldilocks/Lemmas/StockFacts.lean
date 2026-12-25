module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.LocalRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.QuorumFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.SignedRows
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGBudget
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGBudgetCount
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadReceipt
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Main
import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.QuorumFacts
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Growing.FG.Safety

public section

/-! # What the stock quorum rule gives on an ePBS run

Each regime bounds the number of faulty validators. Under the stock rule the bound gives the facts
about the quorum rule that the proofs use on the run trace:

* `healthy_quorumFacts`: below a third of faults, all four `QuorumFacts`;
* `sleepy_faultyFail`, `outage_faultyFail`: below a quorum of faults, `FaultyFail`;
* `certsAgree_of_faultCount`: while two quorums share more validators than are faulty,
  `CertsAgree`. -/

namespace Consensus.EpbsGoldilocks
open Goldilocks FGProjection.RunCuts

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- The FG projection of the run trace holds the FG states of the nodes. -/
theorem storesFG_runTrace (r : (epbsSystem ep V).Run) (hn : 0 < (Model.pubOf r.1).n) :
    (runTrace r.2 hn).StoresFG (honestAt r.2) :=
  RunTrace.storesFG_iff.2 fun y i _ _ _ _ => congrArg Prod.fst (projFG_state r.2 hn y i)

private theorem honestAt_compl_ncard (r : (epbsSystem ep V).Run) (t : Time) :
    ((honestAt r.2 t)ᶜ : Set (Fin (Fintype.card V))).ncard = (r.2.point.faultyAt t).card :=
  (congrArg (fun A => Set.ncard Aᶜ) (Set.ext fun _ => mem_honestAt r.2)).trans
    (honestKeys_compl_ncard r t)

private theorem trace_time_nonneg (hc : CleanRun r) (hn : 0 < (Model.pubOf r.1).n) (i : Nat) :
    0 ≤ (runTrace r.2 hn).time i :=
  (fgLocalRun r hn hc.1 hc.2).time_nonneg i

/-- **Two certificates of a run agree** by `b`, while the faulty validators at `b` are fewer than
two quorums share. -/
theorem certsAgree_of_faultCount [ep.Stock] (hc : CleanRun r) (hn : 0 < (Model.pubOf r.1).n)
    {b : Time}
    (hf : (r.2.point.faultyAt b).card < 2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V) :
    CertsAgree (runTrace r.2 hn) (honestAt r.2) b := by
  have hr := fgLocalRun r hn hc.1 hc.2
  have hst := RunTrace.storesFG_iff.1 (storesFG_runTrace r hn)
  have key : ∀ {y z : Fin (Fintype.card V)} {i k : Nat} {t u : Time}, 0 ≤ t → t ≤ b →
      (∀ q < i, (runTrace r.2 hn).time q ≤ t) → y ∈ honestAt r.2 t → 0 ≤ u → u ≤ b →
      (∀ q < k, (runTrace r.2 hn).time q ≤ u) → z ∈ honestAt r.2 u →
      (((runTrace r.2 hn).state y i).fg).CertsAgreeWith ((runTrace r.2 hn).state z k).fg := by
    intro y z i k t u ht htb hi hy hu hub hk hz
    rw [← hst y i t ht hi hy, ← hst z k u hu hk hz]
    refine hr.certsAgreeWith ht hi hy hu hk hz (lt_of_le_of_lt ?_ hf)
    rw [← honestAt_compl_ncard]
    exact Set.ncard_le_ncard (Set.compl_subset_compl.2 (honestAt_antitone r.2 (max_le htb hub)))
  constructor
  · rintro y i X z k W c B d D j x x' S T ⟨t, ht, htb, hi, hy, hX⟩ ⟨u, hu, hub, hk, hz, hW⟩
    exact (key ht htb hi hy hu hub hk hz).final hX hW
  · rintro y i X z k W c B d D j x x' S T ⟨t, ht, htb, hi, hy, hX⟩ ⟨u, hu, hub, hk, hz, hW⟩
    exact (key ht htb hi hy hu hub hk hz).justified hX hW

private theorem faultyFail_of_faultCount [ep.Stock] (hc : CleanRun r) (hn : 0 < (Model.pubOf r.1).n)
    {b : Time}
    (hf : ∀ t, 0 ≤ t → t ≤ b → (r.2.point.faultyAt t).card < (2 * Fintype.card V + 2) / 3) :
    FaultyFail (runTrace r.2 hn) (honestAt r.2) b :=
  faultyFail_of_card (trace_time_nonneg hc hn) fun t h0 ht =>
    lt_of_eq_of_lt (honestAt_compl_ncard r t) (hf t h0 ht)

/-- **Healthy**: fewer than a third of the validators are faulty, so the four facts hold. -/
theorem healthy_quorumFacts [ep.Stock] {g : Time} (hc : CleanRun r)
    (h : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    (hn : 0 < (Model.pubOf r.1).n) :
    QuorumFacts (runTrace r.2 hn) (honestAt r.2) r.2.horizon := by
  have hn' : 0 < Fintype.card V := hn
  have h3 : 3 * (r.2.point.faultyAt r.2.horizon).card < Fintype.card V := by
    have h1 : ((r.2.point.faultyAt r.2.horizon).card : ℚ) < 1 / 3 * Fintype.card V := h.2.1.1
    have h2 : (3 * (r.2.point.faultyAt r.2.horizon).card : ℚ) < Fintype.card V := by linarith
    exact_mod_cast h2
  have hm : ∀ t ≤ r.2.horizon, (r.2.point.faultyAt t).card ≤
      (r.2.point.faultyAt r.2.horizon).card := fun t ht =>
    Finset.card_le_card (r.2.point.faultyAt_mono ht)
  refine ⟨faultyFail_of_faultCount hc hn fun t _ ht => ?_,
    honestPass_stock (trace_time_nonneg hc hn) fun t _ ht => ?_,
    certsAgree_of_faultCount hc hn ?_, sameEntry_stock _ _ _⟩
  · have := hm t ht
    omega
  · have := hm t ht
    have he := honestAt_compl_ncard r t
    change 3 * ((honestAt r.2 t)ᶜ : Set (Fin (Fintype.card V))).ncard ≤ Fintype.card V - 1
    omega
  · omega

/-- **Sleepy**: fewer than half of the validators are faulty, so they are never a quorum. -/
theorem sleepy_faultyFail [ep.Stock] (hc : CleanRun r) {a : Time}
    (hs : ((epbsSystem ep V).pt r).SleepyOn (epbsContract ep).params.θ
      ((epbsSystem ep V).cDur (epbsContract ep) r) ((epbsSystem ep V).aheadDur (epbsContract ep) r)
      a r.2.horizon) (ha : a ≤ r.2.horizon)
    (hn : 0 < (Model.pubOf r.1).n) :
    FaultyFail (runTrace r.2 hn) (honestAt r.2) r.2.horizon := by
  have hh : 2 * (r.2.point.faultyAt r.2.horizon).card < Fintype.card V :=
    FGBudget.sleepy_faultCount_half hs ha
  refine faultyFail_of_faultCount hc hn fun t _ ht => ?_
  have := Finset.card_le_card (r.2.point.faultyAt_mono ht)
  omega

/-- **Outage**: at every time the faulty validators are fewer than a quorum. -/
theorem outage_faultyFail [ep.Stock] {T b₀ b₁ : Time} (hc : CleanRun r) (h : OutagePolicy r T b₀ b₁)
    (hn : 0 < (Model.pubOf r.1).n) :
    FaultyFail (runTrace r.2 hn) (honestAt r.2) r.2.horizon :=
  faultyFail_of_faultCount hc hn fun _ h0 ht => FGBudget.outage_faultCount_lt h h0 ht

end Consensus.EpbsGoldilocks

end

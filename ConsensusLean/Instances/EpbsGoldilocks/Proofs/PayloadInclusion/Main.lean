module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Confirmed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Defs
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Overdue
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.StockStatements
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Continuation
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.PayloadInclusion
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Continuation.Regime
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Finalized
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Sleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Submitted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.NonFraming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Read
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Genesis
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Adopt
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Main
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Continuation.CutRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.AnchorWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Realizable
import ConsensusLean.Lemmas.Model.Handover
import ConsensusLean.Lemmas.Model.OneRun
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

/-! # A self-built payload is voted for, confirmed and finalized

Let a proposer be ready at its slot start, honest one delay later, and carry its own bid.

* `PayloadVoted r B`: the payload comes out with the block `B`, and every ready member of the
  payload committee votes YES for it (`payloadVoted_sleepy`, `payloadVoted_handover`,
  `payloadVoted_healthy`).
* The payload is confirmed: every ready confirmed read from ten delays after the slot start on is
  at or above FULL of `B` (`payload_confirmed_sleepy`, `payload_confirmed_handover`,
  `payload_confirmed_healthy`). This needs one more premise, `PayloadCommittee`: more than half of
  the block's payload committee is ready two delays into the slot and honest five delays into it.
  Without it faulty members can outvote the honest ones, and a voter then chooses EMPTY although
  every honest member holds the payload. The next proposer may be faulty, and may sign two blocks.
* The confirmed ledger of each such reader, from the same time on, lists every transaction of the
  payload (`payload_lists_confirmed`).
* So it lists every transaction that was submitted to an honest, awake validator more than one delay
  before the slot start (`submitted_confirmed_sleepy`, `submitted_confirmed_handover`,
  `submitted_confirmed_healthy`): the proposer's payload is its mempool.
* The finalized ledger lists it from one final latency after the slot start on, in healthy and in
  handed-over runs (`submitted_finalized_healthy`, `submitted_finalized_handover`). A finalized
  block is read without its own payload, so a later final block has to build on that of `B`, and
  every honest proposal after `B` does. **This needs no more slots or proposers after `B` than
  the certified guarantee needs after a submission**: four proposers `fgSlots` apart, within
  `4 (X + 3 fgSlots) + 1` delays, here counted from the slot start of `B`, there from one delay
  after the submission. What it adds is the wait for a block such as `B`.

The step from the submission goes through the payload. In this model a beacon block also carries
transactions in its own `input`, and the proofs of the certified liveness statements use that
shorter route, which needs no payload committee. The route here is the one that would survive if
beacon blocks carried no transactions. How often such a block comes is an open premise: it depends
on the rule that picks proposers and on the bids of other builders.

The sleepy and the healthy theorems take the regimes of the certified statements; `Handover` is the
regime of `Milestones/Continuation`. The healthy and the hand-over theorems hold from the heal point
on. In all three regimes the voting committees need an honest majority and no more.

An honest proposer carries its own bid exactly when it holds no other builder's bid for the slot:
otherwise it takes the first one (`AC.proposal`). With the default parameters every validator bids
for the next slot, so where those bids arrive a self-built payload is the exception. The theorems
for one block are therefore no liveness guarantee.

`epbs_payload_live` turns them into one: it proves `EpbsPayloadLive`
(`Milestones/Statements/PayloadInclusion`), under the premise that slots with such a block recur. It
takes the first good slot after the submission. The statement gives the latency next to today's and
says what certifying it would change.

What is open: runs with an outage, in and after the window; bids of other builders; payments; and
the optimistic confirmation, which can come earlier. The test library has two small runs that meet
the premises, one sleepy (`longRun_payload_confirmed`, without a transaction) and one healthy with a
submitted transaction (`healthy_payload_confirmed`, `healthy_payload_finalized`), in which nobody
can afford to bid. The healthy run also meets the recurring premise (`healthy_payload_live`). No run
hands over before its end. -/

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

omit [DecidableEq V] in
/-- The heal point is after the ready point. -/
private theorem readyFrom_le_healFrom (ht : 3 * ep.fgSlots ≤ ep.timeout) (g : Time) (X : ℕ+) :
    readyFrom (epbsAdvert ep) rho g ≤ healFrom (epbsAdvert ep) rho .available X g := by
  have hΔ := E.ΔAC_pos
  have hk := resetCoeff_fits ep X .available ht
  have hc : (20 : Time) ≤ ((epbsContract ep).params.heal .available X : Time) := by
    exact_mod_cast (by omega : 20 ≤ (epbsContract ep).params.heal .available X)
  have hm := mul_le_mul_of_nonneg_right hc hΔ.le
  have h1 : (1 : Time) ≤ E.ΔAC := hΔ
  change max g 0 + 19 * E.ΔAC + 1 ≤
    max g 0 + ((epbsContract ep).params.heal .available X : Time) * E.ΔAC
  linarith

/-- **A healthy run hands over at its horizon**, if the heal point is within it. -/
theorem handover_of_healthy [ep.Stock] (ht : 3 * ep.fgSlots ≤ ep.timeout)
    (hv : rho.ExecutionValid) {g : Time}
    (h : Healthy (epbsLeaders ep) (epbsAdvert ep) rho g) {X : ℕ+}
    (hheal : healFrom (epbsAdvert ep) rho .available X g ≤ rho.horizon) :
    Handover (epbsLeaders ep) (epbsAdvert ep) rho g rho.horizon := by
  exact Handover.of_healthy h ((readyFrom_le_healFrom ht g X).trans hheal)
    (by change (1 / 3 : ℚ) ≤ 1 - 1 / 2; norm_num) (by change (1 / 2 : ℚ) ≤ 1 - 1 / 2; norm_num)
    (by change (1 / 2 : ℚ) ≤ 1 / 2; norm_num) (convictedBelow_of_faults hv h.2.1.1)

/-- **From the heal point on in a healthy run**, if a leader
pattern of the available output recurs up to the heal point. -/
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
  have hheal : healFrom (epbsAdvert ep) rho .available X g ≤ rho.horizon := hs.trans hready.2.1
  exact payloadVoted_handover ht hv hc (handover_of_healthy ht hv h hheal) le_rfl hheal hled hB hs
    hready hhold hown

/-! ### The payload is confirmed -/

/-- **In a sleepy run, the payload is confirmed** ten delays after the slot start. -/
theorem payload_confirmed_sleepy [ep.Stock] (hv : rho.ExecutionValid) (hnc : ¬ rho.HashCollision)
    (h : Sleepy (epbsLeaders ep) (epbsAdvert ep) rho) {i : Nat} {B : Beacon (Fintype.card V)}
    {y : V} {u : Time} :
    let r : (epbsSystem ep V).Run := ⟨E, rho⟩
    Proposed ep r i B → ReadyRead ep r (rho.key B.proposer) (4 * E.ΔAC * B.slot) →
      rho.point.HonestAt (rho.key B.proposer) (4 * E.ΔAC * B.slot + E.ΔAC) →
      B.acPayload.bid.builder = B.proposer → PayloadCommittee r B.slot →
      4 * E.ΔAC * B.slot + 10 * E.ΔAC ≤ u → ReadyRead ep r y u →
      RunExtends r ⟨B.root, .full⟩ (confirmedRead r y u) := by
  intro r hB hready hhold hown hc hu hy
  have hsl := (sleepy_iff (F := epbsFamily ep) (K := epbsAdvert ep) epbsLeaders_observes rho).2 h
  have hrun : RunSleepy r := runSleepy_of_sleepy ⟨hv, hnc⟩ hsl
  exact payload_confirmed_from sleepyReadInputs hrun.fromGenesis
    (sleepyRowInputs.service r hv hnc hsl) hB (proposed_slot_pos hB) hready hhold hown hc hu hy

/-- **The payload is confirmed from the heal point on in a run that hands over within its
horizon**, if a leader pattern of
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
      B.acPayload.bid.builder = B.proposer → PayloadCommittee r B.slot →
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

/-- **The payload is confirmed from the heal point on in a healthy run**, if a leader
pattern of the available output recurs up to the heal point. -/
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
      B.acPayload.bid.builder = B.proposer → PayloadCommittee r B.slot →
      4 * E.ΔAC * B.slot + 10 * E.ΔAC ≤ u → ReadyRead ep r y u →
      RunExtends r ⟨B.root, .full⟩ (confirmedRead r y u) := by
  intro r hB hs hready
  have hheal : healFrom (epbsAdvert ep) rho .available X g ≤ rho.horizon := hs.trans hready.2.1
  exact payload_confirmed_handover ht hv hnc (handover_of_healthy ht hv h hheal) le_rfl hheal hled
    hB hs hready

/-! ### A submitted transaction reaches the ledger through the payload -/

/-- **In a sleepy run, a submitted transaction is in every ready ledger** from ten delays after the
slot start of `B` on, for a self-built `B` whose slot starts more than one delay after the
submission. -/
theorem submitted_confirmed_sleepy [ep.Stock] (hv : rho.ExecutionValid)
    (hnc : ¬ rho.HashCollision) (h : Sleepy (epbsLeaders ep) (epbsAdvert ep) rho) {x : Tx}
    {s : Time} {i : Nat} {B : Beacon (Fintype.card V)} {y : V} {u : Time} :
    let r : (epbsSystem ep V).Run := ⟨E, rho⟩
    rho.point.SubmittedToSome x s → s + E.ΔAC < 4 * E.ΔAC * B.slot → Proposed ep r i B →
      ReadyRead ep r (rho.key B.proposer) (4 * E.ΔAC * B.slot) →
      rho.point.HonestAt (rho.key B.proposer) (4 * E.ΔAC * B.slot + E.ΔAC) →
      B.acPayload.bid.builder = B.proposer → PayloadCommittee r B.slot →
      4 * E.ΔAC * B.slot + 10 * E.ΔAC ≤ u → ReadyRead ep r y u →
      PayloadLists r .confirmed y u x := by
  intro r hx hs hB hready hhold hown hc hu hy
  have hsl := (sleepy_iff (F := epbsFamily ep) (K := epbsAdvert ep) epbsLeaders_observes rho).2 h
  have hclean : CleanRun r := ⟨hv, hnc⟩
  refine submitted_lists_of_full hclean hsl.1 hx ⟨hB, hhold⟩ ?_ hs hready hown hy
    (payload_confirmed_sleepy hv hnc h hB hready hhold hown hc hu hy)
  obtain ⟨-, τ, h0, hτ, -⟩ := hx
  exact (by linarith : (0 : Time) + E.ΔAC ≤ s + E.ΔAC).trans_lt hs

/-- **The same from the heal point on in a run that hands over within its horizon.** The transaction
may be older than the heal point. -/
theorem submitted_confirmed_handover [ep.Stock] (ht : 3 * ep.fgSlots ≤ ep.timeout)
    (hv : rho.ExecutionValid) (hnc : ¬ rho.HashCollision) {g T : Time}
    (h : Handover (epbsLeaders ep) (epbsAdvert ep) rho g T) (hT : T ≤ rho.horizon) {X : ℕ+}
    (hheal : healFrom (epbsAdvert ep) rho .available X g ≤ T)
    (hled : LedOn (epbsLeaders ep) (epbsAdvert ep) rho .available X
      (readyFrom (epbsAdvert ep) rho g) (healFrom (epbsAdvert ep) rho .available X g)) {x : Tx}
    {s : Time} {i : Nat} {B : Beacon (Fintype.card V)} {y : V} {u : Time} :
    let r : (epbsSystem ep V).Run := ⟨E, rho⟩
    rho.point.SubmittedToSome x s → s + E.ΔAC < 4 * E.ΔAC * B.slot → Proposed ep r i B →
      healFrom (epbsAdvert ep) rho .available X g ≤ 4 * E.ΔAC * B.slot →
      ReadyRead ep r (rho.key B.proposer) (4 * E.ΔAC * B.slot) →
      rho.point.HonestAt (rho.key B.proposer) (4 * E.ΔAC * B.slot + E.ΔAC) →
      B.acPayload.bid.builder = B.proposer → PayloadCommittee r B.slot →
      4 * E.ΔAC * B.slot + 10 * E.ΔAC ≤ u → ReadyRead ep r y u →
      PayloadLists r .confirmed y u x := by
  intro r hx hs hB hBg hready hhold hown hc hu hy
  have hclean : CleanRun r := ⟨hv, hnc⟩
  have hsync : ((epbsSystem ep V).log r).PSync r.2.point g :=
    (sysOf_delivers_iff (F := epbsFamily ep) rho _ _).2 h.sync
  refine submitted_lists_of_full hclean hsync hx ⟨hB, hhold⟩ ?_ hs hready hown hy
    (payload_confirmed_handover ht hv hnc h hT hheal hled hB hBg hready hhold hown hc hu hy)
  have hΔ := E.ΔAC_pos
  have h1 := (readyFrom_le_healFrom (rho := rho) ht g X).trans hBg
  change max g 0 + 19 * E.ΔAC + 1 ≤ _ at h1
  change g + E.ΔAC < 4 * E.ΔAC * B.slot
  linarith [le_max_left g 0]

/-- **The same from the heal point on in a healthy run.** -/
theorem submitted_confirmed_healthy [ep.Stock] (ht : 3 * ep.fgSlots ≤ ep.timeout)
    (hv : rho.ExecutionValid) (hnc : ¬ rho.HashCollision) {g : Time}
    (h : Healthy (epbsLeaders ep) (epbsAdvert ep) rho g) {X : ℕ+}
    (hled : LedOn (epbsLeaders ep) (epbsAdvert ep) rho .available X
      (readyFrom (epbsAdvert ep) rho g) (healFrom (epbsAdvert ep) rho .available X g)) {x : Tx}
    {s : Time} {i : Nat} {B : Beacon (Fintype.card V)} {y : V} {u : Time} :
    let r : (epbsSystem ep V).Run := ⟨E, rho⟩
    rho.point.SubmittedToSome x s → s + E.ΔAC < 4 * E.ΔAC * B.slot → Proposed ep r i B →
      healFrom (epbsAdvert ep) rho .available X g ≤ 4 * E.ΔAC * B.slot →
      ReadyRead ep r (rho.key B.proposer) (4 * E.ΔAC * B.slot) →
      rho.point.HonestAt (rho.key B.proposer) (4 * E.ΔAC * B.slot + E.ΔAC) →
      B.acPayload.bid.builder = B.proposer → PayloadCommittee r B.slot →
      4 * E.ΔAC * B.slot + 10 * E.ΔAC ≤ u → ReadyRead ep r y u →
      PayloadLists r .confirmed y u x := by
  intro r hx hs hB hBg hready
  have hheal : healFrom (epbsAdvert ep) rho .available X g ≤ rho.horizon := hBg.trans hready.2.1
  exact submitted_confirmed_handover ht hv hnc (handover_of_healthy ht hv h hheal) le_rfl hheal hled
    hx hs hB hBg hready

/-! ### The payload is finalized -/

omit [DecidableEq V] in
/-- The leader pattern of the final output contains that of the available one. -/
private theorem led_available {g T q : Time} {X : ℕ+}
    (hled : LedOn (epbsLeaders ep) (epbsAdvert ep) rho .final X
      (readyFrom (epbsAdvert ep) rho g) T)
    (hq : healFrom (epbsAdvert ep) rho .available X g ≤ q)
    (hqT : q + delays rho ((epbsAdvert ep).params.latency .final X) ≤ T) (hT : T ≤ rho.horizon) :
    LedOn (epbsLeaders ep) (epbsAdvert ep) rho .available X
      (readyFrom (epbsAdvert ep) rho g) (healFrom (epbsAdvert ep) rho .available X g) := by
  have hΔ := E.ΔAC_pos
  let p : Blocks.Pattern := ⟨[0, ep.fgSlots, 2 * ep.fgSlots, 3 * ep.fgSlots], by simp⟩
  have hlen : (⟨p, X, 1⟩ : Blocks.Recurrence).len = (X : Nat) + 3 * ep.fgSlots := by
    simp only [Blocks.Recurrence.len, Blocks.Pattern.span, p, List.foldr_cons, List.foldr_nil]
    omega
  intro t ht0 hstop hhor
  change t + ((X : Nat) + 0 : Nat) * (4 * E.ΔAC) ≤ healFrom (epbsAdvert ep) rho .available X g
    at hstop
  have hfit : t + ((⟨p, X, 1⟩ : Blocks.Recurrence).len : Time) * (4 * E.ΔAC) ≤ T := by
    rw [hlen]
    change q + (4 * ((X : Nat) + 3 * ep.fgSlots) + 1 : Nat) * E.ΔAC ≤ T at hqT
    have h1 : 0 ≤ (((X : Nat) + 0 : Nat) : Time) * (4 * E.ΔAC) :=
      mul_nonneg (Int.natCast_nonneg _) (by linarith)
    push_cast at hqT ⊢
    linarith
  obtain ⟨s, h1, h2, h3⟩ := hled t ht0 hfit (hfit.trans hT)
  refine ⟨s, h1, h2, fun j hj => ?_⟩
  obtain rfl := List.mem_singleton.1 hj
  exact h3 0 List.mem_cons_self

/-- **The first final anchor after a time `q`**, in a run that hands over at `T`: some ready honest
proposer leads a slot that starts after `q`, and its block `A` is finalized at every ready reader
from one final latency after `q` on. -/
private theorem final_anchor [ep.Stock] (ht : 3 * ep.fgSlots ≤ ep.timeout)
    (hv : rho.ExecutionValid) (hnc : ¬ rho.HashCollision) {g T : Time}
    (h : Handover (epbsLeaders ep) (epbsAdvert ep) rho g T) (hT : T ≤ rho.horizon) {X : ℕ+}
    (hled : LedOn (epbsLeaders ep) (epbsAdvert ep) rho .final X
      (readyFrom (epbsAdvert ep) rho g) T) {q : Time}
    (hq : healFrom (epbsAdvert ep) rho .final X g ≤ q)
    (hqT : q + delays rho ((epbsAdvert ep).params.latency .final X) ≤ T) :
    let r : (epbsSystem ep V).Run := ⟨E, rho⟩
    ∃ i A, HonestProposal r i A ∧ q < 4 * E.ΔAC * A.slot ∧ 4 * E.ΔAC * A.slot + E.ΔAC ≤ T ∧
      ReadyRead ep r (rho.key A.proposer) (4 * E.ΔAC * A.slot) ∧
      ∀ y u, q + delays rho ((epbsAdvert ep).params.latency .final X) ≤ u → ReadyRead ep r y u →
        RunExtends r ⟨A.root, .pending⟩
          ⟨(Reads.atCut r y (((epbsSystem ep V).trace r).endCut u)).node.fg.F.root, .pending⟩ := by
  intro r
  have hΔ := E.ΔAC_pos
  have hv' : (epbsSystem ep V).Valid r := hv
  have hclean : CleanRun r := ⟨hv, hnc⟩
  let r' := cutAt r T
  have hq20 : max g 0 + 19 * E.ΔAC + 1 ≤ q := (readyFrom_le_healFrom (rho := rho) ht g X).trans hq
  have hlat : 0 ≤ delays rho ((epbsAdvert ep).params.latency .final X) :=
    mul_nonneg (Int.natCast_nonneg _) hΔ.le
  have h0 : 0 ≤ T := by linarith [le_max_right g 0]
  have run : RunHealthy r' g := runHealthy_cut hv hnc h h0 hT
  have hled' : LedOn (epbsLeaders ep) (epbsAdvert ep) (rho.upTo T) .final X
      (readyFrom (epbsAdvert ep) rho g) T := by
    have hp : (epbsSystem ep V).prog (epbsProgress ep V) (epbsContract ep) .final X
        ((epbsSystem ep V).ready (epbsContract ep) g r) T r := by
      rw [epbsLeaders_progress]; exact hled
    have hp' : (epbsSystem ep V).prog (epbsProgress ep V) (epbsContract ep) .final X
        ((epbsSystem ep V).ready (epbsContract ep) g r') T r' := by
      unfold System.prog at hp ⊢
      exact (epbsProgress ep V).shrink (p := r.2.point) hT hp
    rw [epbsLeaders_progress] at hp'
    exact hp'
  have window : AnchorWindow r' g X := healthyReadPoint.finalized r' g X ht run (by
    rw [epbsLeaders_progress]; exact hled')
  obtain ⟨-, s, hs0, hqs, hlast, hduty⟩ := anchor_slot (rho.upTo T) (X := X) hled' hq hqT
  obtain ⟨i, A, -, -, hA, hAs, -, -, -, hready, -, hread⟩ :=
    anchorWindow_iff.1 window s hs0 (hq.trans_lt hqs) (hlast.trans hqT) hduty
  subst hAs
  refine ⟨i, A, honestProposal_of_cut hv' hA, hqs, ?_, ⟨hready.1, hready.2.1.trans hT, hready.2.2⟩,
    fun y u hu hy => ?_⟩
  · refine le_trans (add_le_add_left (slotStart_le (E := E) (Nat.le_add_right _ _)) _)
      (hlast.trans hqT)
  let q' := q + delays rho ((epbsAdvert ep).params.latency .final X)
  have hy' : ReadyRead ep r' y q' := by
    have hyq : rho.point.HonestAt y q' := fun hf => hy.2.2.1 (rho.faultyAt_mono hu hf)
    refine ⟨by linarith [le_max_right g 0], hqT, hyq, fun t ht0 htq => ?_⟩
    refine h.healthy.2 y t ?_ (htq.trans hqT) fun hf => hyq (rho.faultyAt_mono htq hf)
    refine le_trans ?_ ht0
    refine le_max_of_le_right ?_
    change max g 0 ≤ q' - 19 * E.ΔAC - 1
    linarith
  obtain ⟨status, hon⟩ := hread q' hlast hqT y hy'
  obtain ⟨C, hC, hCA, hCF⟩ := onChain_held hon
  let j := ((epbsSystem ep V).trace r').endCut q'
  have hj : j ≤ r'.2.events.length := Nat.findGreatest_le _
  have hjr : j ≤ r.2.events.length := hj.trans (cutAt_length_le hv')
  have hjt : r.2.cutTime j ≤ q' :=
    (cutTime_cut hv' hj).symm.le.trans (cutTime_endCut_le (cutAt_valid hv' h0 hT) hy'.1)
  have hcut : HonestCut r y j := ⟨hjr, fun hf =>
    hy.2.2.1 (rho.faultyAt_mono (hjt.trans hu) hf)⟩
  have hcutu : HonestCut r y (((epbsSystem ep V).trace r).endCut u) := ⟨Nat.findGreatest_le _,
    fun hf => hy.2.2.1 (rho.faultyAt_mono (cutTime_endCut_le hv' hy.1) hf)⟩
  rw [atCut_cut hv' hj] at hC hCF
  have hsub : (Reads.atCut r y j).node.fg.tree ⊆ HonestBlocks r :=
    fun _ h => honestBlocks_of_cut hv' hcut h
  rw [← root_of_erase hCA]
  exact (runExtends_pending_of_anc (honestChildBinds hv' hclean.2) (hsub hC) (hCF.mono hsub)
    .pending).trans (finalized_pending_runExtends hv' hclean.2
      (Nat.le_findGreatest hjr (hjt.trans hu)) hcutu)

/-- **From the heal point on in a run that hands over within its horizon, a submitted transaction is
in every ready finalized ledger** from one final latency after the slot start of `B` on.

`B` is a self-built block as in `submitted_confirmed_handover`. The final latency is
`4 (X + 3 fgSlots) + 1` delays (`epbsAdvert`), the one that the certified guarantee counts from one
delay after the submission. So the route through the payload costs, on top of today's final latency,
the wait for such a block `B`, and nothing after it: the first of the four proposers that finalize
leads a slot after `B`, and its block already builds on the payload. The window must end by the
hand-over. -/
theorem submitted_finalized_handover [ep.Stock] (ht : 3 * ep.fgSlots ≤ ep.timeout)
    (hv : rho.ExecutionValid) (hnc : ¬ rho.HashCollision) {g T : Time}
    (h : Handover (epbsLeaders ep) (epbsAdvert ep) rho g T) (hT : T ≤ rho.horizon) {X : ℕ+}
    (hled : LedOn (epbsLeaders ep) (epbsAdvert ep) rho .final X
      (readyFrom (epbsAdvert ep) rho g) T) {x : Tx} {s : Time} {i : Nat}
    {B : Beacon (Fintype.card V)} {y : V} {u : Time} :
    let r : (epbsSystem ep V).Run := ⟨E, rho⟩
    let done : Time := 4 * E.ΔAC * B.slot + delays rho ((epbsAdvert ep).params.latency .final X)
    rho.point.SubmittedToSome x s → s + E.ΔAC < 4 * E.ΔAC * B.slot → Proposed ep r i B →
      healFrom (epbsAdvert ep) rho .final X g ≤ 4 * E.ΔAC * B.slot →
      ReadyRead ep r (rho.key B.proposer) (4 * E.ΔAC * B.slot) →
      rho.point.HonestAt (rho.key B.proposer) (4 * E.ΔAC * B.slot + E.ΔAC) →
      B.acPayload.bid.builder = B.proposer → PayloadCommittee r B.slot →
      done ≤ T → done ≤ u → ReadyRead ep r y u →
      PayloadLists r .finalized y u x := by
  intro r done hx hs hB hBg hready hhold hown hc hdT hdu hy
  have hclean : CleanRun r := ⟨hv, hnc⟩
  have hΔ := E.ΔAC_pos
  have hsync : ((epbsSystem ep V).log r).PSync r.2.point g :=
    (sysOf_delivers_iff (F := epbsFamily ep) rho _ _).2 h.sync
  have hlat : 9 * E.ΔAC ≤ delays rho ((epbsAdvert ep).params.latency .final X) := by
    have h1 : 9 ≤ 4 * ((X : Nat) + 3 * ep.fgSlots) + 1 := by have := ep.two_le_fgSlots; omega
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hΔ.le
  have hgB : g + E.ΔAC < 4 * E.ΔAC * B.slot := by
    have h1 := (readyFrom_le_healFrom (rho := rho) ht g X).trans hBg
    change max g 0 + 19 * E.ΔAC + 1 ≤ _ at h1
    linarith [le_max_left g 0]
  -- the start before `B`, and the votes for its payload
  obtain ⟨-, C, st, -, hsC, -, -, -, hsh, sleepy, svc⟩ :=
    exists_start (cap := .available) resetHealBudgetSupply ht hv hnc h hT nofun
      (hBg.trans (by linarith)) (led_available hled hBg hdT hT)
  have hst : st.slot < B.slot := by
    change 4 * E.ΔAC * (C.slot : Int) + 6 * E.ΔAC + 2 ≤ _ at hsh
    have hlt : 4 * E.ΔAC * (C.slot : Int) < 4 * E.ΔAC * B.slot :=
      lt_of_lt_of_le (by linarith) (hsh.trans hBg)
    rw [hsC]
    exact_mod_cast lt_of_mul_lt_mul_left hlt (by linarith : (0 : Int) ≤ 4 * E.ΔAC)
  obtain ⟨-, line⟩ := payload_line_from sleepyReadInputs sleepy svc hB hst hready hhold hown hc
    (le_trans (by linarith) (hdT.trans hT))
  -- the first final anchor after `B` builds on the payload
  obtain ⟨j, A, hA, hAB, hAT, hAready, hfin⟩ := final_anchor ht hv hnc h hT hled hBg hdT
  have hslot : B.slot < A.slot := by
    exact_mod_cast lt_of_mul_lt_mul_left hAB (by linarith : (0 : Int) ≤ 4 * E.ΔAC)
  have hBA := line.le_proposal sleepyReadInputs hA hslot hslot hAready (hAT.trans hT)
  obtain ⟨P, hP, hxP⟩ := submitted_mem_payload hclean hsync hx ⟨hB, hhold⟩ hgB hs hready hown
  have hpos := proposed_slot_pos hB
  exact payload_lists_finalized hclean
    (honestProposal_mem_honestBlocks hclean.1 hclean.2 ⟨hB, hhold⟩ hpos) hpos.ne' hy
    (hBA.trans (hfin y u hdu hy)) hP hxP

/-- **In a healthy run a submitted transaction is in every ready finalized ledger** from one final
latency after the slot start of `B` on, for a self-built block `B` from the heal point on
(`submitted_finalized_handover`, with the same count of delays). -/
theorem submitted_finalized_healthy [ep.Stock] (ht : 3 * ep.fgSlots ≤ ep.timeout)
    (hv : rho.ExecutionValid) (hnc : ¬ rho.HashCollision) {g : Time}
    (h : Healthy (epbsLeaders ep) (epbsAdvert ep) rho g) {X : ℕ+}
    (hled : LedOn (epbsLeaders ep) (epbsAdvert ep) rho .final X
      (readyFrom (epbsAdvert ep) rho g) rho.horizon) {x : Tx} {s : Time} {i : Nat}
    {B : Beacon (Fintype.card V)} {y : V} {u : Time} :
    let r : (epbsSystem ep V).Run := ⟨E, rho⟩
    rho.point.SubmittedToSome x s → s + E.ΔAC < 4 * E.ΔAC * B.slot → Proposed ep r i B →
      healFrom (epbsAdvert ep) rho .final X g ≤ 4 * E.ΔAC * B.slot →
      ReadyRead ep r (rho.key B.proposer) (4 * E.ΔAC * B.slot) →
      rho.point.HonestAt (rho.key B.proposer) (4 * E.ΔAC * B.slot + E.ΔAC) →
      B.acPayload.bid.builder = B.proposer → PayloadCommittee r B.slot →
      4 * E.ΔAC * B.slot + delays rho ((epbsAdvert ep).params.latency .final X) ≤ u →
      ReadyRead ep r y u → PayloadLists r .finalized y u x := by
  intro r hx hs hB hBg hready hhold hown hc hu hy
  exact submitted_finalized_handover ht hv hnc
    (handover_of_healthy ht hv h (hBg.trans hready.2.1)) le_rfl hled hx hs hB hBg hready hhold hown
    hc (hu.trans hy.2.1) hu hy

/-! ### Good slots recur -/

omit [DecidableEq V] in
/-- Four delays are a slot. -/
private theorem delays_slots (X : ℕ+) :
    delays rho (4 * X) = ((X : Nat) : Time) * (4 * E.ΔAC) := by
  change ((4 * (X : Nat) : Nat) : Time) * E.ΔAC = _
  push_cast; ring

/-- Good slots contain the leader pattern of the available output. -/
private theorem PayloadSlotsOn.led {X : ℕ+} {a b b' : Time} (h : PayloadSlotsOn rho X a b)
    (hb : b' ≤ b) : LedOn (epbsLeaders ep) (epbsAdvert ep) rho .available X a b' := by
  intro t ht hstop hhor
  have he : t + ((X : Nat) + 0 : Nat) * (4 * E.ΔAC) = t + delays rho (4 * X) := by
    rw [delays_slots]; rfl
  change t + ((X : Nat) + 0 : Nat) * (4 * E.ΔAC) ≤ _ at hstop hhor
  rw [he] at hstop hhor
  obtain ⟨s, h1, h2, h3, -, -⟩ := h t ht (hstop.trans hb) hhor
  have hs : (s : Time) * (4 * E.ΔAC) = 4 * E.ΔAC * s := mul_comm _ _
  refine ⟨s, h1.trans_eq hs.symm, hs.trans_le (h2.trans_eq (by rw [delays_slots]; rfl)),
    fun j hj => ?_⟩
  obtain rfl := List.mem_singleton.1 hj
  change Blocks.HonestReadyIn _ _ _ _ _ ((s : Time) * (4 * E.ΔAC)) _
  rw [hs]
  exact h3

/-- **The first good slot after `q`** has a block as the theorems above ask for it, if ten more
delays fit in the run. -/
private theorem PayloadSlotsOn.block (hv : rho.ExecutionValid) {X : ℕ+} {a q : Time}
    (h : PayloadSlotsOn rho X a rho.horizon) (ha : max a 0 ≤ q)
    (hq : q + delays rho (4 * X) + E.ΔAC ≤ rho.horizon) :
    let r : (epbsSystem ep V).Run := ⟨E, rho⟩
    ∃ i B, Proposed ep r i B ∧ q < 4 * E.ΔAC * B.slot ∧
      4 * E.ΔAC * B.slot ≤ q + delays rho (4 * X) ∧
      ReadyRead ep r (rho.key B.proposer) (4 * E.ΔAC * B.slot) ∧
      rho.point.HonestAt (rho.key B.proposer) (4 * E.ΔAC * B.slot + E.ΔAC) ∧
      B.acPayload.bid.builder = B.proposer ∧ PayloadCommittee r B.slot := by
  intro r
  have hΔ := E.ΔAC_pos
  have hq0 : 0 ≤ q := (le_max_right a 0).trans ha
  have hfit : q + delays rho (4 * X) ≤ rho.horizon := by linarith
  obtain ⟨s, h1, h2, ⟨⟨k, hk⟩, hgood⟩, hown, hc⟩ := h q ha hfit hfit
  have hs : 0 < s := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at h1; linarith
  obtain ⟨hready, hhold⟩ := hgood k hk
  have hread : ReadyRead ep r (rho.key k) (4 * E.ΔAC * s) :=
    ⟨hq0.trans h1.le, h2.trans hfit, hready⟩
  obtain ⟨i, B, hB, rfl, rfl, -⟩ := ready_proposer_proposes (r := r) hv hs hk hread
  refine ⟨i, B, hB, h1, h2, hread, ?_, hown i B hB rfl, hc⟩
  have hd : delays rho 1 = E.ΔAC := by change ((1 : Nat) : Time) * E.ΔAC = _; simp
  rwa [EnvPoint.lookAhead, hd, min_eq_left (by change _ ≤ rho.horizon; linarith)] at hhold

/-! ### The statement -/

/-- **ePBS Goldilocks is live through payloads.** Take the first good slot that starts later than
one delay after the submission and the start of the claim. -/
theorem epbs_payload_live : EpbsPayloadLive := by
  intro ep hq V _ _ E rho hs
  have : ep.Stock := ⟨hq⟩
  refine or_failure_of_valid hs fun hv hnc => ?_
  have hΔ := E.ΔAC_pos
  have add (m n : Nat) : delays rho (m + n) = delays rho m + (n : Time) * E.ΔAC := by
    change ((m + n : Nat) : Time) * E.ΔAC = (m : Time) * E.ΔAC + _
    push_cast; ring
  have pos (n : Nat) : 0 ≤ delays rho n := mul_nonneg (Int.natCast_nonneg _) hΔ.le
  refine ⟨fun X h hled x t u hx hu huh y hy => ?_, fun ht X g h hled x t u hx hu huh y hy => ?_,
    fun ht X Y g h hled hfin x t u hx hu huh y hy => ?_⟩
  · rw [add] at hu
    push_cast at hu
    have h0 := le_max_right t 0
    obtain ⟨i, B, hB, h1, h2, hready, hhold, hown, hc⟩ := hled.block hv (q := max t 0 + E.ΔAC)
      (by rw [max_self]; linarith) (by linarith)
    exact submitted_confirmed_sleepy hv hnc h hx (by linarith [le_max_left t 0]) hB hready hhold
      hown hc (by linarith) ⟨by linarith [pos (4 * X)], huh, hy⟩
  · rw [add] at hu
    push_cast at hu
    have hr := readyFrom_le_healFrom (rho := rho) ht g X
    have hr0 : 0 ≤ readyFrom (epbsAdvert ep) rho g := by
      change 0 ≤ max g 0 + 19 * E.ΔAC + 1
      linarith [le_max_right g 0]
    have h0 := le_max_right t (healFrom (epbsAdvert ep) rho .available X g)
    obtain ⟨i, B, hB, h1, h2, hready, hhold, hown, hc⟩ := hled.block hv
      (q := max t (healFrom (epbsAdvert ep) rho .available X g) + E.ΔAC)
      (by rw [max_eq_left hr0]; linarith) (by linarith)
    exact submitted_confirmed_healthy ht hv hnc h (hled.led (by linarith [pos (4 * X)])) hx
      (by linarith [le_max_left t (healFrom (epbsAdvert ep) rho .available X g)]) hB (by linarith)
      hready hhold hown hc (by linarith) ⟨by linarith [pos (4 * X)], huh, hy⟩
  · have hD : delays rho (4 * (X + Y + 3 * ep.fgSlots) + 1) =
        delays rho (4 * X) + delays rho ((epbsAdvert ep).params.latency .final Y) := by
      change _ = _ + delays rho (4 * ((Y : Nat) + 3 * ep.fgSlots) + 1)
      rw [show 4 * ((X : Nat) + Y + 3 * ep.fgSlots) + 1 =
        4 * X + (4 * ((Y : Nat) + 3 * ep.fgSlots) + 1) by ring, add]
      rfl
    have hL : E.ΔAC ≤ delays rho ((epbsAdvert ep).params.latency .final Y) := by
      change E.ΔAC ≤ delays rho (4 * ((Y : Nat) + 3 * ep.fgSlots) + 1)
      rw [add, Nat.cast_one, one_mul]
      linarith [pos (4 * ((Y : Nat) + 3 * ep.fgSlots))]
    rw [hD] at hu
    have hr : readyFrom (epbsAdvert ep) rho g ≤ healFrom (epbsAdvert ep) rho .final Y g :=
      readyFrom_le_healFrom (rho := rho) ht g Y
    have hr0 : 0 ≤ readyFrom (epbsAdvert ep) rho g := by
      change 0 ≤ max g 0 + 19 * E.ΔAC + 1
      linarith [le_max_right g 0]
    have h0 := le_max_right t (healFrom (epbsAdvert ep) rho .final Y g)
    obtain ⟨i, B, hB, h1, h2, hready, hhold, hown, hc⟩ := hled.block hv
      (q := max t (healFrom (epbsAdvert ep) rho .final Y g) + E.ΔAC)
      (by rw [max_eq_left hr0]; linarith) (by linarith)
    exact submitted_finalized_healthy ht hv hnc h hfin hx
      (by linarith [le_max_left t (healFrom (epbsAdvert ep) rho .final Y g)]) hB (by linarith)
      hready hhold hown hc (by linarith) ⟨by linarith [pos (4 * X)], huh, hy⟩

/-! ### Experiment: the rule "overdue" -/

/-- What the proposer of `B` gets in, if `x` was overdue at it (`overdue_included`): its own payload
lists `x` in every ready confirmed ledger from ten delays after the slot start on, if the payload
committee is good; or an earlier block on every such chain lists it, from six delays on. -/
def OverdueIn (r : (epbsSystem ep V).Run) (B : Beacon (Fintype.card V)) (x : Tx) : Prop :=
  (B.acPayload.bid.builder = B.proposer ∧ (PayloadCommittee r B.slot →
    ∀ y u, 4 * r.1.ΔAC * B.slot + 10 * r.1.ΔAC ≤ u → ReadyRead ep r y u →
      PayloadLists r .confirmed y u x)) ∨
  ∀ y u, 4 * r.1.ΔAC * B.slot + 6 * r.1.ΔAC ≤ u → ReadyRead ep r y u →
    ∃ q : Beacon (Fintype.card V) × Status, OnChain ep r .confirmed y u q.1 q.2 ∧
      q.1.slot < B.slot ∧ EntryLists q x

/-- **In a sleepy run, every ready proposer that stays honest one delay gets in what was submitted
three slots and one delay before its slot start.** -/
theorem overdue_sleepy [ep.Stock] (hv : rho.ExecutionValid) (hnc : ¬ rho.HashCollision)
    (h : Sleepy (epbsLeaders ep) (epbsAdvert ep) rho) {x : Tx} {s : Time} {i : Nat}
    {B : Beacon (Fintype.card V)} :
    let r : (epbsSystem ep V).Run := ⟨E, rho⟩
    rho.point.SubmittedToSome x s → s + 13 * E.ΔAC < 4 * E.ΔAC * B.slot → Proposed ep r i B →
      ReadyRead ep r (rho.key B.proposer) (4 * E.ΔAC * B.slot) →
      rho.point.HonestAt (rho.key B.proposer) (4 * E.ΔAC * B.slot + E.ΔAC) → OverdueIn r B x := by
  intro r hx hs hB hready hhold
  have hsl := (sleepy_iff (F := epbsFamily ep) (K := epbsAdvert ep) epbsLeaders_observes rho).2 h
  have hrun : RunSleepy r := runSleepy_of_sleepy ⟨hv, hnc⟩ hsl
  obtain ⟨-, τ, h0, hτ, -⟩ := id hx
  obtain ⟨h1, h2, h3⟩ := held_three_slots (r := r) hsl.1 hx (h0.trans hτ) hs hready
  exact overdue_included sleepyReadInputs hrun.fromGenesis (sleepyRowInputs.service r hv hnc hsl)
    hB (proposed_slot_pos hB) hready hhold h1 (by change _ - _ + _ ≤ _; linarith) h2 h3

/-- **The same from the heal point on in a run that hands over within its horizon**, if a leader
pattern of the available output recurs up to the heal point. -/
theorem overdue_handover [ep.Stock] (ht : 3 * ep.fgSlots ≤ ep.timeout)
    (hv : rho.ExecutionValid) (hnc : ¬ rho.HashCollision) {g T : Time}
    (h : Handover (epbsLeaders ep) (epbsAdvert ep) rho g T) (hT : T ≤ rho.horizon) {X : ℕ+}
    (hheal : healFrom (epbsAdvert ep) rho .available X g ≤ T)
    (hled : LedOn (epbsLeaders ep) (epbsAdvert ep) rho .available X
      (readyFrom (epbsAdvert ep) rho g) (healFrom (epbsAdvert ep) rho .available X g)) {x : Tx}
    {s : Time} {i : Nat} {B : Beacon (Fintype.card V)} :
    let r : (epbsSystem ep V).Run := ⟨E, rho⟩
    rho.point.SubmittedToSome x s → s + 13 * E.ΔAC < 4 * E.ΔAC * B.slot → Proposed ep r i B →
      healFrom (epbsAdvert ep) rho .available X g ≤ 4 * E.ΔAC * B.slot →
      ReadyRead ep r (rho.key B.proposer) (4 * E.ΔAC * B.slot) →
      rho.point.HonestAt (rho.key B.proposer) (4 * E.ΔAC * B.slot + E.ΔAC) → OverdueIn r B x := by
  intro r hx hs hB hBg hready hhold
  have hΔ := E.ΔAC_pos
  have hsync : ((epbsSystem ep V).log r).PSync r.2.point g :=
    (sysOf_delivers_iff (F := epbsFamily ep) rho _ _).2 h.sync
  have hg : g + 19 * E.ΔAC < 4 * E.ΔAC * B.slot := by
    have h1 := (readyFrom_le_healFrom (rho := rho) ht g X).trans hBg
    change max g 0 + 19 * E.ΔAC + 1 ≤ _ at h1
    linarith [le_max_left g 0]
  have hx' : rho.point.SubmittedToSome x (max s g) := by
    obtain ⟨w, τ, h0, hτ, hw⟩ := hx
    exact ⟨w, τ, h0, hτ.trans (le_max_left _ _), hw⟩
  obtain ⟨h1, h2, h3⟩ := held_three_slots (r := r) hsync hx' (le_max_right _ _) (by
    rcases max_choice s g with h | h <;> rw [h]
    · exact hs
    · change g + 13 * E.ΔAC < 4 * E.ΔAC * B.slot; linarith) hready
  obtain ⟨-, C, st, -, hsC, -, -, -, hsh, sleepy, svc⟩ :=
    exists_start (cap := .available) resetHealBudgetSupply ht hv hnc h hT nofun hheal hled
  refine overdue_included sleepyReadInputs sleepy svc hB ?_ hready hhold h1
    (by change _ - _ + _ ≤ _; linarith) h2 h3
  change 4 * E.ΔAC * (C.slot : Int) + 6 * E.ΔAC + 2 ≤ _ at hsh
  have hlt : 4 * E.ΔAC * (C.slot : Int) < 4 * E.ΔAC * B.slot := by linarith
  rw [hsC]
  exact_mod_cast lt_of_mul_lt_mul_left hlt (by linarith : (0 : Int) ≤ 4 * E.ΔAC)

/-- **The same from the heal point on in a healthy run.** -/
theorem overdue_healthy [ep.Stock] (ht : 3 * ep.fgSlots ≤ ep.timeout)
    (hv : rho.ExecutionValid) (hnc : ¬ rho.HashCollision) {g : Time}
    (h : Healthy (epbsLeaders ep) (epbsAdvert ep) rho g) {X : ℕ+}
    (hled : LedOn (epbsLeaders ep) (epbsAdvert ep) rho .available X
      (readyFrom (epbsAdvert ep) rho g) (healFrom (epbsAdvert ep) rho .available X g)) {x : Tx}
    {s : Time} {i : Nat} {B : Beacon (Fintype.card V)} :
    let r : (epbsSystem ep V).Run := ⟨E, rho⟩
    rho.point.SubmittedToSome x s → s + 13 * E.ΔAC < 4 * E.ΔAC * B.slot → Proposed ep r i B →
      healFrom (epbsAdvert ep) rho .available X g ≤ 4 * E.ΔAC * B.slot →
      ReadyRead ep r (rho.key B.proposer) (4 * E.ΔAC * B.slot) →
      rho.point.HonestAt (rho.key B.proposer) (4 * E.ΔAC * B.slot + E.ΔAC) → OverdueIn r B x := by
  intro r hx hs hB hBg hready
  have hheal : healFrom (epbsAdvert ep) rho .available X g ≤ rho.horizon := hBg.trans hready.2.1
  exact overdue_handover ht hv hnc (handover_of_healthy ht hv h hheal) le_rfl hheal hled hx hs hB
    hBg hready

end Consensus.EpbsGoldilocks

end

module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayFrame
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Agree
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockMove

public section

/-! # The PTC relay between the proposer and a caster

`PtcFrame` lifted to event cuts: an event's new PTC entries are admitted by it and stamped at its
time (`ptc_admitted_event`), the pool invariant `PtcInv` (distinct ballots, slot bound, stamps
of earlier ticks or deliveries), persistence without restarts, and the relay of an admitted PTC
ballot to a later call of an honest node (`ptc_counts_of_send`): after the relay deadline the
ballot is pooled, or its signer has two pooled ballots of its slot.

Between the proposer's slot-start read at `ts(k+1)` and a caster's HEAD read at `ts(k+1) + Δ` this
gives the two fresh-PTC premises of the deadline replay: a slot-`k` PTC ballot the caster pooled
before the freeze `ts(k) + 3Δ` counts for the proposer (`frozenPtc_premise`), and every slot-`k`
PTC ballot of the proposer's read counts for the caster (`livePtc_premise`). -/

namespace Consensus.EpbsGoldilocks
namespace Family

open AC Model Wire

variable {ep : EpbsParams}

/-- `P0`'s PTC pool is kept, and every other entry is stamped `T`. -/
private def PtcKept {p : Public} (P0 : Local ep p) (T : Time) (L : Local ep p) : Prop :=
  (∀ x ∈ P0.node.ac.ptc, x ∈ L.node.ac.ptc) ∧ ∀ x ∈ L.node.ac.ptc, x ∈ P0.node.ac.ptc ∨ x.2 = T

/-- **`PtcKept` lifts through node steps whose calls are at `T`.** -/
private theorem ptcKept_step {p : Public} (P0 : Local ep p) (T : Time) (ok : Object p.n → Prop) :
    NodeStepOn ok (fun τ => τ = T) (PtcKept P0 T) := by
  have acStep : ∀ (L : Local ep p) (nd : Goldilocks.NodeState (epbsAC (params L))) (τ : Time)
      (c : (epbsAC (params L)).Call), c ≠ .restart → τ = T →
      PtcKept P0 T {L with node := nd} →
      PtcKept P0 T {L with node := (Goldilocks.Node.acCall L.key nd τ c).1} := by
    intro L nd τ c hc hτ hq
    obtain ⟨hg, hn⟩ := ptc_step (sp := params L) nd.ac (Goldilocks.Node.frame nd) τ L.key c hc
    refine ⟨fun x hx => hg x (hq.1 x hx), fun x hx => ?_⟩
    by_cases hx' : x ∈ nd.ac.ptc
    · exact hq.2 x hx'
    · exact Or.inr ((hn x hx hx').1.trans hτ)
  refine ⟨fun L U _ _ hq _ hn => ?_, fun L U _ _ hq _ _ hac => ?_,
    fun L m _ _ hq hG _ => acStep L L.node L.time (.message m) nofun hG hq,
    fun L B _ _ hq hG _ => ?_,
    fun L a _ _ hq _ => hq,
    fun L t _ _ hq hG => acStep L L.node t .tick nofun hG hq⟩
  · unfold PtcKept; rw [hn]; exact hq
  · obtain ⟨tal, dec, rcp, inp, blk, ha⟩ := hac
    unfold PtcKept; rw [ha]; exact hq
  · unfold Goldilocks.Node.onBlock
    split
    · exact hq
    split
    · exact hq
    rename_i fg' _
    exact acStep L {L.node with fg := fg'} L.time (.block B) nofun hG hq

section Run

variable {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- A tick or delivery of `y` is a PTC frame at its time. -/
theorem PtcFrame.event (y : V) {i : Nat} {t : Time} (ht : 0 ≤ t)
    (he : r.2.events[i]? = some (.tick y t) ∨ ∃ o, r.2.events[i]? = some (.deliver y o t)) :
    PtcFrame t (Reads.atCut r y i) (Reads.atCut r y (i + 1)) (eventLog r y i) := by
  rcases he with he | ⟨o, he⟩ <;> unfold Reads.atCut eventLog <;> rw [r.2.stateBefore_succ he] <;>
    simp only [he, Model.Run.step, Function.update_self, ite_true]
  · rw [← CallLog.tickLog_state]
    exact PtcFrame.tick r.2 ht y _
  · rw [← CallLog.deliverLog_state]
    exact PtcFrame.deliver r.2 ht y _ o

/-- A restart of `y` empties its PTC pool. -/
private theorem atCut_succ_restart_ptc {y : V} {i : Nat} {w : Time}
    (he : r.2.events[i]? = some (.restart y w)) : (Reads.atCut r y (i + 1)).node.ac.ptc = [] := by
  rw [(Compat.atCut_succ_restart he).2]
  rfl

/-- An event with a tick or delivery of `y` is a PTC frame at its time. -/
private theorem Sends.ptcFrame (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat}
    (hs : Sends r y i) :
    PtcFrame (evtTime r i) (Reads.atCut r y i) (Reads.atCut r y (i + 1)) (eventLog r y i) := by
  obtain ⟨t, he⟩ := sends_iff.mp hs
  have ht : evtTime r i = t := he.elim evtTime_of_getElem fun ⟨_, he⟩ => evtTime_of_getElem he
  exact PtcFrame.event y (cutTime_succ_mem hv hs.lt_length).1 (ht ▸ he)

/-- The new PTC entries of a tick or delivery are stamped at its time. -/
private theorem ptc_stamp_event (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    (hs : Sends r y j) {x : PtcVote (Fintype.card V) × Time}
    (hx : x ∈ (Reads.atCut r y (j + 1)).node.ac.ptc)
    (hxn : x ∉ (Reads.atCut r y j).node.ac.ptc) : x.2 = evtTime r j :=
  ((Family.nodeStepOn_succ_exact r hv (ptcKept_step (Reads.atCut r y j) (evtTime r j) _) y j
    (fun _ he _ => (evtTime_of_getElem he).symm) hs.not_restart
    ⟨fun _ h => h, fun _ h => .inl h⟩).2 x hx).resolve_left hxn

/-- The PTC pool invariant of node `y` at cut `i`: distinct ballots, stamps from `0` with slots
at most their stamps', each stamp at most the time of a tick or delivery of `y` before the cut. -/
def PtcInv (r : (epbsSystem ep V).Run) (y : V) (i : Nat) : Prop :=
  PtcNodup (Reads.atCut r y i).node.ac ∧ PtcSlotOk (Reads.atCut r y i) ∧
    ∀ x ∈ (Reads.atCut r y i).node.ac.ptc, ∃ e < i, Sends r y e ∧ x.2 ≤ evtTime r e

theorem ptcInv_iff {r : (epbsSystem ep V).Run} {y : V} {i : Nat} :
    PtcInv r y i ↔ PtcNodup (Reads.atCut r y i).node.ac ∧ PtcSlotOk (Reads.atCut r y i) ∧
      ∀ x ∈ (Reads.atCut r y i).node.ac.ptc, ∃ e < i, Sends r y e ∧ x.2 ≤ evtTime r e := Iff.rfl

/-- The node's clock before event `i` is in `[0, evtTime i]`. -/
private theorem timeOk_atCut (hv : (epbsSystem ep V).Valid r) (y : V) {i : Nat}
    (hi : i < r.2.events.length) : TimeOk (evtTime r i) (Reads.atCut r y i) :=
  let hb := poolBound_iff.mp (poolBound_atCut hv y hi (poolInv hv y i))
  timeOk_iff.mpr ⟨hb.1, hb.2.1⟩

/-- **The PTC pool invariant at every cut.** -/
theorem ptcInv (hv : (epbsSystem ep V).Valid r) (y : V) (i : Nat) : PtcInv r y i := by
  induction i with
  | zero => exact ⟨ptcNodup_iff.mpr List.nodup_nil, ptcSlotOk_iff.mpr nofun, nofun⟩
  | succ i ih =>
    have old {x} (hx : x ∈ (Reads.atCut r y i).node.ac.ptc) :
        ∃ e < i + 1, Sends r y e ∧ x.2 ≤ evtTime r e :=
      (ih.2.2 x hx).imp fun e h => ⟨by omega, h.2⟩
    rcases event_cases r y i with ⟨h, -⟩ | hs | ⟨w, he⟩
    · unfold PtcInv
      rw [h]
      exact ⟨ih.1, ih.2.1, fun x => old⟩
    · have hF := hs.ptcFrame hv
      refine ⟨hF.pnodup ih.1, hF.pslot (timeOk_atCut hv y hs.lt_length) ih.2.1, fun x hx => ?_⟩
      by_cases hxi : x ∈ (Reads.atCut r y i).node.ac.ptc
      · exact old hxi
      · exact ⟨i, Nat.lt_succ_self i, hs, (ptc_stamp_event hv hs hx hxi).le⟩
    · have h := atCut_succ_restart_ptc he
      refine ⟨ptcNodup_iff.mpr ?_, ptcSlotOk_iff.mpr ?_, ?_⟩ <;> rw [h]
      exacts [List.nodup_nil, nofun, nofun]

/-- **An event's new PTC entries are admitted by it, stamped at its time.** -/
private theorem ptc_admitted_event (hv : (epbsSystem ep V).Valid r) (y : V) (j : Nat)
    {x : PtcVote (Fintype.card V) × Time} (hx : x ∈ (Reads.atCut r y (j + 1)).node.ac.ptc)
    (hxn : x ∉ (Reads.atCut r y j).node.ac.ptc) :
    SendOrAdmitAt r y j (.ptc x.1) ∧ x.2 = evtTime r j := by
  rcases event_cases r y j with ⟨h, -⟩ | hs | ⟨w, he⟩
  · rw [h] at hx
    exact absurd hx hxn
  · obtain ⟨e, he, hE⟩ := (hs.ptcFrame hv).padmit x hx hxn
    obtain ⟨ℓ, hℓ, hE⟩ := ptcAdmit_iff.mp hE
    exact ⟨⟨trivial, hs.lt_length, e, he, ℓ, hℓ, hE⟩, ptc_stamp_event hv hs hx hxn⟩
  · rw [atCut_succ_restart_ptc he] at hx
    cases hx

/-- **A pooled PTC ballot was sent or admitted by the node at an earlier event, at its stamp.** -/
theorem pool_ptc_admitted (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat}
    {a : PtcVote (Fintype.card V)} {u : Time} (h : (a, u) ∈ (Reads.atCut r y i).node.ac.ptc) :
    ∃ j < i, SendOrAdmitAt r y j (.ptc a) ∧ evtTime r j = u := by
  induction i with
  | zero => cases h
  | succ i ih =>
    by_cases hi : (a, u) ∈ (Reads.atCut r y i).node.ac.ptc
    · obtain ⟨j, hj, hs⟩ := ih hi
      exact ⟨j, by omega, hs⟩
    · obtain ⟨hs, hu⟩ := ptc_admitted_event hv y i h hi
      exact ⟨i, by omega, hs, hu.symm⟩

/-- With no restart of `y` in `[j₀, k)`, `y`'s PTC pool only grows from cut `j₀` to cut `k`. -/
theorem ptc_persist (hv : (epbsSystem ep V).Valid r) (y : V) {j₀ k : Nat}
    (hjk : j₀ ≤ k) (hno : ∀ j, j₀ ≤ j → j < k → ∀ w, r.2.events[j]? ≠ some (.restart y w)) :
    ∀ x ∈ (Reads.atCut r y j₀).node.ac.ptc, x ∈ (Reads.atCut r y k).node.ac.ptc := by
  induction k, hjk using Nat.le_induction with
  | base => exact fun x hx => hx
  | succ j hj ih =>
    have ih := ih fun j' h1 h2 => hno j' h1 (by omega)
    rcases event_cases r y j with ⟨h, -⟩ | hs | ⟨w, he⟩
    · rwa [h]
    · exact fun x hx => (hs.ptcFrame hv).pgrow x (ih x hx)
    · exact absurd he (hno j hj (Nat.lt_succ_self j) w)

end Run

end Family

end Consensus.EpbsGoldilocks

end

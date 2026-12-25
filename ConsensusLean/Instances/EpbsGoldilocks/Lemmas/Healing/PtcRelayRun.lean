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

/-- The freeze of slot `k + 1` is `ts(k) + 3Δ`. -/
theorem freeze_succ {p : Public} (L : Local ep p) (k : Nat) :
    Goldilocks.AC.freeze (params L) (k + 1) = 4 * p.ΔAC * k + 3 * p.ΔAC := by
  change 4 * p.ΔAC * (((k + 1 : Nat) : Int) - 1) + 3 * p.ΔAC = _
  push_cast
  ring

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

/-- A restart of `y` keeps its PTC pool. -/
private theorem atCut_succ_restart_ptc {y : V} {i : Nat} {w : Time}
    (he : r.2.events[i]? = some (.restart y w)) : (Reads.atCut r y (i + 1)).node.ac.ptc =
      (Reads.atCut r y i).node.ac.ptc := by
  rw [(Compat.atCut_succ_restart he).2]
  rfl

/-- A silent entry receives and emits no PTC ballot. -/
private theorem Silent.ptc {sp : Goldilocks.AC.ACParams} {e : LogEntry sp} (h : Silent e) (a) :
    ¬ PtcEntry a e := by
  intro hE
  obtain ⟨ℓ, hℓ, hcall | ⟨em, hem, -⟩⟩ := ptcEntry_iff.mp hE
  · exact (silent_iff.mp h ℓ hℓ).1 _ hcall
  · rw [(silent_iff.mp h ℓ hℓ).2] at hem; cases hem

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
      exacts [ptcNodup_iff.mp ih.1, ptcSlotOk_iff.mp ih.2.1, fun x => old]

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
    exact absurd hx hxn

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

/-- **The PTC relay.** A PTC ballot `a` sent or admitted by an honest node at event `i` counts for
an honest node `y` at a call `k` at or after the relay deadline from `max (evtTime i) g`, before
the slot `a.slot + 2`, when `y` restarts only up to the start of `a`'s slot: the relay row
pools it at an event before `k` (or `y` already pooled it, or capped its signer), and no restart
removes it after the slot start. -/
theorem ptc_counts_of_send (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {x : V} {i : Nat} {a : PtcVote (Fintype.card V)}
    (hx : r.2.point.HonestAt x (evtTime r i)) (hs : SendOrAdmitAt r x i (.ptc a))
    {y : V} {k : Nat} (hy : r.2.point.HonestAt y (evtTime r k)) (hc : IsCall r y k)
    (hz : evtTime r k ≤ z) (hd : deadline r y k (max (evtTime r i) g) r.1.ΔAC ≤ evtTime r k)
    (hk2 : evtTime r k < 4 * r.1.ΔAC * (a.slot + 2 : Nat))
    (hrs : ∀ j ≤ k, RestartAt r y j → evtTime r j ≤ 4 * r.1.ΔAC * a.slot) :
    (Reads.atCut r y k).node.ac.ptc.counts a := by
  have hkl : k < r.2.events.length := hc.1
  obtain ⟨k', hk'k, hcase, hlt⟩ := hnet.message x i (.ptc a) hx hs y k hy hc hz hd
  have hk'lt : k' < k := lt_of_le_of_ne hk'k (by rintro rfl; exact absurd hd hlt.not_ge)
  have hk'l := hk'lt.trans hkl
  have hb := timeOk_atCut hv y hk'l
  have ht0 : 0 ≤ evtTime r k' := (timeOk_iff.mp hb).1.trans (timeOk_iff.mp hb).2
  have hwin : (params (Reads.atCut r y k')).slot (evtTime r k') ≤ a.slot + 1 := by
    by_contra hcon
    exact (((ProtocolBlocks.ts_le_iff_le_slot (params (Reads.atCut r y k')) ht0
      (a.slot + 2 : Nat)).2 (by omega)).trans (evtTime_mono hv hk'k hkl)).not_gt hk2
  -- the ballot counts at a cut `j₀ ∈ [k', k]`
  obtain ⟨j₀, hj₀k, hcnt⟩ : ∃ j₀ ≤ k, (Reads.atCut r y j₀).node.ac.ptc.counts a := by
    rcases hcase with ⟨ℓ, ⟨-, e, he, hecut⟩, hℓ⟩ | ⟨u, hu⟩
    · have hE : PtcEntry a e := ptcEntry_iff.mpr ⟨ℓ, hecut, hℓ⟩
      have hs := sends_of_entry he fun hS => hS.ptc a hE
      exact ⟨k' + 1, hk'lt, (hs.ptcFrame hv).phit hb (ptcInv hv y k').1 a hwin e he hE⟩
    · exact ⟨k', hk'k, .inl (List.mem_map_of_mem hu)⟩
  -- a ballot of `a`'s slot pooled at `j₀`, stamped by a tick or delivery of `y` before `j₀`
  obtain ⟨x₀, hx₀, hx₀s⟩ : ∃ x₀ ∈ (Reads.atCut r y j₀).node.ac.ptc, x₀.1.slot = a.slot := by
    rcases hcnt with hm | ⟨a₁, hm, -, -, -, h₁, -⟩ <;> obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.mp hm
    exacts [⟨x₀, hx₀, rfl⟩, ⟨x₀, hx₀, h₁⟩]
  obtain ⟨-, hP, hP'⟩ := ptcInv_iff.mp (ptcInv hv y j₀)
  obtain ⟨h0, hsl⟩ := ptcSlotOk_iff.mp hP x₀ hx₀
  obtain ⟨e, hej, hse, hxe⟩ := hP' x₀ hx₀
  have hS : (4 * r.1.ΔAC * a.slot : Int) ≤ x₀.2 :=
    (ProtocolBlocks.ts_le_iff_le_slot (params (Reads.atCut r y j₀)) h0 a.slot).2
      (by rw [← hx₀s]; exact_mod_cast hsl)
  -- so `y` did not restart in `[j₀, k)`
  exact counts_mono hcnt (ptc_persist hv y hj₀k fun j h1 h2 =>
    hse.no_restart hv (hS.trans hxe) hrs (hej.trans_le h1) h2)

/-- The proposer's read is the state after the tick duty of its tick at `t`. -/
private theorem proposalRead_eq_tickPre (v : V) (i : Nat) (t : Time) :
    proposalRead ep r i v t = (tickPre r v i t [.tick t]).1.st := by
  rw [tickPre_eq]
  rw (config := {transparency := .default}) [r.2.runDuties_cons]
  rfl

/-- **The proposer's read keeps the cut's PTC pool.** -/
theorem ptc_sub_proposalRead (v : V) (i : Nat) {t : Time} (ht : 0 ≤ t) :
    ∀ x ∈ (Reads.atCut r v i).node.ac.ptc, x ∈ (proposalRead ep r i v t).node.ac.ptc := by
  have h := (PtcFrame.dutyStep (t := t) r.2 v ⟨(protoOf (epbsFamily ep) r.1).clock
      (r.2.stateBefore i v).st t (mempool r.2.inbox v t), (r.2.stateBefore i v).seen⟩ (.tick t)
    fun u hu => by rcases hu with h | h <;> cases h; exact ⟨ht, le_rfl⟩).pgrow
  rw [CallLog.dutyStepLog_state] at h
  exact h

/-- **The proposer's read is kept by the rest of its tick.** -/
theorem proposalRead_sub_ptc (hv : (epbsSystem ep V).Valid r) {v : V} {i : Nat} {t : Time}
    (he : r.2.events[i]? = some (.tick v t)) :
    ∀ x ∈ (proposalRead ep r i v t).node.ac.ptc, x ∈ (Reads.atCut r v (i + 1)).node.ac.ptc := by
  have hw := hv.tick_awake v t (List.mem_of_getElem? he)
  obtain ⟨post, hds⟩ : ∃ post, (protoOf (epbsFamily ep) r.1).duties t = [.tick t] ++ post :=
    ⟨_, rfl⟩
  rw [proposalRead_eq_tickPre]
  exact (Family.nodeStepOn_tickPost r
    (ptcKept_step (tickPre r v i t [.tick t]).1.st t _) v he hw rfl hds
    ⟨fun _ h => h, fun _ h => Or.inl h⟩).1

/-- **A pooled PTC ballot reaches another node.** A slot-`k` PTC ballot that an honest node `x`
holds after its event `j`, stamped `t`, counts for an honest node `y` before its tick at a time `T`
of slot `k + 1`, when `t`, the GST `g` and the start of slot `k` are at least `Δ` before `T` and `y`
restarts only up to that start. -/
private theorem ptc_counts_of_pool (hv : (epbsSystem ep V).Valid r) {g zH T t : Time}
    (hnet : NetService r g zH) {x y : V} {i j k : Nat} (hjl : j < r.2.events.length)
    (hx : r.2.point.HonestAt x (evtTime r j)) {w : PtcVote (Fintype.card V)}
    (hw : (w, t) ∈ (Reads.atCut r x (j + 1)).node.ac.ptc) (hwk : w.slot = k)
    (hi : r.2.events[i]? = some (.tick y T)) (hy : r.2.point.HonestAt y T) (hz : T ≤ zH)
    (ht : t + r.1.ΔAC ≤ T) (hg : g + r.1.ΔAC ≤ T) (hk : 4 * r.1.ΔAC * k + r.1.ΔAC ≤ T)
    (hk2 : T < 4 * r.1.ΔAC * (k + 2 : Nat))
    (hrs : ∀ e ≤ i, RestartAt r y e → evtTime r e ≤ 4 * r.1.ΔAC * k) :
    (Reads.atCut r y i).node.ac.ptc.counts w := by
  subst hwk
  obtain ⟨e, hej, hs, rfl⟩ := pool_ptc_admitted hv hw
  have hiT : evtTime r i = T := evtTime_of_getElem hi
  rw [← hiT] at hy hz ht hg hk hk2
  refine ptc_counts_of_send hv hnet (fun hf => hx (r.2.point.faultyAt_mono
    (evtTime_mono hv (Nat.le_of_lt_succ hej) hjl) hf)) hs hy (tick_isCall hv hi) hz
    ((deadline_le hrs).trans ?_) hk2 hrs
  rw [← le_sub_iff_add_le] at ht hg hk ⊢
  exact max_le (max_le ht hg) hk

/-- **The frozen-PTC premise of the deadline replay**: a slot-`k` PTC ballot that an honest caster
`y` pooled before the freeze of slot `k + 1` counts in the proposer's read at its tick `i` at
`ts(k+1)`, after the GST `g` (at most the freeze) when the proposer restarts only up to `ts(k)`. The
caster's pre-cast state `A` is kept into the cut after the cast event `j`. -/
theorem frozenPtc_premise (hv : (epbsSystem ep V).Valid r) {g zH : Time}
    (hnet : NetService r g zH) {k : Nat} {y : V} {j : Nat} (hjl : j < r.2.events.length)
    (hy : r.2.point.HonestAt y (evtTime r j)) {A : State (Fintype.card V)}
    (hpost : A.ptc ⊆ (Reads.atCut r y (j + 1)).node.ac.ptc)
    {v : V} {i : Nat} (hi : r.2.events[i]? = some (.tick v (4 * r.1.ΔAC * (k + 1 : Nat))))
    (hvH : r.2.point.HonestAt v (4 * r.1.ΔAC * (k + 1 : Nat)))
    (hzH : 4 * r.1.ΔAC * (k + 1 : Nat) ≤ zH) (hg : g ≤ 4 * r.1.ΔAC * k + 3 * r.1.ΔAC)
    (hrs : ∀ e ≤ i, RestartAt r v e → evtTime r e ≤ 4 * r.1.ΔAC * k) :
    ∀ w t, (w, t) ∈ A.ptc → w.slot = k →
      t < Goldilocks.AC.freeze (params (Reads.atCut r y j)) (k + 1) →
      (eraseState (proposalRead ep r i v (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac).ptc.counts w := by
  intro w t hw hwk ht
  rw [freeze_succ] at ht
  change t < 4 * r.1.ΔAC * k + 3 * r.1.ΔAC at ht
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hT : (4 * r.1.ΔAC * (k + 1 : Nat) : Time) = 4 * r.1.ΔAC * k + 4 * r.1.ΔAC := by
    push_cast; ring
  have hT2 : (4 * r.1.ΔAC * (k + 2 : Nat) : Time) = 4 * r.1.ΔAC * k + 8 * r.1.ΔAC := by
    push_cast; ring
  exact counts_mono (ptc_counts_of_pool hv hnet hjl hy (hpost hw) hwk hi hvH hzH (by linarith)
    (by linarith) (by linarith) (by linarith) hrs) (ptc_sub_proposalRead v i (by positivity))

/-- **The live-PTC premise of the deadline replay**: every slot-`k` PTC ballot of an honest
proposer's read at its tick `i` at `ts(k+1)` counts for an honest caster `y` at its tick `j` at
`ts(k+1) + Δ`, after the GST `g` (at most `ts(k+1)`) when the caster restarts only up to `ts(k)`.
The caster's pre-cast state `A` keeps its pool at the cut before `j`. -/
theorem livePtc_premise (hv : (epbsSystem ep V).Valid r) {g zH : Time}
    (hnet : NetService r g zH) {k : Nat} {v : V} {i : Nat}
    (hi : r.2.events[i]? = some (.tick v (4 * r.1.ΔAC * (k + 1 : Nat))))
    (hvH : r.2.point.HonestAt v (4 * r.1.ΔAC * (k + 1 : Nat))) {y : V} {j : Nat}
    (hj : r.2.events[j]? = some (.tick y (4 * r.1.ΔAC * (k + 1 : Nat) + r.1.ΔAC)))
    (hyH : r.2.point.HonestAt y (4 * r.1.ΔAC * (k + 1 : Nat) + r.1.ΔAC))
    (hzH : 4 * r.1.ΔAC * (k + 1 : Nat) + r.1.ΔAC ≤ zH) (hg : g ≤ 4 * r.1.ΔAC * (k + 1 : Nat))
    (hrs : ∀ e ≤ j, RestartAt r y e → evtTime r e ≤ 4 * r.1.ΔAC * k)
    {A : State (Fintype.card V)} (hpre : (Reads.atCut r y j).node.ac.ptc ⊆ A.ptc) :
    ∀ w t, (w, t) ∈
      (eraseState (proposalRead ep r i v (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac).ptc →
      w.slot = k → A.ptc.counts w := by
  intro w t hw hwk
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hT : (4 * r.1.ΔAC * (k + 1 : Nat) : Time) = 4 * r.1.ΔAC * k + 4 * r.1.ΔAC := by
    push_cast; ring
  have hT2 : (4 * r.1.ΔAC * (k + 2 : Nat) : Time) = 4 * r.1.ΔAC * k + 8 * r.1.ΔAC := by
    push_cast; ring
  have hit : evtTime r i = 4 * r.1.ΔAC * (k + 1 : Nat) := evtTime_of_getElem hi
  have hil := (List.getElem?_eq_some_iff.mp hi).1
  have hw := proposalRead_sub_ptc hv hi _ hw
  obtain ⟨e, he, -, ht⟩ := pool_ptc_admitted hv hw
  have ht := ht ▸ evtTime_mono hv (Nat.le_of_lt_succ he) hil
  exact counts_mono (ptc_counts_of_pool hv hnet hil (hit ▸ hvH) hw hwk hj hyH hzH (by linarith)
    (by linarith) (by linarith) (by linarith) hrs) fun _ h => hpre h

end Run

end Family

end Consensus.EpbsGoldilocks

end

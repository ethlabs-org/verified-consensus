module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SeenCall
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SeenLogFG
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.HeldSteps
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LocalStep

public section

/-! # A delivered message is processed unless it is of a future slot

The protocol's `seen` list only grows within a node's handlers, and the handlers keep the local
clock. So at a delivery of an object carrying an AC message or an FG attestation, that message ends
up in `seen` by the end of the event, unless `futureSlot` drops it at the delivery time
(`mem_seen_of_deliver`); an AC message was then processed by a message call at that event or
earlier (`msgCallAt_of_deliver`). -/

namespace Consensus.EpbsGoldilocks

open Family Wire

section Local

variable {ep : EpbsParams} {p : Model.Public}

/-- What a handler takes without its parent block: an AC message or an FG attestation. -/
def NeedsNoParent (o : Object p.n) : Prop :=
  (∃ m, o.msg = .data (.ac m)) ∨ ∃ a, o.msg = .data (.fg a)

theorem NeedsNoParent.ac {o : Object p.n} {m : Message p.n} (h : o.msg = .data (.ac m)) :
    NeedsNoParent o := .inl ⟨m, h⟩

theorem NeedsNoParent.fg {o : Object p.n} {a : Goldilocks.FG.Att p.n} (h : o.msg = .data (.fg a)) :
    NeedsNoParent o := .inr ⟨a, h⟩

private theorem futureSlot_congr {L U : Local ep p} (h : U.time = L.time) (o : Object p.n) :
    futureSlot U o ↔ futureSlot L o := by
  unfold futureSlot
  rw [h]

/-- Ingesting a message leaves it in `seen`, unless it is of a future slot. -/
theorem mem_ingest_seen (L : Local ep p) {o : Object p.n} (ds : List (Item p.n × Nat))
    (h : NeedsNoParent o) (hf : ¬ futureSlot L o) : o ∈ (ingest L o ds).seen := by
  classical
  by_cases hs : o ∈ L.seen
  · exact FGProjection.Calls.seen_ingest L o ds hs
  have hw : ¬ Forwarding o := h.elim (fun ⟨_, h⟩ => CallLog.not_forwarding_of_ac h)
    fun ⟨_, h⟩ => CallLog.not_forwarding_of_fg h
  have hd : ¬ missingDependency L o := by
    rintro ⟨i, _, _, _, hi, -⟩
    rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h.symm.trans hi
  rw [CallLog.ingest_seen_of_pass L ds hw hs hf hd]
  exact List.mem_cons_self

private theorem seen_inv (o : Object p.n) :
    LocalInv (ep := ep) (p := p) AnyObj fun U => o ∈ U.seen :=
  ⟨fun s h => by cases s <;> first | exact h | exact List.mem_cons_of_mem _ h,
    fun _ _ _ => trivial⟩

/-- Processing an object leaves each of its messages in `seen`, unless it is of a future slot at the
processing time. -/
private theorem mem_process_seen (L : Local ep p) {O o : Object p.n} (ds : List (Item p.n × Nat))
    (ho : o ∈ O.parts) (h : NeedsNoParent o) (hf : ¬ futureSlot L o) :
    o ∈ (process L O ds).seen := by
  have step {I : Local ep p → Prop} (hI : LocalInv AnyObj I) {U x} (h : I (ingest U x ds)) :=
    hI.retry (release (ingest U x ds)).pending.length (hI.release h)
  obtain ⟨xs, ys, hxs⟩ := List.append_of_mem (List.mem_reverse.mpr ho)
  unfold process
  rw [hxs, List.foldl_append, List.foldl_cons]
  refine List.foldlRecOn (motive := fun U : Local ep p => o ∈ U.seen) ys _ ?_
    fun U hU x _ => step (seen_inv o) ((seen_inv o).ingest hU trivial)
  refine step (seen_inv o) (mem_ingest_seen _ ds h fun h' => hf ((futureSlot_congr ?_ o).mp h'))
  exact List.foldlRecOn (motive := fun U : Local ep p => U.time = L.time) xs _ rfl
    fun U hU x _ => step (time_inv _) ((time_inv _).ingest hU trivial)

private theorem act_receive_seen (L : Local ep p) (t : Time) : (act L (.receive t)).1.seen =
    (L.inbox.foldl (fun u x => process u x.1 x.2) {L with time := t, inbox := []}).seen := rfl

/-- The receive duty processes the last inbox entry: its messages end up in `seen` unless they are
of a future slot at the duty's time. -/
private theorem mem_receive_seen (L : Local ep p) (t : Time)
    {I : List (Object p.n × List (Item p.n × Nat))} {O o : Object p.n} {ds : List (Item p.n × Nat)}
    (hin : L.inbox = I ++ [(O, ds)]) (ho : o ∈ O.parts) (h : NeedsNoParent o)
    (hf : ¬ futureSlot {L with time := t} o) : o ∈ (act L (.receive t)).1.seen := by
  have ht : (I.foldl (fun u x => process u x.1 x.2) {L with time := t, inbox := []}).time = t :=
    (time_inv t).receive rfl fun _ _ _ _ => trivial
  rw [act_receive_seen, hin, List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact mem_process_seen _ ds ho h fun h' =>
    hf ((futureSlot_congr (L := {L with time := t}) ht o).mp h')

end Local

section Run

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

theorem localDuty_selected {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) (y : V) :
    r.2.ownKey y ∈ r.2.sel .localDuty := by
  have h : r.2.sel .localDuty = Finset.univ := hv.selValid .localDuty
  rw [h]
  exact Finset.mem_univ _

/-- At a delivery, each message of the delivered object is in `seen` at the next cut, unless it is
of a future slot at the delivery time. -/
theorem mem_seen_of_deliver {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {k : Nat} {y : V} {O : (Model.protoOf (epbsFamily ep) r.1).Object} {t : Time}
    (he : r.2.events[k]? = some (.deliver y O t)) {o : Object (Fintype.card V)}
    (ho : o ∈ O.parts) (h : NeedsNoParent (p := Model.pubOf r.1) o)
    (hf : ¬ futureSlot {Reads.atCut r y k with time := t} o) :
    o ∈ (Reads.atCut r y (k+1)).seen := by
  unfold Reads.atCut
  rw [r.2.stateBefore_succ he]
  simp only [Model.Run.step, Function.update_self]
  rw [r.2.deliver_eq]
  refine FGProjection.Calls.seen_releaseAll _ _ _ _ ?_
  change o ∈ (r.2.runDuties y _ [.receive t, .release]).1.st.seen
  rw (config := {transparency := .default}) [Model.Run.runDuties_cons]
  refine FGProjection.Calls.seen_runDuties _ _ _ _ ?_
  rw (config := {transparency := .default}) [Model.Run.dutyStep_eq]
  split
  · exact FGProjection.Calls.seen_releaseAll _ _ _ _ (mem_receive_seen _ t rfl ho h hf)
  · rename_i hsel; exact (hsel (localDuty_selected hv y)).elim

/-- An authentic AC message, itself carrying nothing, that a delivered object carries is
processed by a message call at the delivery or earlier, unless it is of a future slot at the
delivery time. -/
theorem msgCallAt_of_deliver {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {k : Nat} {y : V} {O : (Model.protoOf (epbsFamily ep) r.1).Object} {t : Time}
    (he : r.2.events[k]? = some (.deliver y O t)) {o : Object (Fintype.card V)}
    (ho : o ∈ O.parts) {m : Message (Fintype.card V)} (hm : o.msg = .data (.ac m))
    (ha : authentic o m) (hb : o.carried = []) :
    (∃ k' ≤ k, MsgCallAt r y k' m) ∨ futureSlot {Reads.atCut r y k with time := t} o := by
  refine or_iff_not_imp_right.mpr fun hf => ?_
  obtain ⟨k', hk', hc⟩ := msgCallAt_of_seen r y (mem_seen_of_deliver hv he ho (.ac hm) hf) hm ha hb
  exact ⟨k', Nat.lt_succ_iff.mp hk', hc⟩

end Run

end Consensus.EpbsGoldilocks

end

module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.PendingRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Receipt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Carried
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Blocked
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.IngestInd

public section

/-! # A received block item stays seen or queued until a restart

Once a node has ingested a block item object that is not of a future slot, the object is in the
node's `seen` list or queued (`Tracked`). Handlers only grow `seen`, and they remove a queued
entry only by retrying it, which marks it seen: a queued item is never of a later slot than the
clock (`SlotBound`), so the retry does not drop it as a future-slot object. Only a restart
clears the queue (`tracked_persist`). With `not_pending_of_ready`, a tracked child whose parent
is stored at an earlier slot with its payload ready is in `seen`. Stock Goldilocks has no
deferral queue. -/

namespace Consensus.EpbsGoldilocks.Family

open Wire

variable {ep : EpbsParams} {p : Model.Public}

/-- `x` is in `seen` or queued with some digests. -/
def Tracked (x : Object p.n) (L : Local ep p) : Prop :=
  x ∈ L.seen ∨ ∃ ds, (x, ds) ∈ L.pending

theorem Tracked.mono {x : Object p.n} {L U : Local ep p} (h : Tracked x L)
    (hs : L.seen ⊆ U.seen) (hq : L.pending ⊆ U.pending) : Tracked x U := by
  rcases h with h | ⟨ds, h⟩
  · exact Or.inl (hs h)
  · exact Or.inr ⟨ds, hq h⟩

/-- Every step of the node keeps a tracked item tracked, since a queued item is not of a later slot
than the clock. -/
theorem tracked_inv {x : Object p.n} {i : Item p.n} (hx : x.msg = .item i) :
    DutyInv (ep := ep) (p := p) AnyObj fun L => SlotBound L ∧ Tracked x L where
  own s h := ⟨slotBound_inv.own s h.1, by cases s <;> exact h.2⟩
  step {L U _} s h := by
    classical
    refine ⟨slotBound_inv.step s h.1, ?_⟩
    cases s with
    | defer o ds pd _ _ hpd => exact h.2.mono (fun _ h => h) fun q hq => (hpd q).mpr (.inl hq)
    | take o _ pd _ _ _ keep =>
      rcases h.2 with h | ⟨ds, h⟩
      · exact .inl (List.mem_cons_of_mem _ h)
      · exact (keep _ h).elim (fun h => .inr ⟨ds, h⟩) fun h => .inl (h ▸ List.mem_cons_self)
    | drop e hd =>
      rcases h.2 with h' | ⟨ds, h'⟩
      · exact .inl h'
      by_cases he : (x, ds) = e
      · subst he
        rcases hd with ⟨t, hf | ⟨m, hf⟩⟩ | hd | ⟨v, hv, -⟩ | ⟨v, hv, -⟩ | ⟨j, hj, hlt⟩
        · cases hx.symm.trans hf
        · cases hx.symm.trans hf
        · exact .inl hd
        · cases hx.symm.trans hv
        · cases hx.symm.trans hv
        · exact absurd ((slotBound_iff L).mp h.1 _ h' j hj) (not_le.mpr hlt)
      · exact .inr ⟨ds, (List.mem_erase_of_ne he).mpr h'⟩
    | _ => exact h.2
  pending _ _ _ := trivial

/-- **Ingesting an item that is not of a future slot tracks it.** -/
theorem tracked_ingest_self (L : Local ep p) {x : Object p.n} {i : Item p.n}
    (hx : x.msg = .item i) (hf : ¬ futureSlot L x) (ds : List (Item p.n × Nat)) :
    Tracked x (Family.ingest L x ds) := by
  have seen {l} : x ∈ x :: l := List.mem_cons_self
  rw [← CallLog.ingestLog_state L x ds .restart]
  refine CallLog.ingestLog_cases (Q := fun U _ => Tracked x U) ?_
    (fun _ _ _ h => .inr ⟨ds, (h _).mpr (.inr rfl)⟩) (fun _ _ => .inl seen)
    (fun _ _ _ _ _ _ => .inl seen) (fun _ _ _ _ _ _ _ => .inl seen)
    (fun _ _ _ _ _ _ _ _ => .inl seen)
  rintro (⟨t, h | ⟨m, h⟩⟩ | h | h)
  · cases hx.symm.trans h
  · cases hx.symm.trans h
  · exact .inl h
  · exact (hf h).elim

/-- **Processing an object tracks each of its item parts** not of a later slot than the clock. -/
theorem tracked_process_part {L : Local ep p} (hb : SlotBound L) {o x : Object p.n}
    {i : Item p.n} (hxo : x ∈ o.parts) (hx : x.msg = .item i)
    (hslot : i.slot ≤ (params L).slot L.time) (ds : List (Item p.n × Nat)) :
    Tracked x (Family.process L o ds) := by
  unfold Family.process
  have main : ∀ (l : List (Object p.n)) (U : Local ep p), SlotBound U → U.time = L.time →
      x ∈ l ∨ Tracked x U → Tracked x (l.foldl (fun u y =>
        let v := Family.release (Family.ingest u y ds)
        Family.retry v.pending.length v) U) := by
    intro l
    induction l with
    | nil => exact fun _ _ _ h => h.resolve_left List.not_mem_nil
    | cons y l ih =>
      intro U hU ht hm
      have step {I : Local ep p → Prop} (hI : LocalInv AnyObj I)
          (h : I (Family.ingest U y ds)) :=
        hI.retry (Family.release (Family.ingest U y ds)).pending.length (hI.release h)
      refine ih _ (step slotBound_inv.toLocalInv (slotBound_inv.ingest hU trivial))
        (((retry_seen_sub_time _ _).2.trans
          ((release_time _).trans (ingest_time _ _ _))).trans ht) ?_
      have track (h : Tracked x (Family.ingest U y ds)) :=
        (step (tracked_inv hx).toLocalInv ⟨slotBound_inv.ingest hU trivial, h⟩).2
      rcases hm with hm | hm
      · rcases List.mem_cons.mp hm with rfl | hm
        · refine .inr (track (tracked_ingest_self U hx ?_ ds))
          rintro (⟨v, hv, -⟩ | ⟨v, hv, -⟩ | ⟨j, hj, hlt⟩)
          · cases hx.symm.trans hv
          · cases hx.symm.trans hv
          · cases hx.symm.trans hj
            rw [ht] at hlt
            exact absurd hslot (not_le.mpr hlt)
        · exact .inl hm
      · exact .inr (track ((tracked_inv hx).ingest ⟨hU, hm⟩ trivial).2)
  exact main _ _ (slotBound_inv.note hb _ _) rfl (.inl (List.mem_reverse.mpr hxo))

/-! ## Engine steps -/

section Engine

variable {V : Type} [Fintype V] {E : Env V} (ρ : Model.Run (epbsFamily ep) E)

/-- The clock, the queue bound and tracking of `x`. -/
def TrackQ (x : Object (Model.pubOf E).n) (t : Time) (L : Local ep (Model.pubOf E)) : Prop :=
  L.time = t ∧ SlotBound L ∧ Tracked x L

theorem TrackQ.recordOwn {x : Object (Model.pubOf E).n} {i : Item (Model.pubOf E).n}
    (hx : x.msg = .item i) {t : Time} {L : Local ep (Model.pubOf E)} (h : TrackQ x t L) (o ds) :
    TrackQ x t (Family.recordOwn L o ds) :=
  ⟨(recordOwn_time L o ds).trans h.1, (tracked_inv hx).recordOwn h.2 trivial⟩

theorem TrackQ.act {x : Object (Model.pubOf E).n} {i : Item (Model.pubOf E).n}
    (hx : x.msg = .item i) {t : Time} {L : Local ep (Model.pubOf E)} (h : TrackQ x t L)
    (d : Duty) (hd : ∀ u, d = .receive u → u = t) : TrackQ x t (Family.act L d).1 := by
  have hd' : ∀ u, d = .receive u → SlotBoundAt L u := by
    intro u hu
    obtain rfl := hd u hu
    rw [← h.1]
    exact (slotBound_iff_at L).mp h.2.1
  refine ⟨?_, (tracked_inv hx).act_state (fun _ h => ⟨h.1.of_eq rfl rfl, h.2⟩) h.2 d
    fun u hu => ⟨⟨(hd' u hu).receive_start, h.2.2⟩, fun _ _ _ _ => trivial⟩⟩
  rw [act_time]
  cases d with
  | receive u => exact hd u rfl
  | _ => exact h.1

/-- **A tick keeps an item tracked.** -/
theorem tick_tracked (nd : CallLog.EngineNode ep E) (y : V) (t : Time)
    {x : Object (Model.pubOf E).n} {i : Item (Model.pubOf E).n} (hx : x.msg = .item i)
    (hb : SlotBoundAt nd.st t) (h : Tracked x nd.st) : Tracked x (ρ.tick nd y t).1.st := by
  cases hw : E.awake y t
  · rw [ρ.tick_of_asleep nd y t hw]
    exact h
  rw [ρ.tick_of_awake nd y t hw]
  refine (releaseAll_pres ρ (TrackQ x t) _ _ _ ?_
    (fun c _ L hL => hL.recordOwn hx _ _)).2.2
  refine runDuties_pres ρ (TrackQ x t) y _ _ ⟨rfl, hb.clock _, h⟩ fun d hd nd' hq => ?_
  exact dutyStep_pres ρ (TrackQ x t) y nd' d hq
    (hq.act hx d fun u hu => tick_receive_time (hu ▸ hd))
    (fun c _ L hL => hL.recordOwn hx _ _)

/-- **A delivery keeps an item tracked.** -/
theorem deliver_tracked (nd : CallLog.EngineNode ep E) (y : V)
    (o : (Model.protoOf (epbsFamily ep) E).Object) (t : Time)
    (hsel : ρ.ownKey y ∈ ρ.sel .localDuty)
    {x : Object (Model.pubOf E).n} {i : Item (Model.pubOf E).n} (hx : x.msg = .item i)
    (hb : SlotBoundAt nd.st t)
    (h : Tracked x nd.st ∨ (x ∈ o.parts ∧ i.slot ≤ (params nd.st).slot t)) :
    TrackQ x t (ρ.deliver nd y o t).1.st := by
  rw [ρ.deliver_eq nd y o t]
  refine releaseAll_pres ρ (TrackQ x t) _ _ _ ?_ (fun c _ L hL => hL.recordOwn hx _ _)
  rw (config := {transparency := .default}) [Model.Run.runDuties_cons, Model.Run.runDuties_cons]
  generalize hS : (⟨(Model.protoOf (epbsFamily ep) E).process nd.st o
    (Model.digests ρ.hash o), nd.seen ++ [o]⟩ : CallLog.EngineNode ep E) = S
  have hS0 : (Tracked x S.st ∨ (x ∈ o.parts ∧ i.slot ≤ (params S.st).slot t)) ∧
      SlotBoundAt S.st t ∧ S.st.inbox = nd.st.inbox ++ ([(o, Model.digests ρ.hash o)] :
        List (Object (Model.pubOf E).n × List (Item (Model.pubOf E).n × Nat))) := by
    subst hS; exact ⟨h, hb.of_sub (List.Subset.refl _), rfl⟩
  have h₁ : TrackQ x t (ρ.dutyStep y S (.receive t)).1.st := by
    refine dutyStep_of_selected ρ (TrackQ x t) y S _ hsel ?_
      (fun c _ L hL => hL.recordOwn hx _ _)
    refine ⟨act_time _ _, SlotBound.act_receive hS0.2.1, ?_⟩
    let S₀ : Local ep (Model.pubOf E) := {S.st with time := t, inbox := []}
    have hb₀ : SlotBound S₀ := hS0.2.1.receive_start
    have : Tracked x (S.st.inbox.foldl (fun u e => Family.process u e.1 e.2) S₀) := by
      rcases hS0.1 with h' | ⟨hxo, hsl⟩
      · exact ((tracked_inv hx).receive (L := S₀) ⟨hb₀, h'⟩ fun _ _ _ _ => trivial).2
      · have ht : (nd.st.inbox.foldl (fun u e => Family.process u e.1 e.2) S₀).time = t :=
          foldl_process_time _ _
        rw [hS0.2.2, List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact tracked_process_part (slotBound_inv.receive hb₀ fun _ _ _ _ => trivial) hxo hx
          (by rw [ht]; exact hsl) _
    exact this
  change TrackQ x t (ρ.dutyStep y (ρ.dutyStep y S (.receive t)).1 .release).1.st
  exact dutyStep_pres ρ (TrackQ x t) y _ _ h₁ (h₁.act hx _ fun u hu => by cases hu)
    (fun c _ L hL => hL.recordOwn hx _ _)

end Engine

section Run

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **A delivered object's item parts are tracked after the delivery**, unless of a later slot. -/
theorem tracked_of_deliver {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {y : V} {k : Nat} {O : (Model.protoOf (epbsFamily ep) r.1).Object} {t : Time}
    (he : r.2.events[k]? = some (.deliver y O t)) {x : Object (Fintype.card V)}
    {i : Item (Fintype.card V)} (hx : x.msg = .item i) (hxo : x ∈ O.parts)
    (hslot : i.slot ≤ (params (Reads.atCut r y k)).slot t) :
    Tracked x (Reads.atCut r y (k + 1)) := by
  have hb := (pendingOK_atCut hv y k).2 k le_rfl _ he
  unfold Reads.atCut at hb hslot ⊢
  rw [r.2.stateBefore_succ he]
  simp only [Model.Run.step, Function.update_self]
  exact (deliver_tracked r.2 _ y O t (localDuty_selected hv y) hx hb (Or.inr ⟨hxo, hslot⟩)).2.2

/-- **A tracked item stays tracked until the node restarts.** -/
theorem tracked_persist {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) (y : V)
    {x : Object (Fintype.card V)} {i : Item (Fintype.card V)} (hx : x.msg = .item i)
    {c c' : Nat} (hcc : c ≤ c') (hT : Tracked x (Reads.atCut r y c))
    (hnr : ∀ l, c ≤ l → l < c' → ∀ t, r.2.events[l]? ≠ some (.restart y t)) :
    Tracked x (Reads.atCut r y c') := by
  induction c', hcc using Nat.le_induction with
  | base => exact hT
  | succ k hck ih =>
    have ih := ih (fun l h1 h2 => hnr l h1 (by omega))
    have hsel := localDuty_selected hv y
    have hb := (pendingOK_atCut hv y k).2 k le_rfl
    unfold Reads.atCut at ih hb ⊢
    cases he : r.2.events[k]? with
    | none =>
      have hw : r.2.stateBefore (k + 1) = r.2.stateBefore k := by
        simp [Model.Run.stateBefore, List.take_add_one, he]
      rw [hw]
      exact ih
    | some e =>
      rw [r.2.stateBefore_succ he]
      cases e with
      | tick v t =>
        by_cases hy : y = v
        · subst hy
          simp only [Model.Run.step, Function.update_self]
          exact tick_tracked r.2 _ y t hx (hb _ he) ih
        · simpa only [Model.Run.step, Function.update_of_ne hy] using ih
      | deliver v o t =>
        by_cases hy : y = v
        · subst hy
          simp only [Model.Run.step, Function.update_self]
          exact (deliver_tracked r.2 _ y o t hsel hx (hb _ he) (Or.inl ih)).2.2
        · simpa only [Model.Run.step, Function.update_of_ne hy] using ih
      | restart v t =>
        by_cases hy : y = v
        · subst hy
          exact absurd he (hnr k hck (Nat.lt_succ_self k) t)
        · simpa only [Model.Run.step, Function.update_of_ne hy] using ih

/-- **A tracked child whose parent is stored at an earlier slot, with its payload ready when the
child binds it, is seen.** -/
theorem seen_of_tracked_ready {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (y : V) (k : Nat) {x : Object (Fintype.card V)} {i : Item (Fintype.card V)}
    (hx : x.msg = .item i) (hT : Tracked x (Reads.atCut r y k)) {P : Beacon (Fintype.card V)}
    (hP : (Reads.atCut r y k).node.fg.blocks (parentRoot ep.genesisRoot i.parent) = some P)
    (hslot : P.slot < i.slot)
    (hready : i.header.parentPayload = some P.acPayload.bid.digest →
      ReadyPayload P (Reads.atCut r y k).node.ac.holds (Reads.atCut r y k).node.ac.sampled id) :
    x ∈ (Reads.atCut r y k).seen := by
  rcases hT with h | ⟨ds, hds⟩
  · exact h
  · exact absurd hds (not_pending_of_ready hv y k hx hP hslot hready)

end Run

end Consensus.EpbsGoldilocks.Family

end

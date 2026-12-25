module
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.HeldSteps
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.AttsSeen
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Receipt
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SeenLogFG
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.IngestInd
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogStep
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LocalStep

public section

/-! # A held FG attestation was processed by an attestation call

The FG twin of `Receipt` and `SeenCall`. Ingestion never drops an FG attestation as of a future
slot or for a missing dependency, so an FG attestation delivered to a node, or released by the
node itself (through `recordOwn`), is in its `seen` list after the event; a signed, well-formed
FG attestation in `seen` was processed by an `attestation` call at an earlier event
(`attCallAt_of_seen`). -/

namespace Consensus.EpbsGoldilocks

open Family Wire FGProjection.Calls

section Engine

variable {ep : EpbsParams} {V : Type} [Fintype V] {E : Env V} (ρ : Model.Run (epbsFamily ep) E)

/-- Every FG attestation of the released objects is in the node's `seen`. -/
private def FGSeen (r : CallLog.EngineNode ep E × List (Model.protoOf (epbsFamily ep) E).Object) :
    Prop :=
  ∀ c ∈ r.2, ∀ a, c.msg = .data (.fg a) → c ∈ r.1.st.seen

variable {ρ}

private theorem FGSeen.append {nd nd' : CallLog.EngineNode ep E} {cs cs'} (h : FGSeen (nd, cs))
    (h' : FGSeen (nd', cs')) (hs : nd.st.seen ⊆ nd'.st.seen) : FGSeen (nd', cs ++ cs') :=
  fun c hc a hm => (List.mem_append.mp hc).elim (fun hc => hs (h c hc a hm)) fun hc => h' c hc a hm

variable (ρ)

private theorem fgSeen_releaseAll (k) (cs) (nd : CallLog.EngineNode ep E) :
    FGSeen (Model.releaseAll _ ρ.hash k nd cs) := by
  classical
  induction cs generalizing nd with
  | nil => intro c hc; cases hc
  | cons c cs ih =>
    unfold Model.releaseAll
    dsimp only
    split
    · intro c' hc a hm
      rcases List.mem_cons.mp hc with rfl | hc
      · exact seen_releaseAll ρ _ _ _ (seen_recordOwn_of_ingest (mem_ingest_seen _ _ (.fg hm)
          (CallLog.not_futureSlot_of_fg hm)))
      · exact ih _ c' hc a hm
    · exact ih nd

private theorem fgSeen_runDuties (y : V) (ds : List Duty) (nd : CallLog.EngineNode ep E) :
    FGSeen (ρ.runDuties y nd ds) := by
  induction ds generalizing nd with
  | nil => intro c hc; cases hc
  | cons d ds ih =>
    rw (config := {transparency := .default}) [Model.Run.runDuties_cons]
    refine FGSeen.append (nd := (ρ.dutyStep y nd d).1) ?_ (ih _) (seen_runDuties ρ _ _ _)
    rw (config := {transparency := .default}) [Model.Run.dutyStep_eq]
    split
    · exact fgSeen_releaseAll ρ _ _ _
    · intro c hc; cases hc

/-- Every FG attestation a tick releases is in the node's `seen` after the tick. -/
private theorem tick_released_seen_fg (nd : CallLog.EngineNode ep E) (y : V) (t : Time) :
    FGSeen (ρ.tick nd y t) := by
  unfold Model.Run.tick
  dsimp only
  split
  · exact (fgSeen_runDuties ρ y _ _).append (fgSeen_releaseAll ρ _ _ _) (seen_releaseAll ρ _ _ _)
  · intro c hc; cases hc

/-- Every FG attestation a delivery releases is in the node's `seen` after the delivery. -/
private theorem deliver_released_seen_fg (nd : CallLog.EngineNode ep E) (y : V) (O) (t : Time) :
    FGSeen (ρ.deliver nd y O t) :=
  (fgSeen_runDuties ρ y _ _).append (fgSeen_releaseAll ρ _ _ _) (seen_releaseAll ρ _ _ _)

end Engine

section Run

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- An FG attestation released by a node is in its `seen` after the event. -/
theorem mem_seen_of_release_fg (r : (epbsSystem ep V).Run) {y : V} {k : Nat} {t : Time}
    (hs : r.2.SendsAt y k t) {O : (Model.protoOf (epbsFamily ep) r.1).Object}
    (hO : O ∈ r.2.releasesAt k) {a : Goldilocks.FG.Att (Fintype.card V)}
    (hm : O.msg = .data (.fg a)) : O ∈ (Reads.atCut r y (k+1)).seen := by
  unfold Reads.atCut
  rcases hs with he | ⟨o, he⟩ <;> simp only [Model.Run.releasesAt, he] at hO <;>
    rw [r.2.stateBefore_succ he] <;> simp only [Model.Run.step, Function.update_self]
  · exact tick_released_seen_fg r.2 _ y t O hO a hm
  · exact deliver_released_seen_fg r.2 _ y o t O hO a hm

/-- A signed, well-formed FG attestation that carries nothing, in `seen` at cut `k`, was
processed by an attestation call before `k`. -/
theorem attCallAt_of_seen (r : (epbsSystem ep V).Run) (y : V) {k : Nat}
    {o : Object (Fintype.card V)} (ho : o ∈ (Reads.atCut r y k).seen)
    {a : Goldilocks.FG.Att (Fintype.card V)} (hm : o.msg = .data (.fg a))
    (ha : o.auth = .signed a.val .fg) (hb : o.carried = []) (hw : a.WellFormed) :
    ∃ k' < k, AttCallAt r y k' a := by
  induction k with
  | zero => exact absurd ho List.not_mem_nil
  | succ k ih =>
    by_cases hk : o ∈ (Reads.atCut r y k).seen
    · obtain ⟨k', hk', h⟩ := ih hk
      exact ⟨k', Nat.lt_succ_of_lt hk', h⟩
    · obtain ⟨e, he, hc⟩ :=
        (CallLog.handled_of_seen ho hk).attestation a hm ha hw hb
      exact ⟨k, Nat.lt_succ_self k, lt_length_of_mem_eventLog he, e, he, hc⟩

/-- Delivered FG parts enter `seen` directly. An own release is either ingested itself or
carries only parts of earlier engine objects, by the release guard. -/
private theorem held_fg_seen {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (y : V) (k : Nat) :
    let ok := fun o : Object (Fintype.card V) => ∀ a, o.msg = .data (.fg a) →
      o ∈ (Reads.atCut r y k).seen
    Held ok (Reads.atCut r y k) ∧ ∀ x ∈ (r.2.stateBefore k y).seen, AllParts ok x := by
  induction k with
  | zero =>
    refine ⟨held_iff.mpr ⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> intro _ h <;> cases h
  | succ k ih =>
    unfold Reads.atCut at ih ⊢
    cases he : r.2.events[k]? with
    | none =>
      have hw : r.2.stateBefore (k + 1) = r.2.stateBefore k := by
        simp [Model.Run.stateBefore, List.take_add_one, he]
      rwa [hw]
    | some e =>
      rw [r.2.stateBefore_succ he]
      by_cases hy : e.node = y
      swap
      · cases e <;> simp only [Model.Event.node] at hy <;>
          rw [Model.Run.step, Function.update_of_ne (Ne.symm hy)] <;> exact ih
      obtain ⟨h, hs⟩ := ih
      cases e with
      | tick v t =>
        change v = y at hy
        subst v
        simp only [Model.Run.step, Function.update_self]
        have sub := seen_tick r.2 (r.2.stateBefore k y) y t
        have H := held_tick r.2 (r.2.stateBefore k y) y t
          (h.mono fun _ hx a ha => sub (hx a ha))
          (fun x hx => (hs x hx).mono fun _ hz a ha => sub (hz a ha))
          (tick_released_seen_fg r.2 _ y t)
        exact ⟨H.1, H.2.1⟩
      | deliver v o t =>
        change v = y at hy
        subst v
        have hseen {x} := mem_seen_of_deliver hv he (o := x)
        unfold Reads.atCut at hseen
        rw [r.2.stateBefore_succ he] at hseen
        simp only [Model.Run.step, Function.update_self] at hseen
        simp only [Model.Run.step, Function.update_self]
        have sub := seen_deliver r.2 (r.2.stateBefore k y) y o t
        have H := held_deliver r.2 (r.2.stateBefore k y) y o t
          (h.mono fun _ hx a ha => sub (hx a ha))
          (fun x hx => (hs x hx).mono fun _ hz a ha => sub (hz a ha))
          (allParts_iff.mpr fun _ hx _ hm =>
            hseen hx (.fg hm) (CallLog.not_futureSlot_of_fg hm))
          (deliver_released_seen_fg r.2 _ y o t)
        exact ⟨H.1, H.2.1⟩
      | restart v t =>
        change v = y at hy
        subst v
        simp only [Model.Run.step, Function.update_self]
        exact ⟨held_restore _ _ _ h, hs⟩

/-- Every pooled vote has its canonical bare object in the local seen list. -/
theorem pooled_att_seen {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (y : V) (k : Nat) {a : Goldilocks.FG.Att (Fintype.card V)}
    (ha : a ∈ (Reads.atCut r y k).node.fg.atts) : attObj a ∈ (Reads.atCut r y k).seen := by
  obtain ⟨-, z, hz, hp⟩ := (attOk_iff _ _).mp ((attsSeen_iff _).mp (attsSeen_atCut r y k) a ha)
  exact (allParts_iff.mp ((held_iff.mp (held_fg_seen hv y k).1).1 z hz)) _ hp a rfl

end Run

end Consensus.EpbsGoldilocks

end

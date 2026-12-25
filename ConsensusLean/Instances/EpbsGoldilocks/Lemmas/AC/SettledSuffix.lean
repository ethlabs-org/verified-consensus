module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledRecord
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Pending

/-! # The final suffix of an event

A duty that drains the outbox and the forwards of a good, quiet node whose queued items are blocked
leaves a final node, on which every drained candidate is safe (`drain_final`). The records of such
candidates keep it final (`Final.releaseAll`); in particular they queue nothing. -/

public section

namespace Consensus.EpbsGoldilocks.Family

open Wire Model

variable {ep : EpbsParams} {p : Model.Public}

/-- **The records of candidates that are safe on a final node** keep the node final. -/
theorem Final.releaseAll {V : Type} [Fintype V] [DecidableEq V] (r : (epbsSystem ep V).Run)
    (v : V) {s : Nat} {nd : Model.Node (protoOf (epbsFamily ep) r.1)}
    {cs : List (Object (Fintype.card V))} (h : Final s nd.st)
    (hc : ∀ c ∈ cs, FinalCand nd.st c.msg) :
    let U := (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd cs).1.st
    Final s U ∧ U.atTick = nd.st.atTick :=
  have h := releaseAll_invariant_digests r v (fun L => Final s L ∧ KeepsSett nd.st L) nd cs
    (fun L o ho ⟨hF, hK⟩ =>
      have h := hF.record ((hc o (releaseAll_subset _ _ _ _ o ho)).mono hK) _
      ⟨h.1, hK.trans h.2⟩) ⟨h, SameReads.mono {}, id, rfl⟩
  ⟨h.1, h.2.atTick⟩

/-- A forwarding wrapper is safe on a final node. -/
private theorem finalCand_forward (L : Local ep p) (f : Forward p.n) :
    FinalCand L (forwardCandidate f).1 := by
  obtain ⟨t, _ | m, cs⟩ := f <;> exact ⟨nofun, nofun, nofun⟩

/-- **A drain of a good, quiet node with a blocked queue** leaves a final node, on which the drained
candidates are safe. -/
theorem drain_final {s : Nat} {U : Local ep p} (hg : Good U) (hI : InSlot s U)
    (hq : QuietRelease U) (hp : U.atTick = false → ∀ e ∈ U.pending,
      missingDependency U e.1 ∨ Refused U e.1) :
    let D : Local ep p := { U with outbox := [], forwards := [] }
    Final s D ∧ ∀ c ∈ U.outbox ++ U.forwards.map forwardCandidate, FinalCand D c.1 := by
  intro D
  refine ⟨⟨⟨⟨⟨hI.chain, hI.headers.keep⟩, hI.slot, hI.locks, hI.items⟩, rfl,
    SameReads.quiet {} hq, List.forall_mem_nil _⟩, fun ha e he =>
      hI.blocked (U := D) rfl (fun _ => .inl) (fun _ => .inl) he (hp ha e he)⟩,
    List.forall_mem_append.mpr ⟨fun c hc =>
      ((hg.safe c hc).mono (U := D) (SameReads.mono {}) (SameReads.sett {})).final, fun c hc => ?_⟩⟩
  obtain ⟨f, -, rfl⟩ := List.mem_map.mp hc
  exact finalCand_forward D f

/-- **A retry from a quiet node ends quiet.** -/
private theorem retry_quiet (k : Nat) {L : Local ep p} (hs : Stored L) (hq : QuietRelease L) :
    QuietRelease (retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact hq
  | succ k ih =>
    unfold Family.retry
    split
    · exact hq
    · rename_i e _
      have h := stored_inv.ingest (L := { L with pending := L.pending.erase e }) (o := e.1)
        (ds := e.2) ⟨hs.chain, hs.headers.keep⟩ trivial
      exact ih (stored_inv.release h) (release_step h.headers).1

/-- **A processed object ends quiet with every queued item blocked.** -/
private theorem process_final {L : Local ep p} (hs : Stored L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) :
    QuietRelease (process L o ds) ∧ PendingBlocked (process L o ds) := by
  obtain ⟨l, x, hl⟩ : ∃ l x, o.parts.reverse = l ++ [x] := by
    rcases List.eq_nil_or_concat o.parts.reverse with h | ⟨l, x, h⟩
    · rw [Obj.parts_eq] at h; simp at h
    · exact ⟨l, x, by rw [h, List.concat_eq_append]⟩
  unfold process
  rw [hl, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hu : Stored (l.foldl (fun u x =>
      let v := release (ingest u x ds)
      retry v.pending.length v) (noteProposals L o.parts ds)) :=
    List.foldlRecOn (motive := Stored) _ _ (stored_inv.note hs _ _) fun U hU x _ =>
      stored_inv.retry _ (stored_inv.release (stored_inv.ingest hU trivial))
  have h := stored_inv.ingest (o := x) (ds := ds) hu trivial
  exact ⟨retry_quiet _ (stored_inv.release h) (release_step h.headers).1, retry_blocked _ _ le_rfl⟩

/-- **The receive duty of a delivery** leaves a final node with safe candidates. -/
theorem receive_final {s : Nat} {L : Local ep p} {o : Object p.n} {ds : List (Item p.n × Nat)}
    {t : Time} (h : Idle s { L with time := t }) (hin : L.inbox = [(o, ds)]) :
    Final s (act L (.receive t)).1 ∧
      ∀ c ∈ (act L (.receive t)).2, FinalCand (act L (.receive t)).1 c.1 := by
  let P : Local ep p := { L with time := t, inbox := [] }
  have hP : InSlot s P := ⟨⟨h.chain, h.headers.keep⟩, h.slot, h.locks, h.items⟩
  obtain ⟨hq, hb⟩ := process_final hP.toStored o ds
  have hact : act L (.receive t) = ({ process P o ds with outbox := [], forwards := [] },
      (process P o ds).outbox ++ (process P o ds).forwards.map forwardCandidate) := by
    unfold act; dsimp only; rw [hin]; rfl
  rw [hact]
  exact drain_final (good_process hP.toStored (SameReads.quiet {} h.quiet) h.outbox o ds)
    ((inSlot_inv s).process hP fun _ _ => trivial) hq fun _ e he =>
      .inl ((pendingBlocked_iff _).mp hb e he)

/-- **A release duty on a good node** leaves a final node with safe candidates. -/
theorem release_final {s : Nat} {L : Local ep p} (h : InSlot s L) (hg : Good L)
    (hp : L.atTick = false → ∀ e ∈ L.pending, missingDependency L e.1 ∨ Refused L e.1) :
    Final s (act L .release).1 ∧ ∀ c ∈ (act L .release).2, FinalCand (act L .release).1 c.1 := by
  have hs := release_step h.headers
  refine drain_final (U := release L) (hs.2 hg) ((inSlot_inv s).release h) hs.1 fun ha e he => ?_
  rw [release_pending] at he
  exact h.blocked (by rw [release_node]) (fun _ hP => .inl (release_node L ▸ hP))
    (fun _ hP => .inl (release_node L ▸ hP)) he (hp ((release_fields L).2.2.2 ▸ ha) e he)

/-- **A retry duty on a final node** leaves a final node with safe candidates. -/
theorem retry_final {s : Nat} {L : Local ep p} (h : Final s L) (hg : Good L) :
    Final s (act L .retry).1 ∧ ∀ c ∈ (act L .retry).2, FinalCand (act L .retry).1 c.1 :=
  drain_final (U := retry L.pending.length L) (hg.retry h.toStored _)
    ((inSlot_inv s).retry _ h.toInSlot) (retry_quiet _ h.toStored h.quiet) fun _ e he =>
      .inl ((pendingBlocked_iff _).mp (retry_blocked _ _ le_rfl) e he)

end Consensus.EpbsGoldilocks.Family

end

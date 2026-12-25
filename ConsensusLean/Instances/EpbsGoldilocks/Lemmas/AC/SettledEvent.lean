module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledSuffix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields

/-! # The duties of a tick before its release

At a tick, the clock, proposal, offer and receive duties and their records keep a node good, in its
slot, with an empty inbox (`Pre`). They send no item, except the proposal. -/

public section

namespace Consensus.EpbsGoldilocks.Family

open Wire Model

variable {ep : EpbsParams} {p : Model.Public}

/-- The state of a tick at `t` before its release duty. -/
structure Pre (s : Nat) (t : Time) (L : Local ep p) : Prop extends InSlot s L where
  good : Good L
  time : L.time = t
  inbox : L.inbox = []
  atTick : L.atTick = true

/-- A final node is good. -/
theorem Final.good {s : Nat} {L : Local ep p} (h : Final s L) : Good L :=
  ⟨.inl h.quiet, fun c hc => by rw [h.outbox] at hc; cases hc⟩

theorem Pre.record {s : Nat} {t : Time} {L : Local ep p} (h : Pre s t L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) (hg : Good (noteProposals L [o] ds)) :
    Pre s t (recordOwn L o ds) := by
  obtain ⟨h1, h2, h3⟩ := LocalInv.recordAny (o := o) (ds := ds) (L := L)
    (I := fun U : Local ep p => U.time = t ∧ U.inbox = [] ∧ U.atTick = true)
    ⟨fun s h => by cases s <;> exact h, fun _ _ _ => trivial⟩ ⟨h.time, h.inbox, h.atTick⟩
  exact ⟨(inSlot_inv s).recordAny h.toInSlot, good_recordOwn h.toStored o ds hg, h1, h2, h3⟩

/-- What a duty before the release leaves: the state `Pre`, and candidates that are no items. -/
def PreAct (s : Nat) (t : Time) (a : Local ep p × List (Candidate p.n)) : Prop :=
  Pre s t a.1 ∧ ∀ c ∈ a.2, ∀ i, c.1 ≠ .item i

/-- **A duty that sends no item** and leaves `Pre` leaves it after its records. -/
theorem Pre.duty {V : Type} [Fintype V] [DecidableEq V] (r : (epbsSystem ep V).Run) (v : V)
    {s : Nat} {t : Time} {nd : Model.Node (protoOf (epbsFamily ep) r.1)} {d : Duty}
    (h : Pre s t nd.st) (hact : PreAct s t (Family.act nd.st d)) :
    Pre s t (r.2.dutyStep v nd d).1.st := by
  rw (config := { transparency := .default }) [r.2.dutyStep_msgs]
  split
  · refine releaseAll_invariant_digests r v (Pre s t) _ _ (fun L o ho hL => ?_) hact.1
    have hn := noteProposals_of_not_item L o (digests r.2.hash o) fun i => by
      obtain ⟨m, cs, hmc, -, -, rfl⟩ := r.2.mem_signedMsgs.mp (releaseAll_subset _ _ _ _ o ho)
      exact hact.2 _ hmc i
    exact hL.record o _ (hn.symm ▸ hL.good)
  · exact h

/-- What a good node drains is no item. -/
private theorem drained_not_item {U : Local ep p} (h : ∀ c ∈ U.outbox, ∀ i, c.1 ≠ .item i) :
    ∀ c ∈ U.outbox ++ U.forwards.map forwardCandidate, ∀ i, c.1 ≠ .item i := by
  refine List.forall_mem_append.mpr ⟨h, fun c hc => ?_⟩
  obtain ⟨⟨t, _ | m, cs⟩, -, rfl⟩ := List.mem_map.mp hc <;> exact nofun

/-- **The tick duty.** -/
theorem Pre.tick {s : Nat} {t : Time} {L : Local ep p} (h : Pre s t L) :
    PreAct s t (act L (.tick t)) := by
  have hS := stored_inv.own (.tick L t) h.toStored
  have hac : (act L (.tick t)).1.node.ac =
      (AC.tick (params L) (eraseState L.node.ac) (acFrame L) t L.key).1 := rfl
  rw [h.headers.eraseState_eq] at hac
  refine ⟨⟨⟨⟨hS.chain, hS.headers.keep⟩, h.slot,
    AC.lockSlot_acCall h.chain h.locks _ (h.time ▸ h.slot.le) _, h.items⟩,
    ⟨?_, List.forall_mem_nil _⟩,
      h.time, h.inbox, h.atTick⟩, drained_not_item fun c hc i => ?_⟩
  · rcases AC.tick_cases (sp := params L) L.node.ac (acFrame L) t L.key with e | e
    · have hs : SameReads L (act L (.tick t)).1 :=
        { ac := by rw [hac, e]; exact AC.walkAgree_refl _ }
      exact h.good.release.imp hs.quiet hs.sett
    · rw [← hac] at e
      refine .inr (AC.settled_iff.mpr (.inl ?_))
      change AC.HeadIdle (sp := params L) _ L.time
      rwa [h.time]
  · rcases mem_publish_outbox hc with hc | ⟨l, -, e, -, he⟩
    · exact (h.good.safe c hc).final.item i
    · rw [he]
      exact nofun

/-- **The offer duty past the HEAD deadline.** -/
theorem Pre.offer {s : Nat} {t : Time} {L : Local ep p} (h : Pre s t L)
    (hd : (params L).ts ((params L).slot t) + (params L).Δ < t) (s' : Nat) :
    PreAct s t (act L (.offer s')) := by
  rw [← h.time] at hd
  unfold act
  dsimp only
  split
  · refine ⟨⟨⟨⟨h.chain, h.headers.keep⟩, h.slot, h.locks, h.items⟩,
      ⟨.inr (AC.settled_iff.mpr (.inl (AC.headIdle_iff.mpr (.inr (.inr hd))))), fun c hc => ?_⟩,
      h.time, h.inbox, h.atTick⟩, List.forall_mem_singleton.mpr nofun⟩
    exact (h.good.safe c hc).mono {} fun h => h
  · exact ⟨h, List.forall_mem_nil _⟩

/-- **The receive duty of a tick**, with its empty inbox. -/
theorem Pre.receive {s : Nat} {t : Time} {L : Local ep p} (h : Pre s t L) :
    PreAct s t (act L (.receive t)) := by
  obtain rfl := h.time
  unfold act
  dsimp only
  rw [h.inbox]
  exact ⟨⟨⟨⟨h.chain, h.headers.keep⟩, h.slot, h.locks, h.items⟩,
    h.good.same {} (List.nil_subset _), rfl, rfl, h.atTick⟩,
    drained_not_item fun c hc => (h.good.safe c hc).final.item⟩

/-- **The proposal duty on a final node** keeps its release quiet and its outbox empty. -/
theorem Pre.propose {s : Nat} {t : Time} {L : Local ep p} (h : Pre s t L) (hF : Final s L)
    (s' : Nat) : let U := (act L (.propose s')).1
    Pre s t U ∧ QuietRelease U ∧ U.outbox = [] := by
  have hU : (act L (.propose s')).1 =
      { L with node := (Goldilocks.Node.acProposal L.node L.time).1 } := by
    unfold act
    dsimp only
    split <;> rfl
  obtain ⟨qs, hq, -⟩ := AC.proposal_eq (params L) (A := eraseState L.node.ac) (Φ := acFrame L)
    (t := L.time)
  have hac : (Goldilocks.Node.acProposal L.node L.time).1.ac =
      { L.node.ac with tallies := qs ++ L.node.ac.tallies } := by
    refine hq.trans ?_
    rw [h.headers.eraseState_eq]
  obtain ⟨hs, hI⟩ := h.setNode (nd := (Goldilocks.Node.acProposal L.node L.time).1) rfl hac
  dsimp only
  rw [hU]
  exact ⟨⟨hI, h.good.same hs, h.time, h.inbox, h.atTick⟩, hs.quiet hF.quiet, hF.outbox⟩

end Consensus.EpbsGoldilocks.Family

end

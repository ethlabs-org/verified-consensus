module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledRun
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Spec.Reads
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Attest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields

/-! # Empty outboxes at every cut

Every node of an ePBS run has an empty outbox at every event cut, and its release step is quiet
there: an event ends final (`tick_final`, `deliver_final`), a restart empties the outbox and the
HEAD pool, and a quiet release stays quiet at a later clock (in the same slot eligibility only
shrinks; in a later slot the node holds no block of that slot). -/

public section

namespace Consensus.EpbsGoldilocks.Family

open Wire Model

variable {ep : EpbsParams} {p : Model.Public}

/-! ## Quiet releases at a later clock -/

/-- **A release is quiet** when the node holds no non-genesis block of the clock's slot. -/
theorem quiet_of_noBlock {L : Local ep p}
    (h : ∀ e ∈ L.node.ac.blocks, e.1.slot = (params L).slot L.time → e.1.parent = none) :
    QuietRelease L := by
  classical
  rw [quietRelease_iff]
  unfold Family.release
  dsimp only
  split
  · rfl
  · rename_i B hB
    exfalso
    split at hB
    · cases hB
    obtain ⟨hm1, hm2⟩ := List.mem_filter.mp (List.mem_of_find?_eq_some hB)
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm1
    simp only [Bool.and_eq_true, beq_iff_eq] at hm2
    obtain ⟨⟨-, hs⟩, hp⟩ := hm2
    rw [h e he hs] at hp
    cases hp

/-- **A quiet release stays quiet in the same slot** at a later clock, with the same bids, blocks
and fewer HEAD supporters. -/
theorem QuietRelease.later_same {L U : Local ep p} (h : QuietRelease L) (hk : U.key = L.key)
    (ht : L.time ≤ U.time) (hs : (params U).slot U.time = (params L).slot L.time)
    (hrel : U.released = L.released) (hoff : U.offered = L.offered)
    (hres : U.reservations = L.reservations) (hblk : U.node.ac.blocks = L.node.ac.blocks)
    (hsupp : (U.node.ac.headView (Goldilocks.Node.frame U.node) ((params L).slot L.time)
        ⊤).support ⊆
      (L.node.ac.headView (Goldilocks.Node.frame L.node) ((params L).slot L.time) ⊤).support) :
    QuietRelease U := by
  classical
  rw [quietRelease_iff] at h ⊢
  unfold Family.release at h ⊢
  dsimp only at h ⊢
  rw [hs, hblk, hk, hrel, hoff, hres]
  split
  · rfl
  · rename_i B hB
    exfalso
    split at h
    · rename_i hn
      split at hB
      · cases hB
      split at hn
      · contradiction
      have hm := List.mem_of_find?_eq_some hB
      have he := List.find?_some hB
      refine List.find?_eq_none.mp hn B hm ?_
      simp only [decide_eq_true_eq] at he ⊢
      split_ifs at he ⊢ with hp hea
      · exact he
      · exact ⟨he.1, he.2⟩
      · refine ⟨he.1, ht.trans he.2.1, he.2.2.trans ?_⟩
        exact Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset_filter _ hsupp))
    · have := congrArg List.length h
      simp at this

/-- **A quiet release stays quiet at a later clock**, with the same bids and blocks, fewer HEAD
supporters in the same slot, and held blocks of slot at most the earlier clock's. -/
theorem QuietRelease.later {L U : Local ep p} (h : QuietRelease L) (hk : U.key = L.key)
    (ht : L.time ≤ U.time) (hrel : U.released = L.released) (hoff : U.offered = L.offered)
    (hres : U.reservations = L.reservations) (hblk : U.node.ac.blocks = L.node.ac.blocks)
    (hsupp : (params U).slot U.time = (params L).slot L.time →
      (U.node.ac.headView (Goldilocks.Node.frame U.node) ((params L).slot L.time) ⊤).support ⊆
        (L.node.ac.headView (Goldilocks.Node.frame L.node) ((params L).slot L.time) ⊤).support)
    (hB : ∀ e ∈ L.node.ac.blocks, e.1.slot ≤ (params L).slot L.time) :
    QuietRelease U := by
  rcases (params_slot_mono L ht).lt_or_eq with hlt | heq
  · refine quiet_of_noBlock fun e he hs => ?_
    rw [hblk] at he
    have := hB e he
    change e.1.slot = (params L).slot U.time at hs
    exfalso
    omega
  · exact h.later_same hk ht heq.symm hrel hoff hres hblk (hsupp heq.symm)

/-- Held blocks have slot at most the lock-slot bound. -/
theorem blocks_slot_le {L : Local ep p} {c : Nat} (hh : Headers L)
    (hl : AC.LockSlot (sp := params L) c L.node) : ∀ e ∈ L.node.ac.blocks, e.1.slot ≤ c := by
  intro e he
  obtain ⟨-, -, D, hD, hDe⟩ := (headers_iff L).mp hh e he
  have hDr : D.root = e.1.root := by rw [← hDe]; rfl
  have hDt : D ∈ L.node.fg.tree := by
    change L.node.fg.blocks D.root = some D; rw [hDr]; exact hD
  rw [← hDe]
  exact (AC.lockSlot_iff.mp hl).1 D hDt

theorem lockSlot_mono {sp : Goldilocks.AC.ACParams} {c c' : Nat}
    {nd : Goldilocks.NodeState (epbsAC sp)} (h : AC.LockSlot c nd) (hc : c ≤ c') :
    AC.LockSlot c' nd := by
  obtain ⟨hT, hL⟩ := AC.lockSlot_iff.mp h
  refine AC.lockSlot_iff.mpr ⟨fun B hB => (hT B hB).trans hc, fun l hl => ?_⟩
  obtain ⟨h1, h2⟩ := hL l hl
  exact ⟨h1.trans hc, fun hp => (h2 hp).imp fun X hX => ⟨hX.1, hX.2.1, lt_of_lt_of_le hX.2.2 hc⟩⟩

/-- **An idle node stays idle at a later clock.** -/
private theorem Idle.later {s : Nat} {L : Local ep p} (h : Idle s L) {t : Time}
    (ht : L.time ≤ t) : Idle ((params L).slot t) { L with time := t } := by
  have hs : s ≤ (params L).slot t := h.slot ▸ params_slot_mono L ht
  exact ⟨⟨⟨h.chain, h.headers.keep⟩, rfl, lockSlot_mono h.locks hs, fun e he i hi =>
    (h.items e he i hi).trans hs⟩, h.outbox, h.quiet.later rfl ht rfl rfl rfl rfl
      (fun _ => subset_rfl) (h.slot ▸ blocks_slot_le h.headers h.locks), h.forwards⟩

/-! ## The cut invariant -/

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **Every node is idle at every cut**, in the slot of its clock. -/
private theorem idle_atCut (r : (epbsSystem ep V).Run) (hv : (epbsSystem ep V).Valid r) (v : V)
    (i : Nat) : let L := Reads.atCut r v i; Idle ((params L).slot L.time) L := by
  induction i with
  | zero =>
    refine ⟨⟨⟨nodeChain_atCut r v 0, headers_atCut r v 0⟩, rfl, AC.lockSlot_init _ _ rfl,
      List.forall_mem_nil _⟩, rfl, quiet_of_noBlock fun e he _ => ?_, List.forall_mem_nil _⟩
    change e ∈ [_] at he
    rw [List.mem_singleton.mp he]
    rfl
  | succ i ih =>
    have hin : (r.2.stateBefore i v).st.inbox = [] := by
      refine ((FGProjection.RunCuts.queues_iff r.2).mp
        (FGProjection.RunCuts.runQueues r.2 i v)).2 ?_
      change r.2.ownKey v ∈ r.2.sel .localDuty
      rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
      exact Finset.mem_univ _
    have le {e} (he : r.2.events[i]? = some e) :
        0 ≤ (Reads.atCut r v i).time ∧ (Reads.atCut r v i).time ≤ e.time := by
      have hi := (List.getElem?_eq_some_iff.mp he).1
      have hc : r.2.cutTime (i + 1) = e.time := by simp only [Run.cutTime, he]
      have hk := key_time_queuedHeads r hv v hi.le
      have hm := ((sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono i (i + 1)
        (Nat.le_succ i) hi
      exact ⟨hk.2.1, hk.2.2.1.trans (hm.trans hc.le)⟩
    have done {s : Nat} {L : Local ep (pubOf r.1)} (h : Final s L) :
        Idle ((params L).slot L.time) L := h.slot.symm ▸ h.toIdle
    refine CallLog.next_cut_cases (r := r) (y := v) (k := i)
      (I := fun U _ => Idle ((params U).slot U.time) U) ih (fun t he => ?_) (fun o t he => ?_)
      fun t he => ?_
    · rw [CallLog.tickLog_state]
      exact done (tick_final hv v ((le he).1.trans (le he).2) (ih.later (le he).2) hin)
    · rw [CallLog.deliverLog_state]
      exact done (deliver_final hv v o (ih.later (le he).2) hin)
    · have h := ih.later (le he).2
      have hb := congrArg State.blocks h.headers.eraseState_eq
      refine ⟨⟨⟨AC.nodeChain_keep h.chain rfl rfl, h.headers.keep hb rfl⟩, rfl,
        AC.lockSlot_keep h.locks rfl rfl, List.forall_mem_nil _⟩, rfl,
        h.quiet.later_same rfl le_rfl rfl rfl rfl rfl hb fun x hx => ?_, h.forwards⟩
      simp [State.headView, Pool.read] at hx
      obtain ⟨⟨y, hy, -⟩, -⟩ := hx
      exact absurd (show (x, y) ∈ ([] : List (Ballot _ Node × Time)) from hy) List.not_mem_nil

/-- **Every node has an empty outbox at every event cut.** -/
theorem outbox_nil_atCut (r : (epbsSystem ep V).Run) (hv : (epbsSystem ep V).Valid r) (v : V)
    (i : Nat) : (Reads.atCut r v i).outbox = [] :=
  (idle_atCut r hv v i).outbox

/-- **The builder release of every node has nothing to do at every event cut.** -/
theorem quietRelease_atCut (r : (epbsSystem ep V).Run) (hv : (epbsSystem ep V).Valid r) (v : V)
    (i : Nat) : QuietRelease (Reads.atCut r v i) :=
  (idle_atCut r hv v i).quiet

/-- **Every queued forward names a message at every event cut**: a block forward queued in an
event is drained in that event. -/
theorem forwards_msg_atCut (r : (epbsSystem ep V).Run) (hv : (epbsSystem ep V).Valid r) (v : V)
    (k : Nat) : ∀ f ∈ (Reads.atCut r v k).forwards, f.2.1 ≠ none :=
  (idle_atCut r hv v k).forwards

end Consensus.EpbsGoldilocks.Family

end

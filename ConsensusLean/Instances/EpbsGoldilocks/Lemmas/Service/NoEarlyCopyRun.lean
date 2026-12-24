module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.MsgRelease
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGAttObj
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.WrapRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.OwnCarriedRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.PendingRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.RoleRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Trace
import ConsensusLean.Lemmas.Model.Objects

public section

/-! # Every honest send or admission has a designated publication

An honest send or admission of a networked message at an event is published in that event by
an object the node signs (`event_pub`): its own ballot candidate, or a signed forward carrying
the object the message arrived in. No delivery of that object has its part saying the message
of a future slot (`not_futureSlot_of_released`), so its recipient processes the message
(`publication_of_sendOrAdmit`). -/

namespace Consensus.EpbsGoldilocks

open Family Wire CallLog

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- The event invariant holds at the node's cut, with any clock and any delivered object. -/
theorem eI_start {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) (x : V) (i : Nat)
    (U : Local ep (Model.pubOf r.1)) (S : List (Model.protoOf (epbsFamily ep) r.1).Object)
    (hS : (r.2.stateBefore i x).seen ⊆ S)
    (hs : ∀ z ∈ U.seen, z ∈ (Reads.atCut r x i).seen)
    (hq : ∀ e ∈ U.pending ++ U.inbox, e ∈ (Reads.atCut r x i).pending ++ (Reads.atCut r x i).inbox ∨
      InCl S e.1)
    (hp : U.pending = (Reads.atCut r x i).pending) (hk : U.key = (Reads.atCut r x i).key)
    (hro : roles U = roles (Reads.atCut r x i)) :
    EI r.2 x ⟨U, S⟩ := by
  have hW := wCut_iff.mp (wcut_atCut r hv x i)
  have hP := (pendingOK_iff _).mp (pendingOK_atCut hv x i).1
  have hMI : MI (r.2.stateBefore i x).seen (Reads.atCut r x i) :=
    (mi_iff _ _).mpr ⟨hW.1, hW.2.1, fun e he => by
      rcases hP e he with h | h
      · obtain ⟨j, _, _, _, hj, -⟩ := h; exact ⟨j, hj⟩
      · obtain ⟨j, -, hj, -⟩ := (stale_iff _ _).mp h; exact ⟨j, hj⟩⟩
  have hMI' := hMI.mono hS
  obtain ⟨hh, hpt⟩ := roles_atCut r x i
  have hro' := (roles_eq U).symm.trans (hro.trans (roles_eq _))
  refine (eI_iff r.2 x _).mpr ⟨?_, hk.trans (FGProjection.RunCuts.key_stateBefore r.2
    (by exact (r.2.ownKey x).pos) i x),
    fun s hs' => ?_, fun s hs' => ?_, localDuty_selected hv x⟩
  · exact hMI'.keep (fun z hz => Or.inl (hs z hz)) hq (fun e he => Or.inl (hp ▸ he))
  · have h1 := (congrFun (congrArg Prod.fst hro') s).symm.trans hs'
    rw [hh] at h1
    exact of_decide_eq_true h1
  · have h1 := (congrFun (congrArg Prod.snd hro') s).symm.trans hs'
    rw [hpt] at h1
    exact of_decide_eq_true h1

/-- **An honest send or admission is published in its event** by an object the node signs. -/
theorem event_pub {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {x : V} {i : Nat}
    {m : Message (Fintype.card V)} (hs : SendOrAdmitAt r x i m) :
    Pub r.2 x (r.2.releasesAt i) m := by
  have hsend := released_of_sendOrAdmit hs
  obtain ⟨hn, -, e, he, ℓ, hc, hcase⟩ := hs
  have hea : EmitAdmit e m := (emitAdmit_iff _ _).mpr ⟨ℓ, hc, hcase⟩
  have hnil := outbox_nil_atCut r hv x (i + 1)
  have fin : ∀ (R : List (Model.protoOf (epbsFamily ep) r.1).Object),
      Track r.2 x R (r.2.stateBefore (i + 1) x) m → Pub r.2 x R m := by
    intro R hT
    rcases (track_iff _ _ _ _ _).mp hT with hp | hO
    · exact hp
    · obtain ⟨hps, -⟩ := (outOK_iff _ _).mp hO
      change ((.data (.ac m), []) : Candidate _) ∈ (Reads.atCut r x (i + 1)).outbox at hps
      rw [hnil] at hps
      cases hps
  rcases hsend with hev | ⟨o, hev⟩
  · have hst : r.2.stateBefore (i + 1) x =
        (tickLog r.2 (r.2.stateBefore i x) x (evtTime r i)).1.1 := by
      rw [Model.Run.stateBefore_succ r.2 hev, tickLog_state]
      simp only [Model.Run.step, Function.update_self]
    have hrel : r.2.releasesAt i = (tickLog r.2 (r.2.stateBefore i x) x (evtTime r i)).1.2 := by
      rw [tickLog_state]; simp only [Model.Run.releasesAt, hev]
    unfold eventLog at he
    rw [hev] at he
    simp only [ite_true] at he
    rw [hrel]
    refine fin _ ?_
    rw [hst]
    refine tickLog_pub hn _ _ (eI_start hv x i _ _ (List.Subset.refl _) (fun z hz => hz)
      (fun e he => Or.inl he) rfl rfl ?_) e he hea
    exact (roles_eq _).trans (roles_eq (Reads.atCut r x i)).symm
  · have hst : r.2.stateBefore (i + 1) x =
        (deliverLog r.2 (r.2.stateBefore i x) x o (evtTime r i)).1.1 := by
      rw [Model.Run.stateBefore_succ r.2 hev, deliverLog_state]
      simp only [Model.Run.step, Function.update_self]
    have hrel : r.2.releasesAt i =
        (deliverLog r.2 (r.2.stateBefore i x) x o (evtTime r i)).1.2 := by
      rw [deliverLog_state]; simp only [Model.Run.releasesAt, hev]
    unfold eventLog at he
    rw [hev] at he
    simp only [ite_true] at he
    rw [hrel]
    refine fin _ ?_
    rw [hst]
    refine deliverLog_pub hn _ _ _ (eI_start hv x i _ _ (List.subset_append_left _ _)
      (fun z hz => hz) (fun e he => ?_) rfl rfl ?_) e he hea
    · change e ∈ (Reads.atCut r x i).pending ++ ((Reads.atCut r x i).inbox ++ [_]) at he
      rcases List.mem_append.mp he with he | he
      · exact Or.inl (List.mem_append_left _ he)
      · rcases List.mem_append.mp he with he | he
        · exact Or.inl (List.mem_append_right _ he)
        · rw [List.mem_singleton.mp he]
          exact Or.inr (InCl.of_mem (List.mem_append_right _ List.mem_cons_self))
    · exact (roles_eq _).trans (roles_eq (Reads.atCut r x i)).symm

/-- An honest send or admission is a message call or an own emission of that message. -/
theorem msgCallAt_of_sendOrAdmit {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {x : V} {i : Nat} {m : Message (Fintype.card V)} (hs : SendOrAdmitAt r x i m) :
    MsgCallAt r x i m := by
  obtain ⟨hnw, hi, e, he, ℓ, hc, hcase⟩ := hs
  refine ⟨ℓ, ⟨hi, e, he, hc⟩, ?_⟩
  rcases hcase with hem | ⟨-, hpre, hpost⟩
  · exact Or.inr hem
  obtain ⟨self, hstep⟩ := eventLog_ac_step r hv he hc
  rcases AC.step_newHeld _ self e.acPre ℓ.frame (evtTime r i) ℓ.call m (by rintro x rfl; exact hnw)
    hpre
    (by rw [hstep]; exact hpost) with h | h
  · exact Or.inl h
  · rw [hstep] at h; exact Or.inr h

/-- **An honest send or admission has a designated publication.** At its event the node releases an
object `O`, not an FG attestation, with a part `o` saying the message, itself carrying nothing,
that no delivery of `O` drops as of a future slot; `o` is the sender's own signed emission (with its
message call) or carried. -/
theorem publication_of_sendOrAdmit {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {x : V} {i : Nat} {m : Message (Fintype.card V)} (hx : r.2.point.HonestAt x (evtTime r i))
    (hs : SendOrAdmitAt r x i m) :
    ∃ O : (Model.protoOf (epbsFamily ep) r.1).Object, ∃ o : Object (Fintype.card V),
      O ∈ r.2.releasesAt i ∧ ¬ (Model.protoOf (epbsFamily ep) r.1).slow O ∧ o ∈ O.parts ∧
      o.msg = .data (.ac m) ∧ authentic o m ∧ o.carried = [] ∧
      (∀ y k t, r.2.events[k]? = some (.deliver y O t) →
        ¬ futureSlot {Reads.atCut r y k with time := t} o) ∧
      ((O.signer? = some (r.2.ownKey x) ∧ MsgCallAt r x i m) ∨ o ∈ O.carried) := by
  obtain ⟨O, hO, hsig, hfg, o, ho, hm, ha, hb⟩ := (pub_iff _ _ _ _).mp (event_pub hv hs)
  refine ⟨O, o, hO, Wire.not_isFGAtt_of_signer hsig hfg, ?_, hm, ha, hb, fun y k t hek =>
    not_futureSlot_of_released hv hx (released_of_sendOrAdmit hs) hO hsig ho hek, ?_⟩
  · rcases ho with ho | rfl
    · exact Model.Obj.Contains.step ho (Model.Obj.Contains.refl o)
    · exact Model.Obj.Contains.refl o
  · rcases ho with ho | rfl
    · exact Or.inr ho
    · exact Or.inl ⟨hsig, msgCallAt_of_sendOrAdmit hv hs⟩

end Consensus.EpbsGoldilocks

end

module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedMsgs
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.MsgPublish
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold

public section

/-! # Every honest send or admission is released, signed, in its event

What a node's handlers owe for a send or admission of a networked message (`Owes`: an own
outbox candidate or a forward) is drained by a later duty of the same event and released as an
object signed by the node's key that says the message or carries an object saying it (`Pub`).
An obligation still queued at the end of the event would contradict the empty outbox of every
event cut. -/

namespace Consensus.EpbsGoldilocks.CallLog

open Family Wire

variable {ep : EpbsParams} {V : Type} [Fintype V] {E : Env V}
  (ρ : Model.Run (epbsFamily ep) E) (y : V)

/-- `m` is published in `R`: an object of `R` signed by the node's key, not an FG attestation,
says `m` authentically, itself carrying nothing, or carries an object that does. -/
def Pub (R : List (Model.protoOf (epbsFamily ep) E).Object) (m : Message (Model.pubOf E).n) :
    Prop :=
  ∃ O ∈ R, O.signer? = some (ρ.ownKey y) ∧ (∀ a, O.msg ≠ .data (.fg a)) ∧
    ∃ o, (o ∈ O.carried ∨ o = O) ∧ o.msg = .data (.ac m) ∧ authentic o m ∧ o.carried = []

theorem pub_iff (R : List (Model.protoOf (epbsFamily ep) E).Object)
    (m : Message (Model.pubOf E).n) : Pub ρ y R m ↔
      ∃ O ∈ R, O.signer? = some (ρ.ownKey y) ∧ (∀ a, O.msg ≠ .data (.fg a)) ∧
        ∃ o, (o ∈ O.carried ∨ o = O) ∧ o.msg = .data (.ac m) ∧ authentic o m ∧
          o.carried = [] := Iff.rfl

variable {ρ y} in
theorem Pub.mono {R R' : List (Model.protoOf (epbsFamily ep) E).Object}
    {m : Message (Model.pubOf E).n} (h : Pub ρ y R m) (hR : R ⊆ R') : Pub ρ y R' m :=
  let ⟨O, hO, rest⟩ := (pub_iff ρ y R m).mp h; (pub_iff ρ y R' m).mpr ⟨O, hR hO, rest⟩

/-- `m` is published in `R`, or still queued as an own outbox candidate of the node. -/
def Track (R : List (Model.protoOf (epbsFamily ep) E).Object) (nd : EngineNode ep E)
    (m : Message (Model.pubOf E).n) : Prop :=
  Pub ρ y R m ∨ OutOK m nd.st

theorem track_iff (R : List (Model.protoOf (epbsFamily ep) E).Object) (nd : EngineNode ep E)
    (m : Message (Model.pubOf E).n) :
    Track ρ y R nd m ↔ Pub ρ y R m ∨ OutOK m nd.st := Iff.rfl

/-- The node inside an event: what it holds lies in its engine log, it has its own key, its role
flags are its seats, and it holds the local-duty role. -/
def EI (nd : EngineNode ep E) : Prop :=
  MI nd.seen nd.st ∧ nd.st.key = ρ.ownKey y ∧
    (∀ s, nd.st.node.ac.mayHead s = true → ρ.ownKey y ∈ ρ.sel (.c1 s)) ∧
    (∀ s, nd.st.node.ac.mayPtc s = true → ρ.ownKey y ∈ ρ.sel (.ptc s)) ∧
    ρ.ownKey y ∈ ρ.sel .localDuty

theorem eI_iff (nd : EngineNode ep E) : EI ρ y nd ↔
    MI nd.seen nd.st ∧ nd.st.key = ρ.ownKey y ∧
      (∀ s, nd.st.node.ac.mayHead s = true → ρ.ownKey y ∈ ρ.sel (.c1 s)) ∧
      (∀ s, nd.st.node.ac.mayPtc s = true → ρ.ownKey y ∈ ρ.sel (.ptc s)) ∧
      ρ.ownKey y ∈ ρ.sel .localDuty := Iff.rfl

variable {ρ y}

/-- The invariant moves to a state with the same key and role flags. -/
theorem EI.keep {nd nd' : EngineNode ep E} (h : EI ρ y nd) (hm : MI nd'.seen nd'.st)
    (hgk : nd'.st.key = nd.st.key) (hro : roles nd'.st = roles nd.st) : EI ρ y nd' := by
  obtain ⟨-, hk, hh, hp, hl⟩ := (eI_iff ρ y nd).mp h
  replace hro := (roles_eq (nd'.st : Local ep (Model.pubOf E))).symm.trans
    (hro.trans (roles_eq (nd.st : Local ep (Model.pubOf E))))
  refine (eI_iff ρ y nd').mpr ⟨hm, hgk.trans hk, fun s hs => hh s
    ((congrFun (congrArg Prod.fst hro) s).symm.trans hs), fun s hs => hp s
    ((congrFun (congrArg Prod.snd hro) s).symm.trans hs), hl⟩

/-- The invariant moves along a grown state with more seen objects. -/
theorem EI.grows {nd nd' : EngineNode ep E} (h : EI ρ y nd) (hm : MI nd'.seen nd'.st)
    (hg : Grows nd.st nd'.st) : EI ρ y nd' :=
  h.keep hm ((grows_iff _ _).mp hg).2.2.1 ((grows_iff _ _).mp hg).2.2.2

/-- A candidate whose carried objects are parts of the seen objects is released. -/
private theorem mem_releaseAll (k) {c : (Model.protoOf (epbsFamily ep) E).Object}
    {cs : List (Model.protoOf (epbsFamily ep) E).Object} {nd : EngineNode ep E} (hc : c ∈ cs)
    (hcl : ∀ z ∈ c.carried, InCl nd.seen z) : c ∈ (Model.releaseAll _ ρ.hash k nd cs).2 := by
  induction cs generalizing nd with
  | nil => cases hc
  | cons c' cs ih =>
    unfold Model.releaseAll
    split
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _
          (ih hc fun z hz => (hcl z hz).mono (List.subset_append_left _ _))
    · rename_i hb
      rcases List.mem_cons.mp hc with rfl | hc
      · refine absurd (List.all_eq_true.mpr fun z hz => ?_) hb
        obtain ⟨w, hw, hwz⟩ := inCl_iff.mp (hcl z hz)
        exact decide_eq_true (List.mem_flatMap.mpr ⟨w, hw, hwz⟩)
      · exact ih hc hcl

/-- An outcome of handlers from `nd`: a node, released objects and a call log. -/
private abbrev Outcome (nd : EngineNode ep E) :=
  (EngineNode ep E × List (Model.protoOf (epbsFamily ep) E).Object) × List (LogEntry (params nd.st))

variable (ρ y) in
/-- The outcome `A` keeps the invariant, and every message queued before, or emitted or newly held
by a logged call, is published or still queued. -/
private def Handled (m : Message (Model.pubOf E).n) (nd : EngineNode ep E) (A : Outcome nd) :
    Prop :=
  EI ρ y A.1.1 ∧ (OutOK m nd.st → Track ρ y A.1.2 A.1.1 m) ∧
    ∀ e ∈ A.2, EmitAdmit e m → Track ρ y A.1.2 A.1.1 m

private theorem Handled.append {m : Message (Model.pubOf E).n} {nd : EngineNode ep E}
    {A : Outcome nd} {B : Outcome A.1.1} (hA : Handled ρ y m nd A) (hB : Handled ρ y m A.1.1 B) :
    Handled ρ y m nd ((B.1.1, A.1.2 ++ B.1.2), A.2 ++ B.2) := by
  have later : Track ρ y A.1.2 A.1.1 m → Track ρ y (A.1.2 ++ B.1.2) B.1.1 m := fun h =>
    h.elim (fun hp => .inl (hp.mono (List.subset_append_left _ _)))
      fun hO => (hB.2.1 hO).imp_left (·.mono (List.subset_append_right _ _))
  exact ⟨hB.1, fun hO => later (hA.2.1 hO), fun e he hea => (List.mem_append.mp he).elim
    (fun he => later (hA.2.2 e he hea))
    fun he => (hB.2.2 e he hea).imp_left (·.mono (List.subset_append_right _ _))⟩

/-- Releasing candidates publishes or queues every networked message a record's call emits or newly
holds. -/
private theorem releaseAllLog_handled (d : Option Duty) {m : Message (Model.pubOf E).n}
    (hn : Networked m) (cs : List (Model.protoOf (epbsFamily ep) E).Object)
    {nd : EngineNode ep E} (h : EI ρ y nd)
    (hcs : ∀ c ∈ cs, ∀ m', c.msg = .data (.ac m') → c.signer? = some (ρ.ownKey y)) :
    Handled ρ y m nd (releaseAllLog ρ y d nd cs) := by
  induction cs generalizing nd with
  | nil => exact ⟨h, .inr, fun e he => by cases he⟩
  | cons c cs ih =>
    have hcs' := fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')
    unfold releaseAllLog
    dsimp only
    split
    · set S := nd.seen ++ ([c] : List (Model.protoOf (epbsFamily ep) E).Object)
      obtain ⟨hM, hg, hp⟩ := recordOwnLog_pub (S := S) nd.st c
        (Model.digests (P := Model.protoOf (epbsFamily ep) E) ρ.hash c) d
        (((eI_iff ρ y nd).mp h).1.mono (List.subset_append_left _ _))
        (InCl.of_mem (List.mem_append_right _ List.mem_cons_self))
      have h' : EI ρ y ⟨(recordOwnLog nd.st c _ d).1, S⟩ := h.grows hM hg
      refine Handled.append (A := ((⟨_, S⟩, [c]), _)) ⟨h', fun hO => .inr (hO.grows hg),
        fun e he hea => ?_⟩ (ih h' hcs')
      rcases hp e he m hn hea with hO | ⟨hm, hau, hb⟩
      · exact .inr hO
      · exact .inl ⟨c, List.mem_cons_self, hcs c List.mem_cons_self m hm,
          fun a ha => (by cases ha.symm.trans hm), c, .inr rfl, hm, hau, hb⟩
    · exact ih h hcs'

/-- **A drained obligation is published** by the duty's release of its signed candidates. -/
private theorem drained_pub (d : Duty) (nd : EngineNode ep E) (h : EI ρ y nd) {U : Local ep _}
    (hg : Grows nd.st U) {m : Message (Model.pubOf E).n}
    (hd : ρ.ownKey y ∈ ρ.sel ((Model.protoOf (epbsFamily ep) E).role d))
    (ho : OutOK m U ∨ FwdOK nd.seen m U) {nd' : EngineNode ep E}
    (hs : nd'.seen = nd.seen) (dd : Option Duty) :
    Pub ρ y (releaseAllLog ρ y dd nd' (ρ.signedMsgs y d
      (U.outbox ++ U.forwards.map forwardCandidate))).1.2 m := by
  obtain ⟨-, hk, hh, hp, hl⟩ := (eI_iff ρ y nd).mp h
  obtain ⟨-, -, hgk, hro⟩ := (grows_iff _ _).mp hg
  have hro' := (roles_eq U).symm.trans (hro.trans (roles_eq (nd.st : Local ep _)))
  have hkU : U.key = ρ.ownKey y := hgk.trans hk
  rw [releaseAllLog_state]
  rcases ho with ho | ho
  · obtain ⟨hps, hr⟩ := (outOK_iff _ _).mp ho
    have hrole : ρ.ownKey y ∈ ρ.sel (msgRole m) := by
      rcases hr with ⟨a, rfl, -, hm⟩ | ⟨b, rfl, -, hm⟩
      · exact hh a.slot ((congrFun (congrArg Prod.fst hro') a.slot).symm.trans hm)
      · exact hp b.slot ((congrFun (congrArg Prod.snd hro') b.slot).symm.trans hm)
    refine ⟨_, mem_releaseAll _ (ρ.mem_signedMsgs.mpr ⟨_, _, List.mem_append_left _ hps, hd, hrole,
      rfl⟩) (fun z hz => by cases hz), rfl, fun a ha => (by cases ha), _, .inr rfl, rfl, ?_, rfl⟩
    rcases hr with ⟨a, rfl, ha, -⟩ | ⟨b, rfl, ha, -⟩ <;>
      (change Model.Auth.signed _ _ = _; rw [← hkU, ha]; rfl)
  · obtain ⟨⟨t, _, cs⟩, hf, rfl, hcl, z, hz, hzm, hza, hzb⟩ := (fwdOK_iff _ _ _).mp ho
    exact ⟨_, mem_releaseAll _ (ρ.mem_signedMsgs.mpr ⟨_, _, List.mem_append_right _
      (List.mem_map_of_mem (f := forwardCandidate) hf), hd, hl, rfl⟩) (fun w hw => by
      rw [hs]; exact hcl w hw), rfl, fun a ha => (by cases ha), z, .inl hz, hzm, hza, hzb⟩

/-- **A duty step** publishes every obligation queued before it if it drains, and publishes or
queues every networked message its calls emit or newly hold. -/
private theorem dutyStepLog_handled (d : Duty) {m : Message (Model.pubOf E).n} (hn : Networked m)
    {nd : EngineNode ep E} (h : EI ρ y nd) : Handled ρ y m nd (dutyStepLog ρ y nd d) := by
  rw (config := {transparency := .default}) [CallLog.dutyStepLog_msgs]
  dsimp only
  split
  · rename_i hd
    obtain ⟨hMI, hcase⟩ := actLog_pub (S := nd.seen) (nd.st : Local ep _) d
      ((eI_iff ρ y nd).mp h).1
    have release (h1 : EI ρ y ⟨(actLog (nd.st : Local ep _) d).1.1, nd.seen⟩) :=
      releaseAllLog_handled (some d) hn (ρ.signedMsgs y d (actLog (nd.st : Local ep _) d).1.2) h1
        fun c hc _ _ => by obtain ⟨_, _, -, -, -, rfl⟩ := ρ.mem_signedMsgs.mp hc; rfl
    rcases hcase with ⟨hg, hq⟩ | ⟨U, hU, hg, hdr, hob⟩
    · have h1 : EI ρ y ⟨(actLog (nd.st : Local ep _) d).1.1, nd.seen⟩ := h.grows hMI hg
      exact Handled.append (A := ((⟨_, nd.seen⟩, []), _)) ⟨h1, fun hO => .inr (hO.grows hg),
        fun e he hea => absurd hea (hq e he m)⟩ (release h1)
    · rw [drains_iff] at hdr
      have h1 : EI ρ y ⟨(actLog (nd.st : Local ep _) d).1.1, nd.seen⟩ := by
        obtain ⟨-, -, hk, hro⟩ := (grows_iff _ _).mp hg
        refine h.keep hMI ?_ ?_ <;> rw [hdr]
        · exact hk
        · exact (roles_eq _).trans ((roles_eq U).symm.trans hro)
      have hpub (ho : OutOK m U ∨ FwdOK nd.seen m U) :
          Pub ρ y (releaseAllLog ρ y (some d) ⟨(actLog (nd.st : Local ep _) d).1.1, nd.seen⟩
            (ρ.signedMsgs y d (actLog (nd.st : Local ep _) d).1.2)).1.2 m := by
        rw [show (actLog (nd.st : Local ep _) d).1.2 =
          U.outbox ++ U.forwards.map forwardCandidate by rw [hdr]]
        exact drained_pub (nd' := ⟨(actLog (nd.st : Local ep _) d).1.1, nd.seen⟩) d nd h hg hd ho
          rfl (some d)
      obtain ⟨i1, -, i3⟩ := release h1
      exact ⟨i1, fun hO => .inl (hpub (.inl (hO.grows hg))), fun e he hea =>
        (List.mem_append.mp he).elim 
          (fun he => .inl (hpub ((owes_iff _ _ _).mp (hob e he) m hn hea)))
          fun he => i3 e he hea⟩
  · exact ⟨h, .inr, fun e he => by cases he⟩

private theorem runDutiesLog_handled {m : Message (Model.pubOf E).n} (hn : Networked m)
    (ds : List Duty) {nd : EngineNode ep E} (h : EI ρ y nd) :
    Handled ρ y m nd (runDutiesLog ρ y nd ds) := by
  induction ds generalizing nd with
  | nil => exact ⟨h, .inr, fun e he => by cases he⟩
  | cons d ds ih =>
    rw [runDutiesLog_cons]
    have hd := dutyStepLog_handled d hn h
    exact hd.append (ih hd.1)

/-- Gossip candidates say no AC message. -/
theorem gossip_not_ac (st : Local ep (Model.pubOf E)) (t : Time) :
    ∀ c ∈ Model.gossipCandidates (Model.protoOf (epbsFamily ep) E) st t, ∀ m',
      c.msg ≠ .data (.ac m') := by
  intro c hc m' hm
  obtain ⟨mc, hmc, rfl⟩ := List.mem_map.mp hc
  change mc ∈ (if st.relay.isEmpty then [] else [(.data .forwarded, st.relay)]) at hmc
  split at hmc
  · cases hmc
  · obtain rfl := List.mem_singleton.mp hmc
    cases hm

/-- **Duties, then gossip**: every networked message a call of them emits or newly holds is
published, or still queued, at the end. -/
private theorem dutiesGossip_handled {m : Message (Model.pubOf E).n} (hn : Networked m)
    {start : EngineNode ep E} (h : EI ρ y start) (ds : List Duty) (t : Time) :
    let A := runDutiesLog ρ y start ds
    let B := releaseAllLog ρ y none A.1.1 (Model.gossipCandidates _ A.1.1.st t)
    Handled ρ y m start ((B.1.1, A.1.2 ++ B.1.2), A.2 ++ B.2) :=
  have hd := runDutiesLog_handled hn ds h
  hd.append (releaseAllLog_handled none hn _ hd.1
    fun c hc m' hm => absurd hm (gossip_not_ac _ t c hc m'))

/-- **A tick** publishes, or leaves queued, every networked message its calls emit or newly
hold. -/
theorem tickLog_pub {m : Message (Model.pubOf E).n} (hn : Networked m) (nd : EngineNode ep E)
    (t : Time) (h : EI ρ y ⟨(Model.protoOf (epbsFamily ep) E).clock nd.st t
      (Model.mempool ρ.inbox y t), nd.seen⟩) :
    ∀ e ∈ (tickLog ρ nd y t).2, EmitAdmit e m →
      Track ρ y (tickLog ρ nd y t).1.2 (tickLog ρ nd y t).1.1 m := by
  unfold tickLog
  dsimp only
  split
  · exact (dutiesGossip_handled hn h _ t).2.2
  · intro e he; cases he

/-- **A delivery** publishes, or leaves queued, every networked message its calls emit or newly
hold. -/
theorem deliverLog_pub {m : Message (Model.pubOf E).n} (hn : Networked m) (nd : EngineNode ep E)
    (o : (Model.protoOf (epbsFamily ep) E).Object) (t : Time)
    (h : EI ρ y ⟨(Model.protoOf (epbsFamily ep) E).process nd.st o
      (Model.digests (P := Model.protoOf (epbsFamily ep) E) ρ.hash o), nd.seen ++ [o]⟩) :
    ∀ e ∈ (deliverLog ρ nd y o t).2, EmitAdmit e m →
      Track ρ y (deliverLog ρ nd y o t).1.2 (deliverLog ρ nd y o t).1.1 m :=
  (dutiesGossip_handled hn h _ t).2.2

end Consensus.EpbsGoldilocks.CallLog

end

module
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OffersBacked
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedMsgs
public import ConsensusLeanTest.EpbsGoldilocks.RunKit.Solo.Handlers

@[expose] public section

/-! # A solo run: the proposal and the engine steps

`itemOf L s`: the item the node proposes at slot `s` from state `L`; from a phase-0 state it
binds genesis EMPTY with the empty attestation list (`itemOf_ok`). The engine's release, duty,
gossip and tick steps keep the invariant when every candidate is good (`Inv.releaseAll`,
`Inv.dutyStep`, `Inv.runDuties`). -/

namespace Consensus.EpbsGoldilocks.SoloRun

open Goldilocks Kit Model

variable {S : SoloRun} {it : Wire.Item S.pub1.n} {T : Time} {R : S.Req}

/-- Only the AC state changes. -/
theorem Inv.setAC {ph : Bool} {L : S.Loc} (h : S.Inv it ph T R L) {A : State S.sp1.n}
    (hc : Clean 0 (S.FOK (S.blk it)) A)
    (hb : ∀ e ∈ A.blocks, e = (S.G1, 0) ∨ (ph = true ∧ e.1 = S.blk it ∧ 4 ≤ e.2))
    (hl : ph = false → A.locks = []) (hv : ph = false → ∀ e ∈ A.heads, e.1.slot = 0)
    (hk : ObsKeep L.time L.node.ac A) (hr : ∀ e ∈ R.blocks, e ∈ A.blocks)
    (hob : ObsFrom (fun _ => False) L.node.ac A) (hen : EnvFrom (fun _ => False) L.time L.node.ac A)
    (hek : EnvKeep L.node.ac A) (hof : OfferKeep (fun b => b.builder = S.k0) L.node.ac A) :
    S.Inv it ph T R {L with node := {L.node with ac := A}} :=
  { h with
    offk := ⟨hof.1.trans h.offk.1, fun b hb => (hof.2.2 b hb).elim (h.offk.2 b) id⟩
    clean := hc
    blocks := hb
    locks := hl
    votes0 := hv
    rt := hk.1.trans h.rt
    obsT := fun e he => (hk.2.2 e he).elim (h.obsT e) le_of_eq
    obs := fun e he => (hob e he).elim (h.obs e) False.elim
    env := fun e he => (hen e he).elim (h.env e) fun hx => hx.1.elim
    envLe := fun e he => (hen e he).elim (h.envLe e) fun hx => hx.1.elim
    stamped := fun e he => (hen e he).elim (fun h' => (h.stamped e h').imp fun _ hu => hk.2.1 _ hu)
      fun hx => hx.1.elim
    reqB := hr
    reqO := fun e he => hk.2.1 e (h.reqO e he)
    reqE := fun e he => hek e (h.reqE e he) }

variable (S) in
/-- The proposal duty's AC result. -/
noncomputable abbrev propRes (L : S.Loc) :=
  AC.proposal S.sp1 (eraseState L.node.ac) (eraseFrame (Node.frame L.node)) L.time

variable (S) in
/-- The item proposed at slot `s` from `L` (a fixed EMPTY-binding item if there is none). -/
noncomputable def itemOf (L : S.Loc) (s : Nat) : Wire.Item S.pub1.n :=
  match (S.propRes L).2 with
  | some (d, hd) =>
    let evidence := AC.proposalEvidence S.sp1 (eraseState L.node.ac)
      (eraseFrame (Node.frame L.node)) L.time
    ⟨Wire.parentRef ep1.genesisRoot d.head.root, s, L.node.ac.input,
      L.node.fg.proposalAttestations d.head, {hd with
        bid := (Family.chosenBid L s d.head.root hd), paymentEvidence := evidence}⟩
  | none => ⟨none, 1, 0, [], ⟨none, ⟨1, S.k0, 0, 0⟩, ⟨∅, ∅⟩, []⟩⟩

/-- The item of a proposal result. -/
theorem itemOf_some {L : S.Loc} {s : Nat} {d} {hd : Header S.pub1.n}
    (h : (S.propRes L).2 = some (d, hd)) : S.itemOf L s =
      let evidence := AC.proposalEvidence S.sp1 (eraseState L.node.ac)
        (eraseFrame (Node.frame L.node)) L.time
      ⟨Wire.parentRef ep1.genesisRoot d.head.root, s, L.node.ac.input,
        L.node.fg.proposalAttestations d.head, {hd with
        bid := (Family.chosenBid L s d.head.root hd), paymentEvidence := evidence}⟩ := by
  unfold itemOf; rw [h]

/-- From a phase-0 state, the slot-1 item binds genesis EMPTY. -/
theorem itemOf_ok {it' : Wire.Item S.pub1.n} {L : S.Loc} (h : S.Inv it' false T R L)
    (hs : S.sp1.slot L.time = 1) : S.ItemOK (S.itemOf L 1) := by
  unfold itemOf
  split
  · rename_i d hd heq
    have hfg := h.fg0 rfl
    have htree : ∀ C ∈ (eraseFrame (Node.frame L.node)).tree, C.root = 0 := by
      intro C hC; rw [Node.frame, hfg] at hC; rw [frame_st0 hC]; rfl
    obtain ⟨hpp, hhead⟩ := proposal_parent (sp := S.sp1) h.clean.erase.env (h.locks rfl) htree heq
    have hgood := (h.clean.erase.proposal (Φ := eraseFrame (Node.frame L.node)) (t := L.time)
      (by rw [Node.frame, hfg]; exact fok_st0 _ _)).2 d hd heq
    have hroot : d.head.root = 0 := by
      rcases hhead with hm | hm
      · exact htree _ hm
      · rw [hm, Node.frame, hfg]; rfl
    have hbid := proposal_bid (sp := S.sp1) heq (fun b hb => (h.offk.2 b hb).trans h.offk.1.symm)
    refine ⟨?_, rfl, ?_, hpp, hgood, ?_, fun e he w hw => ?_⟩
    · simp [hroot, Wire.parentRef, ep1]
    · rw [hfg]; rfl
    · have hself : hd.bid = ⟨1, S.k0, L.node.ac.input, 0⟩ := by
        rw [hbid, hs, show (eraseState L.node.ac).proposerKey = S.k0 from h.offk.1]; rfl
      change Family.chosenBid L 1 d.head.root hd = ⟨1, S.k0, L.node.ac.input, 0⟩
      rcases chosenBid_cases L 1 d.head.root hd with hc | hc <;> rw [hc]
      · rw [h.key]
      · exact hself
    · obtain ⟨τ, hτ⟩ := proposalEvidence_pooled (sp := S.sp1) e he w hw
      exact h.clean.heads _ hτ
  · exact ⟨rfl, rfl, rfl, rfl, by simp, rfl, by simp⟩

theorem objGood_mk {ph : Bool} {a : Auth S.pub1.n Role}
    {m : Model.Msg (Wire.Item S.pub1.n) (Wire.Body S.pub1.n)}
    {cs : List (Wire.Object S.pub1.n)} (hm : S.MsgGood it ph m) (hcs : ∀ o ∈ cs, S.ObjGood it ph o)
    (ha : ∀ i, m = .item i → a = .signed S.k0 (.proposer 1)) :
    S.ObjGood it ph (Obj.mk a m cs) := by
  intro x hx
  rw [Obj.parts_eq] at hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact ⟨hm, ha⟩
  · obtain ⟨c, hc, hx⟩ := List.mem_flatMap.1 hx
    exact hcs c hc x hx

/-- What the proposed item carries is good: only the votes of its payment evidence. -/
theorem carried_good {it : Wire.Item S.pub1.n} (hit : S.ItemOK it) :
    ∀ o ∈ Wire.carried S.k0 it none, S.ObjGood it true o := by
  intro o ho
  unfold Wire.carried at ho
  rw [hit.atts, hit.bid] at ho
  simp only [Option.toList_none, List.map_nil, List.nil_append, ↓reduceIte, List.mem_flatMap,
    List.mem_map, Wire.evidenceVotes, Finset.mem_sort] at ho
  obtain ⟨e, he, w, hw, rfl⟩ := ho
  exact objGood_mk (m := .data (.ac (.head w))) (cs := [])
    ⟨hit.evid e he w hw, by simp, by simp, by simp, by simp, by simp⟩ (by simp)
    (fun _ h => by cases h)

theorem Inv.act_propose {L : S.Loc} {s : Nat} (h : S.Inv (S.itemOf L s) true T R L) :
    S.Inv (S.itemOf L s) true T R (Family.act L (.propose s)).1 ∧
      S.OutGood (S.itemOf L s) true R (Family.act L (.propose s)).2 := by
  have hF := h.frame
  have hp := h.clean.erase.proposal (Φ := eraseFrame (Node.frame L.node)) (t := L.time) hF.1
  have hN := h.setAC hp.1 (by rw [blocks_proposal]; exact h.erase) (by simp) (by simp)
    (obsKeep_step L.key L.node.ac (Node.frame L.node) L.time .proposal (fun h => by cases h))
    (fun e he => by rw [blocks_proposal]; exact h.reqB_erase e he)
    ((obsFrom_step L.key L.node.ac (Node.frame L.node) L.time .proposal).mono
      (by rintro _ ⟨_, ⟨⟩, _⟩))
    ((envFrom_step L.key L.node.ac (Node.frame L.node) L.time .proposal).mono (by rintro _ ⟨⟩))
    (envKeep_step L.key L.node.ac (Node.frame L.node) L.time .proposal)
    ((offerKeep_step L.key L.node.ac (Node.frame L.node) L.time .proposal).mono (by rintro _ ⟨⟩))
  simp only [Family.act]
  split
  · exact ⟨hN, by simp [OutGood]⟩
  · rename_i d hd heq
    refine ⟨hN, fun c hc => ?_⟩
    rw [List.mem_singleton] at hc; subst hc
    have hi := itemOf_some (s := s) heq
    have hit := h.item rfl
    refine ⟨⟨rfl, hi.symm⟩, fun o ho => carried_good hit o ?_⟩
    have hpp : hd.parentPayload = none := by have := hit.pp; rwa [hi] at this
    dsimp only at ho
    rw [hpp, h.key] at ho
    rw [hi]
    exact ho

/-! ## Engine steps -/

theorem digests_ok (o : S.P.Object) : ∀ i d, (i, d) ∈ digests (P := S.P) S.run.hash o → d =
    S.run.hash i := by
  intro i d h
  obtain ⟨_, -, hx⟩ := List.mem_map.1 h
  cases hx; rfl

variable (S) in
/-- The objects the engine node has seen, as the sync set. -/
def Rs (R : S.Req) (seen : List S.P.Object) : S.Req := {R with objs := {x | x ∈ closure seen}}

theorem Inv.objs_mono {ph : Bool} {L : S.Loc} (h : S.Inv it ph T R L)
    {A : Set (Wire.Object S.pub1.n)}
    (hS : R.objs ⊆ A) : S.Inv it ph T {R with objs := A} L :=
  { h with
    syncS := fun o ho => hS (h.syncS o ho)
    syncR := fun o ho => hS (h.syncR o ho)
    syncO := fun c hc o ho => hS (h.syncO c hc o ho) }

theorem closure_mono {l l' : List S.P.Object} (h : ∀ x ∈ l, x ∈ l') :
    ∀ x ∈ closure l, x ∈ closure l' := by
  intro x hx
  obtain ⟨y, hy, hx⟩ := List.mem_flatMap.1 hx
  exact List.mem_flatMap.2 ⟨y, h y hy, hx⟩

theorem parts_mem_closure (seen : List S.P.Object) (c : S.P.Object) :
    ∀ x ∈ c.parts, x ∈ closure (seen ++ [c]) :=
  fun _ hx => List.mem_flatMap.2 ⟨c, List.mem_append_right _ List.mem_cons_self, hx⟩

/-- Releasing good candidates records each released one and keeps the invariant. -/
theorem Inv.releaseAll {ph : Bool} (hs0 : ph = false → S.sp1.slot T = 0 ∨ T = 4) :
    ∀ (cs : List S.P.Object) (nd : Model.Node S.P), (∀ c ∈ cs, S.ObjGood it ph c) →
      S.Inv it ph T (S.Rs R nd.seen) nd.st →
      S.Inv it ph T (S.Rs R (releaseAll S.P S.run.hash (S.run.ownKey S.me) nd cs).1.seen)
        (releaseAll S.P S.run.hash (S.run.ownKey S.me) nd cs).1.st ∧
        ∀ o ∈ (releaseAll S.P S.run.hash (S.run.ownKey S.me) nd cs).2, o ∈ cs := by
  intro cs
  induction cs with
  | nil => intro nd _ h; exact ⟨h, by simp [Model.releaseAll]⟩
  | cons c cs ih =>
    intro nd hcs h
    have hc := hcs c List.mem_cons_self
    have hcs' : ∀ c ∈ cs, S.ObjGood it ph c := fun c' h' => hcs c' (List.mem_cons_of_mem _ h')
    simp only [Model.releaseAll]
    split
    · have hm : S.Inv it ph T (S.Rs R (nd.seen ++ [c])) nd.st :=
        h.objs_mono (closure_mono fun x hx => List.mem_append_left _ hx)
      have h' : S.Inv it ph T (S.Rs R (nd.seen ++ [c]))
        (S.P.recordOwn nd.st c (digests S.run.hash c)) :=
        hm.recordOwn hc (parts_mem_closure nd.seen c) (digests_ok c) hs0
      obtain ⟨h1, h2⟩ := ih ⟨_, nd.seen ++ [c]⟩ hcs' h'
      refine ⟨h1, fun o ho => ?_⟩
      rcases List.mem_cons.1 ho with rfl | ho
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (h2 o ho)
    · obtain ⟨h1, h2⟩ := ih nd hcs' h
      exact ⟨h1, fun o ho => List.mem_cons_of_mem _ (h2 o ho)⟩

/-- One duty, given that its `act` keeps the invariant with good candidates. -/
theorem Inv.dutyStep {ph : Bool} (hs0 : ph = false → S.sp1.slot T = 0 ∨ T = 4) {nd : Model.Node S.P}
    (h : S.Inv it ph T (S.Rs R nd.seen) nd.st) {d : S.P.Duty}
    (hd' : S.run.ownKey S.me ∈ S.run.sel (S.P.role d) →
      S.Inv it ph T (S.Rs R nd.seen) (Family.act nd.st d).1 ∧
      S.OutGood it ph (S.Rs R nd.seen) (Family.act nd.st d).2) :
    S.Inv it ph T (S.Rs R (S.run.dutyStep S.me nd d).1.seen) (S.run.dutyStep S.me nd d).1.st ∧
      ∀ o ∈ (S.run.dutyStep S.me nd d).2, S.ObjGood it ph o := by
  rw (config := {transparency := .default}) [Run.dutyStep_msgs]
  split
  · rename_i hk
    have hd := hd' hk
    have hcs : ∀ c ∈ S.run.signedMsgs S.me d (Family.act nd.st d).2, S.ObjGood it ph c := by
      intro c hc
      rw (config := {transparency := .default}) [Model.Run.signedMsgs_eq] at hc
      simp only [hk, ↓reduceIte] at hc
      obtain ⟨⟨m, cs⟩, hm, hfa⟩ := List.mem_filterMap.1 hc
      dsimp only at hfa
      split at hfa
      · cases hfa
        refine objGood_mk (hd.2 _ hm).1 (fun o ho => (hd.2 _ hm).2 o ho) (fun i hi => ?_)
        have hg := (hd.2 _ hm).1
        subst hi
        obtain ⟨hp, he⟩ := hg
        change Auth.signed (S.run.ownKey S.me) (Role.proposer i.slot) = _
        rw [he, (h.item hp).slot, S.ownKey_me]
      · cases hfa
    obtain ⟨h1, h2⟩ := Inv.releaseAll hs0 _ ⟨(Family.act nd.st d).1, nd.seen⟩ hcs hd.1
    exact ⟨h1, fun o ho => hcs o (h2 o ho)⟩
  · exact ⟨h, by simp⟩

/-- A sequence of duties, each keeping the invariant. -/
theorem Inv.runDuties {ph : Bool} (hs0 : ph = false → S.sp1.slot T = 0 ∨ T = 4) (ds : List S.P.Duty)
    (hds : ∀ d ∈ ds, S.run.ownKey S.me ∈ S.run.sel (S.P.role d) → ∀ (R : S.Req) (L : S.Loc),
      S.Inv it ph T R L → S.Inv it ph T R (Family.act L d).1 ∧ S.OutGood it ph R (Family.act L d).2)
        :
    ∀ (r : Model.Node S.P × List S.P.Object), S.Inv it ph T (S.Rs R r.1.seen) r.1.st →
      (∀ o ∈ r.2, S.ObjGood it ph o) →
      S.Inv it ph T
        (S.Rs R (ds.foldl (fun r d => let s := S.run.dutyStep S.me r.1 d; (s.1, r.2 ++ s.2))
          r).1.seen)
        (ds.foldl (fun r d => let s := S.run.dutyStep S.me r.1 d; (s.1, r.2 ++ s.2)) r).1.st ∧
      ∀ o ∈ (ds.foldl (fun r d => let s := S.run.dutyStep S.me r.1 d; (s.1, r.2 ++ s.2)) r).2,
        S.ObjGood it ph o := by
  induction ds with
  | nil => intro r h ho; exact ⟨h, ho⟩
  | cons d ds ih =>
    intro r h ho
    obtain ⟨h1, h2⟩ := Inv.dutyStep hs0 h (fun hk => hds d List.mem_cons_self hk _ r.1.st h)
    refine ih (fun d' hd' => hds d' (List.mem_cons_of_mem _ hd')) _ h1 fun o ho' => ?_
    rcases List.mem_append.1 ho' with ho' | ho'
    · exact ho o ho'
    · exact h2 o ho'

end Consensus.EpbsGoldilocks.SoloRun

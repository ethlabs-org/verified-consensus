module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedMsgs
import ConsensusLean.Lemmas.Model.Candidates
public import ConsensusLeanTest.EpbsGoldilocks.RunKit.Solo.Event4
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.OwnCarriedRun

@[expose] public section

/-! # A solo run: the duties of the tick of time `4` -/

namespace Consensus.EpbsGoldilocks.SoloRun

open Goldilocks Kit Model

variable {S : SoloRun} {it : Wire.Item S.pub1.n} {T : Time} {R : S.Req}

/-- The proposal duty in phase `0` keeps the phase-`0` invariant. -/
theorem Inv.act_propose0 {L : S.Loc} {s : Nat} (h : S.Inv it false T R L) :
    S.Inv it false T R (Family.act L (.propose s)).1 := by
  have hF := h.frame
  have hp := h.clean.erase.proposal (Φ := eraseFrame (Node.frame L.node)) (t := L.time) hF.1
  have hN := h.setAC hp.1 (by rw [blocks_proposal]; exact h.erase)
    (fun _ => (locks_proposal _ _ _).trans (h.locks rfl))
    (fun _ e he => h.votes0 rfl e (by rwa [heads_proposal] at he))
    (obsKeep_step L.key L.node.ac (Node.frame L.node) L.time .proposal (fun h => by cases h))
    (fun e he => by rw [blocks_proposal]; exact h.reqB_erase e he)
    ((obsFrom_step L.key L.node.ac (Node.frame L.node) L.time .proposal).mono
      (by rintro _ ⟨_, ⟨⟩, _⟩))
    ((envFrom_step L.key L.node.ac (Node.frame L.node) L.time .proposal).mono (by rintro _ ⟨⟩))
    (envKeep_step L.key L.node.ac (Node.frame L.node) L.time .proposal)
    ((offerKeep_step L.key L.node.ac (Node.frame L.node) L.time .proposal).mono (by rintro _ ⟨⟩))
  simp only [Family.act]
  split <;> exact hN

/-- Without a restart the node has joined, so it proposes. -/
theorem propRes_some {L : S.Loc} (h : L.node.ac.restartTime = ⊥) : ∃ dh, (S.propRes L).2 =
    some dh := by
  unfold propRes AC.proposal
  have hj : AC.joined S.sp1 (eraseState L.node.ac) L.time := by
    unfold AC.joined
    rw [show (eraseState L.node.ac).restartTime = ⊥ from h]
    exact bot_le
  rw [ite_eq_right_of_eq_false _ _ (eq_false (not_not.2 hj))]
  dsimp only
  generalize AC.walk S.sp1 (eraseState L.node.ac) (eraseFrame (Node.frame L.node)) L.time true = w
  obtain ⟨sc, H, d⟩ := w
  exact ⟨_, rfl⟩

theorem act_propose_eq {L : S.Loc} {s : Nat} (h : L.node.ac.restartTime = ⊥)
    (hk : L.key = S.k0)
    (hit : S.ItemOK (S.itemOf L s)) : (Family.act L (.propose s)).2 =
      [(.item (S.itemOf L s), Wire.carried S.k0 (S.itemOf L s) none)] := by
  obtain ⟨⟨d, hd⟩, heq⟩ := propRes_some h
  simp only [Family.act]
  split
  · rename_i hn
    have h' : (S.propRes L).2 = none := hn
    rw [heq] at h'; cases h'
  · rename_i d' hd' heq'
    have hi := itemOf_some (s := s) heq'
    have hpp : hd'.parentPayload = none := by have := hit.pp; rwa [hi] at this
    have he : hd'.parentPayload.isSome = false := by rw [hpp]; rfl
    simp only [he, Bool.false_eq_true, ↓reduceIte, hk, hi]
    rfl

theorem signed_propose (i : Wire.Item S.pub1.n) (hi : i.slot = 1) (cs : List (Wire.Object S.pub1.n))
    :
    S.run.signedMsgs S.me (.propose 1) [(.item i, cs)] =
      [.mk (.signed S.k0 (.proposer 1)) (.item i) cs] := by
  have hr : Wire.signRole (Msg.item i) = .proposer 1 := by
    change Role.proposer i.slot = _; rw [hi]
  have h1 : S.run.ownKey S.me ∈
    S.run.sel ((protoOf (epbsFamily ep1) S.env).role (Duty.propose 1)) :=
    S.sel_me _ (by rintro s hs ⟨⟩; exact hs rfl)
  have h2 : S.run.ownKey S.me ∈ S.run.sel (Role.proposer 1) := h1
  rw (config := {transparency := .default}) [Model.Run.signedMsgs_eq]
  rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
  simp only [List.filterMap_cons, List.filterMap_nil, hr]
  rw [ite_eq_left_of_eq_true _ _ (eq_true h2), S.ownKey_me]
  rfl

/-- Folding ingest-and-release over good objects of the sync set keeps the invariant. -/
theorem Inv.foldIR {ph : Bool} (hs0 : ph = false → S.sp1.slot T = 0 ∨ T = 4)
    {ds : List (Wire.Item S.pub1.n × Nat)} (hds : ∀ i d, (i, d) ∈ ds → d = S.run.hash i) :
    ∀ (l : List (Wire.Object S.pub1.n)) (u : S.Loc), (∀ x ∈ l, S.ObjGood it ph x ∧ x ∈ R.objs) →
      S.Inv it ph T R u →
      S.Inv it ph T R (l.foldl (fun u x => let v := Family.release (Family.ingest u x ds)
        Family.retry v.pending.length v) u) := by
  intro l
  induction l with
  | nil => intro u _ hu; exact hu
  | cons x l ih =>
    intro u hl hu
    have hv := (hu.ingest (hl x List.mem_cons_self).1 (hl x List.mem_cons_self).2 hds hs0).release
    apply ih _ (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    simpa only [hv.pending, List.length_nil, Family.retry] using hv

/-- The node records its own proposal: it admits `B1` at time `4` and queues its envelope. -/
theorem recordOwn_o4 {R : S.Req} {L : S.Loc} (h : S.Inv S.it1 false 4 R L) (hit : S.ItemOK S.it1)
    (hoS : ∀ x ∈ S.o4.parts, x ∈ R.objs) :
    S.Inv S.it1 true 4 R (Family.recordOwn L S.o4 (digests (P := S.P) S.run.hash S.o4)) ∧
      (S.B1, (4 : Time)) ∈
        (Family.recordOwn L S.o4 (digests (P := S.P) S.run.hash S.o4)).node.ac.blocks ∧
      (∀ P, S.oEnv P ∉ (Family.recordOwn L S.o4 (digests (P := S.P) S.run.hash S.o4)).seen) ∧
      ∃ P : Envelope S.pub1.n, (Model.Msg.data (.ac (.envelope P)), []) ∈
          (Family.recordOwn L S.o4 (digests (P := S.P) S.run.hash S.o4)).outbox ∧
        P.slot = 1 ∧ P.root = S.B1.root ∧ P.payload = S.B1.acPayload.bid.digest ∧
          P.signer = S.k0 := by
  let ds := digests (P := S.P) S.run.hash S.o4
  let K := Family.noteProposals L [S.o4] ds
  have e : Family.recordOwn L S.o4 ds =
      let V := Family.release (Family.ingest K S.o4 ds)
      Family.retry (if L.atTick then 0 else V.pending.length) V := by
    unfold Family.recordOwn; rfl
  rw [e]
  dsimp only
  have hU' : S.Inv S.it1 false 4 R K := h.noteProposals _ _
  generalize K = U at hU' ⊢
  have hn : S.o4 ∉ U.seen := fun hm => by
    have := (hU'.seen _ hm).self
    exact absurd this.1 (by decide)
  have hL : S.Inv S.it1 true 4 R U := hU'.lift (by
    rw [hU'.now]; exact ⟨le_rfl, by exact_mod_cast le_trans (by decide) S.last_ge⟩) hit
  have ho : S.ObjGood S.it1 true S.o4 :=
    objGood_mk ⟨rfl, rfl⟩ (carried_good hit) (fun i hi => by cases hi; rfl)
  have hI := hL.ingest ho (hoS _ (Obj.Contains.refl _)) (digests_ok S.o4)
    (fun h => by cases h)
  have hb := ingest_o4 hU' hit hn
  rw [hI.release.pending, List.length_nil, ite_self, Family.retry]
  obtain ⟨P, hm, hP⟩ :=
    release_env hI hb ((released_ingest U _ _).trans (hU'.released0 rfl))
  refine ⟨hI.release, by rw [release_node]; exact hb, fun Q hQ => ?_, P, hm, hP⟩
  rw [release_seen] at hQ
  have hU0 : S.oEnv Q ∉ U.seen := fun hm => by
    have := ((hU'.seen _ hm).self.2.1 Q rfl).1
    exact absurd this (by decide)
  rcases seen_ingest U S.o4 ds with he | he <;> rw [he] at hQ
  · exact hU0 hQ
  · rcases List.mem_cons.1 hQ with hQ | hQ
    · exact absurd (congrArg Obj.msg hQ) (by simp [oEnv, o4])
    · exact hU0 hQ

theorem mem_closure_self {seen : List S.P.Object} {x : S.P.Object} (h : x ∈ seen) :
    x ∈ closure seen :=
  List.mem_flatMap.2 ⟨x, h, Obj.Contains.refl x⟩

variable (S) in
/-- The requirements after the proposal. -/
noncomputable def Rb (R : S.Req) : S.Req := {R with blocks := (S.B1, (4 : Time)) :: R.blocks}

/-- The proposal duty at the tick of time `4`: the node releases `o4`, admits `B1` and queues
its envelope. -/
theorem propose_step {nd : Model.Node S.P} (h : S.Inv S.it1 false 4 (S.Rs R nd.seen) nd.st)
    (hL : S.itemOf nd.st 1 = S.it1) (hit : S.ItemOK S.it1)
    (hcar : ∀ o ∈ Wire.carried S.k0 S.it1 none, o ∈ closure nd.seen) :
    S.Inv S.it1 true 4 (S.Rs (S.Rb R) (S.run.dutyStep S.me nd (.propose 1)).1.seen)
        (S.run.dutyStep S.me nd (.propose 1)).1.st ∧
      (S.run.dutyStep S.me nd (.propose 1)).2 = [S.o4] ∧
      (∀ P, S.oEnv P ∉ (S.run.dutyStep S.me nd (.propose 1)).1.st.seen) ∧
      ∃ P : Envelope S.pub1.n,
        (Model.Msg.data (.ac (.envelope P)), []) ∈
          (S.run.dutyStep S.me nd (.propose 1)).1.st.outbox ∧
        P.slot = 1 ∧ P.root = S.B1.root ∧ P.payload = S.B1.acPayload.bid.digest ∧
          P.signer = S.k0 := by
  have hsel : S.run.ownKey S.me ∈ S.run.sel ((protoOf (epbsFamily ep1) S.env).role (.propose 1)) :=
    S.sel_me _ (by rintro s hs ⟨⟩; exact hs rfl)
  rw (config := {transparency := .default}) [Run.dutyStep_msgs]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hsel)]
  dsimp only
  have ha : (Family.act nd.st (.propose 1)).2 =
      [(.item S.it1, Wire.carried S.k0 S.it1 none)] := by
    have := act_propose_eq (s := 1) h.rt h.key (hL.symm ▸ hit)
    rwa [hL] at this
  have hsc : S.run.signedMsgs S.me (.propose 1) (Family.act nd.st (.propose 1)).2 = [S.o4] := by
    rw [ha]; exact signed_propose S.it1 hit.slot _
  rw [hsc]
  have hrel : releasable nd.seen S.o4 = true :=
    List.all_eq_true.2 fun x hx => decide_eq_true (hcar x hx)
  simp only [Model.releaseAll]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hrel)]
  dsimp only
  have hA : S.Inv S.it1 false 4 (S.Rs R (nd.seen ++ [show S.P.Object from S.o4]))
      (Family.act nd.st (.propose 1)).1 :=
    h.act_propose0.objs_mono (closure_mono fun x hx => List.mem_append_left _ hx)
  obtain ⟨h1, h2, h3⟩ := recordOwn_o4 hA hit (parts_mem_closure nd.seen _)
  exact ⟨h1.addBlock h2 rfl, rfl, h3⟩

theorem releasable_mono {seen l : List S.P.Object} {c : S.P.Object} (h : releasable seen c = true) :
    releasable (seen ++ l) c = true :=
  List.all_eq_true.2 fun x hx => decide_eq_true
    (closure_mono (fun _ hy => List.mem_append_left _ hy) x (of_decide_eq_true
      (List.all_eq_true.1 h x hx)))

variable (S) in
/-- The requirements after the own sample. -/
noncomputable def Ro (R : S.Req) (u : Time) : S.Req :=
  {R with obs := (S.obs1, u) :: R.obs, envReq := (S.P4, 4) :: R.envReq}

/-- Releasing candidates among which is the envelope binding `B1`: the node records its sample. -/
theorem releaseAll_env {R : S.Req} {P : Envelope S.pub1.n}
    (hP : P.slot = 1 ∧ P.root = S.B1.root ∧ P.payload = S.B1.acPayload.bid.digest ∧
      P.signer = S.k0) :
    ∀ (cands : List S.P.Object) (nd : Model.Node S.P), (∀ c ∈ cands, S.ObjGood S.it1 true c) →
      (∀ c ∈ cands, releasable nd.seen c = true) → S.Inv S.it1 true 4 (S.Rs R nd.seen) nd.st →
      (show S.P.Object from S.oEnv P) ∈ cands →
      (S.oEnv P ∈ nd.st.seen → ∃ τ, (P, τ) ∈ nd.st.node.ac.envelopes) →
      ∃ u ≤ (4 : Time),
        S.Inv S.it1 true 4 (S.Rs (S.Ro R u)
          (releaseAll S.P S.run.hash (S.run.ownKey S.me) nd cands).1.seen)
          (releaseAll S.P S.run.hash (S.run.ownKey S.me) nd cands).1.st ∧
        (show S.P.Object from S.oEnv P) ∈
          (releaseAll S.P S.run.hash (S.run.ownKey S.me) nd cands).2 := by
  intro cands
  induction cands with
  | nil => intro _ _ _ _ hm; cases hm
  | cons c cs ih =>
    intro nd hg hr h hm hsh
    have hrel : releasable nd.seen c = true := hr c List.mem_cons_self
    simp only [Model.releaseAll]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hrel)]
    dsimp only
    have hm' : S.Inv S.it1 true 4 (S.Rs R (nd.seen ++ [c])) nd.st :=
      h.objs_mono (closure_mono fun x hx => List.mem_append_left _ hx)
    have hg' : ∀ c' ∈ cs, S.ObjGood S.it1 true c' := fun c' h' => hg c' (List.mem_cons_of_mem _ h')
    have hr' : ∀ c' ∈ cs, releasable (nd.seen ++ [c]) c' = true :=
      fun c' h' => releasable_mono (hr c' (List.mem_cons_of_mem _ h'))
    by_cases hc : c = S.oEnv P
    · subst hc
      obtain ⟨u, hu, hI⟩ := recordOwn_env hm' hP (hg _ List.mem_cons_self)
        (parts_mem_closure nd.seen _) hsh
      obtain ⟨h1, -⟩ :=
        Inv.releaseAll (R := S.Ro R u) (fun h => by cases h) cs ⟨_, nd.seen ++ [_]⟩ hg' hI
      exact ⟨u, hu, h1, List.mem_cons_self⟩
    · have hm2 := List.mem_of_ne_of_mem (Ne.symm hc) hm
      obtain ⟨u, hu, h1, h2⟩ := ih ⟨_, nd.seen ++ [c]⟩ hg' hr'
        (hm'.recordOwn (hg c List.mem_cons_self) (parts_mem_closure nd.seen c) (digests_ok c)
          (fun h => by cases h)) hm2
        (hm'.recordOwnSH (hg c List.mem_cons_self) (parts_mem_closure nd.seen c) (digests_ok c)
          (fun h => by cases h) (o := S.oEnv P) rfl (by
            change (S.oEnv P).auth = _
            rw [hP.2.2.2]; rfl) rfl (hP.2.1 ▸ blk_root_ne _) hsh)
      exact ⟨u, hu, h1, List.mem_cons_of_mem _ h2⟩

/-- The receive duty at time `4` releases the queued envelope and records the own sample. -/
theorem receive_step {R : S.Req} {nd : Model.Node S.P} (h : S.Inv S.it1 true 4 (S.Rs R nd.seen)
    nd.st)
    {P : Envelope S.pub1.n} (hmem : (Model.Msg.data (.ac (.envelope P)), []) ∈ nd.st.outbox)
    (hP : P.slot = 1 ∧ P.root = S.B1.root ∧ P.payload = S.B1.acPayload.bid.digest ∧ P.signer = S.k0)
    (hns : S.oEnv P ∉ nd.st.seen) :
    ∃ u ≤ (4 : Time),
      S.Inv S.it1 true 4 (S.Rs (S.Ro R u) (S.run.dutyStep S.me nd (.receive 4)).1.seen)
        (S.run.dutyStep S.me nd (.receive 4)).1.st ∧
      (show S.P.Object from S.oEnv P) ∈ (S.run.dutyStep S.me nd (.receive 4)).2 := by
  have hselR : S.run.ownKey S.me ∈ S.run.sel ((protoOf (epbsFamily ep1) S.env).role (.receive 4)) :=
    S.sel_me _ (by rintro s hs ⟨⟩)
  obtain ⟨hA, -⟩ := h.act_receive
  have hout : (Family.act nd.st (.receive 4)).2 =
      nd.st.outbox ++ nd.st.forwards.map Family.forwardCandidate := by
    simp only [Family.act]
    rw [h.inbox, List.foldl_nil]
  have hsplit : S.run.signedMsgs S.me (.receive 4) (Family.act nd.st (.receive 4)).2 =
      S.run.signedMsgs S.me (.receive 4) nd.st.outbox ++
        S.run.signedMsgs S.me (.receive 4) (nd.st.forwards.map Family.forwardCandidate) := by
    rw [hout]
    rw (config := {transparency := .default}) [Model.Run.signedMsgs_eq,
      Model.Run.signedMsgs_eq, Model.Run.signedMsgs_eq]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hselR), ite_eq_left_of_eq_true _ _ (eq_true hselR),
      ite_eq_left_of_eq_true _ _ (eq_true hselR)]
    exact List.filterMap_append
  have hgood (cs : List (Family.Candidate S.pub1.n)) (hO : S.OutGood S.it1 true R cs) :
      ∀ c ∈ S.run.signedMsgs S.me (.receive 4) cs, S.ObjGood S.it1 true c := by
    intro c hc
    rw (config := {transparency := .default}) [Model.Run.signedMsgs_eq] at hc
    rw [ite_eq_left_of_eq_true _ _ (eq_true hselR)] at hc
    obtain ⟨⟨m, cs⟩, hm, hfa⟩ := List.mem_filterMap.1 hc
    dsimp only at hfa
    split at hfa
    · cases hfa
      refine objGood_mk (hO _ hm).1 (fun o ho => (hO _ hm).2 o ho) (fun i hi => ?_)
      have hg := (hO _ hm).1
      subst hi
      obtain ⟨-, he⟩ := hg
      change Auth.signed (S.run.ownKey S.me) (Role.proposer i.slot) = _
      rw [he, (h.item rfl).slot, S.ownKey_me]
    · cases hfa
  have hcs : ∀ c ∈ S.run.signedMsgs S.me (.receive 4) nd.st.outbox,
      S.ObjGood S.it1 true c ∧ releasable nd.seen c = true := by
    intro c hc
    refine ⟨hgood _ (fun c hc => ⟨(h.outbox c hc).1, (h.outbox c hc).2⟩) c hc, ?_⟩
    rw (config := {transparency := .default}) [Model.Run.signedMsgs_eq] at hc
    rw [ite_eq_left_of_eq_true _ _ (eq_true hselR)] at hc
    obtain ⟨⟨m, cs⟩, hm, hfa⟩ := List.mem_filterMap.1 hc
    dsimp only at hfa
    split at hfa
    · cases hfa
      exact List.all_eq_true.2 fun x hx => decide_eq_true (h.syncO _ hm x hx)
    · cases hfa
  have hin : (show S.P.Object from S.oEnv P) ∈
      S.run.signedMsgs S.me (.receive 4) nd.st.outbox := by
    rw (config := {transparency := .default}) [Model.Run.signedMsgs_eq]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hselR)]
    refine List.mem_filterMap.2 ⟨_, hmem, ?_⟩
    dsimp only
    split
    · rw [S.ownKey_me]; rfl
    · exact (‹_ ∉ _› (S.sel_me _ (by rintro s hs ⟨⟩))).elim
  have hseen : (Family.act nd.st (.receive 4)).1.seen = nd.st.seen := by
    simp only [Family.act]
    rw [h.inbox, List.foldl_nil]
  rw (config := {transparency := .default}) [Run.dutyStep_msgs]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hselR)]
  dsimp only
  rw [hsplit, Consensus.Model.releaseAll_append]
  obtain ⟨u, hu, h1, h2⟩ := releaseAll_env hP _ ⟨(Family.act nd.st (.receive 4)).1, nd.seen⟩
    (fun c hc => (hcs c hc).1) (fun c hc => (hcs c hc).2) hA hin (fun hm => by
      exfalso
      change S.oEnv P ∈ (Family.act nd.st (.receive 4)).1.seen at hm
      rw [hseen] at hm
      exact hns hm)
  have hF : S.OutGood S.it1 true R (nd.st.forwards.map Family.forwardCandidate) := h.forwards_good
  obtain ⟨h3, -⟩ := Inv.releaseAll (R := S.Ro R u) (fun h => by cases h) _ _ (hgood _ hF) h1
  exact ⟨u, hu, h3, List.mem_append_left _ h2⟩

theorem duties4 :
    S.P.duties ((4 : Nat) : Int) = [.tick 4, .propose 1, .receive 4, .release, .attest, .retry] :=
      by
  change (protoOf (epbsFamily ep1) (⟨1, one_pos, fun _ _ => true⟩ : Env (Fin 1))).duties _ = _
  rfl

/-- The tick of time `4`, duty by duty. -/
theorem tick4_eq : S.run.tick (S.run.stateBefore 4 S.me) S.me ((4 : Nat) : Int) =
    let s1 := S.run.dutyStep S.me S.nd4 (.tick 4)
    let s2 := S.run.dutyStep S.me s1.1 (.propose 1)
    let s3 := S.run.dutyStep S.me s2.1 (.receive 4)
    let s4 := S.run.dutyStep S.me s3.1 .release
    let s5 := S.run.dutyStep S.me s4.1 .attest
    let s6 := S.run.dutyStep S.me s5.1 .retry
    let g := releaseAll S.P S.run.hash (S.run.ownKey S.me) s6.1 (gossipCandidates S.P s6.1.st 4)
    (g.1, (((((([] ++ s1.2) ++ s2.2) ++ s3.2) ++ s4.2) ++ s5.2) ++ s6.2) ++ g.2) := by
  rw [S.run.tick_of_awake _ _ _ (S.awake_me _)]
  unfold Run.runDuties
  rw [duties4]
  rfl

variable (S) in
/-- The requirements from the tick of time `4` on. -/
noncomputable def R4 (u : Time) : S.Req := S.Ro (S.Rb S.R0) u

/-- The tick of time `4`: the node proposes `o4`, releases the envelope binding `B1` and records
its sample of `B1`'s payload by time `4`. -/
theorem inv_event4 (S : SoloRun) : ∃ u ≤ (4 : Time), ∃ P : Envelope S.pub1.n,
    (P.slot = 1 ∧ P.root = S.B1.root ∧ P.payload = S.B1.acPayload.bid.digest ∧ P.signer = S.k0) ∧
    S.Inv S.it1 true 4 (S.Rs (S.R4 u) (S.run.stateBefore 5 S.me).seen)
      (S.run.stateBefore 5 S.me).st ∧
    (show S.P.Object from S.o4) ∈ S.run.releasesAt 4 ∧
    (show S.P.Object from S.oEnv P) ∈ S.run.releasesAt 4 ∧
    ∀ o ∈ S.run.releasesAt 4, S.ObjGood S.it1 true o := by
  rw [node_succ 4 (by have := S.last_ge; omega), releasesAt_eq 4 (by have := S.last_ge; omega),
    tick4_eq]
  dsimp only
  have h3 := inv_slot0 (S := S) 4 le_rfl
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))] at h3
  have hc : S.Inv S.it1 false 4 (S.Rs S.R0 S.nd4.seen) S.nd4.st := h3.clock (by decide)
    (fun h => by cases h)
  obtain ⟨h1, g1⟩ :=
    Inv.dutyStep (fun _ => Or.inr rfl) hc (fun _ => hc.act_tick (fun _ => Or.inr rfl))
  have hit : S.ItemOK S.it1 := itemOf_ok h1 (by rw [show S.L4.time = 4 from h1.now]; rfl)
  have hcar : ∀ o ∈ Wire.carried S.k0 S.it1 none,
      o ∈ closure (S.run.dutyStep S.me S.nd4 (.tick 4)).1.seen := by
    have hseen := propose_carried_seen (r := S.R) S.valid (S.tick 4 (by have := S.last_ge; omega))
      (ds₁ := [.tick 4]) duties4
    exact fun o ho => h1.syncS o
      (hseen _ (by erw [act_propose_eq h1.rt h1.key hit]; exact List.mem_singleton_self _) o ho)
  obtain ⟨h2, r2, hns, P, hmem, hP⟩ := propose_step h1 rfl hit hcar
  obtain ⟨-, g3⟩ := Inv.dutyStep (fun h => by cases h) h2 (fun _ => h2.act_receive)
  obtain ⟨u, hu, h3', r3⟩ := receive_step h2 hmem hP (hns P)
  obtain ⟨h4, g4⟩ := Inv.dutyStep (fun h => by cases h) h3' (fun _ => h3'.act_release)
  obtain ⟨h5, g5⟩ := Inv.dutyStep (fun h => by cases h) h4 (fun _ => h4.act_attest)
  obtain ⟨h6, g6⟩ := Inv.dutyStep (fun h => by cases h) h5 (fun _ => h5.act_retry)
  obtain ⟨h7, g7⟩ := Inv.releaseAll (fun h => by cases h) _ _ h6.gossip h6
  have g2 : ∀ o ∈ (S.run.dutyStep S.me (S.run.dutyStep S.me S.nd4 (.tick 4)).1 (.propose 1)).2,
      S.ObjGood S.it1 true o := by
    rw [r2]
    intro o ho
    obtain rfl : o = _ := List.mem_singleton.1 ho
    exact objGood_mk (it := S.it1) (ph := true) (m := .item S.it1) ⟨rfl, rfl⟩
      (carried_good hit) (fun i hi => by cases hi; rfl)
  refine ⟨u, hu, P, hP, h7, ?_, ?_, ?_⟩
  · refine List.mem_append_left _ ?_
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _
        (List.mem_append_right _ (by rw [r2]; exact List.mem_singleton_self _)))))
  · refine List.mem_append_left _ ?_
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ r3)))
  · intro o ho
    simp only [List.mem_append, List.nil_append] at ho
    rcases ho with (((((ho | ho) | ho) | ho) | ho) | ho) | ho
    · exact (g1 o ho).mono
    · exact g2 o ho
    · exact g3 o ho
    · exact g4 o ho
    · exact g5 o ho
    · exact g6 o ho
    · exact h6.gossip o (g7 o ho)

end Consensus.EpbsGoldilocks.SoloRun

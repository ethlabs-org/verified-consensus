module
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.NoEarlyCopyRun
import all ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ItemLog
import all ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.MsgRelease

/-! # One induction over an ePBS event

Prototype, checked at `ac245c2c94`. `EventInd` replaces the ladder of `releaseAllLog`, `dutyStepLog`,
`runDutiesLog`, `tickLog` and `deliverLog` lemmas that each invariant repeats. Two existing ladders are
rebuilt with it: `ItemLog` (`itemInd`) and `MsgRelease` (`pubInd`). -/

namespace Consensus.EpbsGoldilocks.CallLog
open Family Wire
variable {ep : EpbsParams} {V : Type} [Fintype V] {E : Env V}
  (ρ : Model.Run (epbsFamily ep) E) (y : V)

/-- What one node does inside an event. `J nd R ℓ cs`: at node `nd`, with the objects `R` released
and the calls `ℓ` made since the start `nd₀`, and the candidates `cs` still to be released. Each
field is one step; `EventInd.run` carries `J` through the whole event. -/
structure EventInd (nd₀ : EngineNode ep E)
    (J : EngineNode ep E → List (Model.protoOf (epbsFamily ep) E).Object →
      List (LogEntry (params nd₀.st)) → List (Model.protoOf (epbsFamily ep) E).Object → Prop) :
    Prop where
  record : ∀ nd R ℓ c cs d, J nd R ℓ (c :: cs) → J ⟨(recordOwnLog nd.st c
    (Model.digests (P := Model.protoOf (epbsFamily ep) E) ρ.hash c) d).1, nd.seen ++ [c]⟩
    (R ++ [c]) (ℓ ++ (recordOwnLog nd.st c
      (Model.digests (P := Model.protoOf (epbsFamily ep) E) ρ.hash c) d).2) cs
  skip : ∀ nd R ℓ c cs, Model.releasable nd.seen c = false → J nd R ℓ (c :: cs) → J nd R ℓ cs
  act : ∀ nd R ℓ d, ρ.ownKey y ∈ ρ.sel ((Model.protoOf (epbsFamily ep) E).role d) → J nd R ℓ [] →
    J ⟨(actLog nd.st d).1.1, nd.seen⟩ R (ℓ ++ (actLog nd.st d).2)
      (ρ.signedCandidate y d (actLog nd.st d).1.2)
  gossip : ∀ nd R ℓ t, J nd R ℓ [] →
    J nd R ℓ (Model.gossipCandidates (Model.protoOf (epbsFamily ep) E) nd.st t)

variable {ρ y} {nd₀ : EngineNode ep E}
  {J : EngineNode ep E → List (Model.protoOf (epbsFamily ep) E).Object →
    List (LogEntry (params nd₀.st)) → List (Model.protoOf (epbsFamily ep) E).Object → Prop}

theorem EventInd.releaseAll (h : EventInd ρ y nd₀ J) (d : Option Duty) :
    ∀ cs nd R ℓ, J nd R ℓ cs → J (releaseAllLog ρ y d nd cs).1.1
      (R ++ (releaseAllLog ρ y d nd cs).1.2) (ℓ ++ (releaseAllLog ρ y d nd cs).2) [] := by
  intro cs
  induction cs with
  | nil => intro nd R ℓ hJ; simpa [releaseAllLog] using hJ
  | cons c cs ih =>
    intro nd R ℓ hJ
    unfold releaseAllLog
    dsimp only
    split
    · simpa only [List.append_assoc, List.singleton_append] using
        ih _ _ _ (h.record nd R ℓ c cs d hJ)
    · rename_i hb
      exact ih _ _ _ (h.skip nd R ℓ c cs (Bool.eq_false_iff.mpr fun hr =>
        hb (by rw [Bool.and_eq_true]; exact ⟨hr, rfl⟩)) hJ)

theorem EventInd.duties (h : EventInd ρ y nd₀ J) (ds : List Duty) :
    ∀ (r : (EngineNode ep E × List (Model.protoOf (epbsFamily ep) E).Object) ×
        List (LogEntry (params nd₀.st))) , J r.1.1 r.1.2 r.2 [] →
      let u := ds.foldl (fun (r : (EngineNode ep E ×
          List (Model.protoOf (epbsFamily ep) E).Object) × List (LogEntry (params nd₀.st))) d =>
        let u := dutyStepLog ρ y r.1.1 d
        ((u.1.1, r.1.2 ++ u.1.2), r.2 ++ u.2)) r
      J u.1.1 u.1.2 u.2 [] := by
  induction ds with
  | nil => exact fun _ h => h
  | cons d ds ih =>
    intro r hJ
    refine ih _ ?_
    unfold dutyStepLog
    dsimp only
    split
    · simpa only [List.append_assoc] using
        h.releaseAll (some d) _ _ _ _ (h.act r.1.1 r.1.2 r.2 d (by assumption) hJ)
    · simpa using hJ

/-- **A tick** of an awake node carries `J` from its clocked start to its end. -/
theorem EventInd.tick {nd : EngineNode ep E} {t : Time} (hw : E.awake y t = true)
    (h : EventInd ρ y nd J) (h₀ : J ⟨(Model.protoOf (epbsFamily ep) E).clock nd.st t
      (Model.mempool ρ.inbox y t), nd.seen⟩ [] [] []) :
    J (tickLog ρ nd y t).1.1 (tickLog ρ nd y t).1.2 (tickLog ρ nd y t).2 [] := by
  unfold tickLog
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true hw)]
  exact h.releaseAll none _ _ _ _ (h.gossip _ _ _ t (h.duties _ ((_, []), []) h₀))

/-- **A delivery** carries `J` from the node that queued the object to its end. -/
theorem EventInd.deliver {nd : EngineNode ep E} {o : (Model.protoOf (epbsFamily ep) E).Object}
    {t : Time} (h : EventInd ρ y nd J) (h₀ : J ⟨(Model.protoOf (epbsFamily ep) E).process nd.st o
      (Model.digests (P := Model.protoOf (epbsFamily ep) E) ρ.hash o), nd.seen ++ [o]⟩ [] [] []) :
    J (deliverLog ρ nd y o t).1.1 (deliverLog ρ nd y o t).1.2 (deliverLog ρ nd y o t).2 [] := by
  unfold deliverLog
  exact h.releaseAll none _ _ _ _ (h.gossip _ _ _ t (h.duties _ ((_, []), []) h₀))

/-! ## The item invariant of `ItemLog` -/

theorem itemInd (nd₀ : EngineNode ep E) : EventInd ρ y nd₀ fun nd _ ℓ _ =>
    ItemLogged ρ.hash nd₀.st nd.st ℓ ∧ PendDs ρ.hash nd.st ∧ InboxDs ρ.hash nd.st where
  record nd _ _ c _ d := fun ⟨h₁, h₂, h₃⟩ => by
    obtain ⟨h₄, h₅⟩ := recordOwnLog_itemLogged (hash := ρ.hash) nd.st c
      (Model.digests ρ.hash c) d (dsFor_digests c c (mem_parts_self c)) h₂
    exact ⟨ItemLogged.trans h₁ h₄, h₅, h₃.of_inbox
      ((congrArg Local.inbox (recordOwnLog_state nd.st c _ d)).trans (recordOwn_inbox nd.st c _))⟩
  skip _ _ _ _ _ _ h := h
  act nd _ _ d _ := fun ⟨h₁, h₂, h₃⟩ => by
    obtain ⟨h₄, h₅⟩ := actLog_itemLogged nd.st d h₂ h₃
    have e := congrArg (·.1.inbox) (actLog_state nd.st d)
    exact ⟨ItemLogged.trans h₁ h₄, h₅, (act_inbox nd.st d).elim
      (fun h => h₃.of_inbox (e.trans h)) fun h => inboxDs_nil (e.trans h)⟩
  gossip _ _ _ _ h := h

theorem tick_items (nd : EngineNode ep E) (t : Time) (h : PendDs ρ.hash nd.st)
    (hin : InboxDs ρ.hash nd.st) :
    ItemLogged ρ.hash nd.st (tickLog ρ nd y t).1.1.st (tickLog ρ nd y t).2 ∧
      PendDs ρ.hash (tickLog ρ nd y t).1.1.st ∧ InboxDs ρ.hash (tickLog ρ nd y t).1.1.st := by
  have h₀ : ItemLogged ρ.hash nd.st ((Model.protoOf (epbsFamily ep) E).clock nd.st t
      (Model.mempool ρ.inbox y t)) [] := ItemLogged.of_eq (fun _ => rfl) rfl _
  by_cases hw : E.awake y t = true
  · exact (itemInd nd).tick hw ⟨h₀, h, hin⟩
  · unfold tickLog
    rw [ite_eq_right_of_eq_false _ _ (eq_false hw)]
    exact ⟨h₀, h, hin⟩

theorem deliver_items (nd : EngineNode ep E) (o) (t : Time) (h : PendDs ρ.hash nd.st)
    (hin : InboxDs ρ.hash nd.st) :
    ItemLogged ρ.hash nd.st (deliverLog ρ nd y o t).1.1.st (deliverLog ρ nd y o t).2 ∧
      PendDs ρ.hash (deliverLog ρ nd y o t).1.1.st ∧
      InboxDs ρ.hash (deliverLog ρ nd y o t).1.1.st := by
  refine (itemInd nd).deliver ⟨ItemLogged.of_eq (fun _ => rfl) rfl _, h, fun e he => ?_⟩
  rcases List.mem_append.mp he with he | he
  · exact hin e he
  · obtain rfl := List.mem_singleton.mp he
    exact fun x hx => dsFor_digests o x hx

variable (ρ y) in
/-- `O` is signed by the node, is no attestation, and says `m` or carries an object that does. -/
def Says (O : (Model.protoOf (epbsFamily ep) E).Object) (m : Message (Model.pubOf E).n) : Prop :=
  O.signer? = some (ρ.ownKey y) ∧ (∀ a, O.msg ≠ .data (.fg a)) ∧
    ∃ o, (o ∈ O.carried ∨ o = O) ∧ o.msg = .data (.ac m) ∧ authentic o m

/-- What a draining duty owes becomes a candidate that says `m` and that the engine releases. -/
theorem drained_says (d : Duty) (nd : EngineNode ep E) (h : EI ρ y nd) {U : Local ep _}
    (hg : Grows nd.st U) {m : Message (Model.pubOf E).n}
    (hd : ρ.ownKey y ∈ ρ.sel ((Model.protoOf (epbsFamily ep) E).role d))
    (ho : OutOK nd.seen m U ∨ FwdOK nd.seen m U) :
    ∃ c ∈ ρ.signedCandidate y d (U.outbox ++ U.forwards.map forwardCandidate),
      Says ρ y c m ∧ ∀ z ∈ c.carried, InCl nd.seen z := by
  obtain ⟨-, hk, hh, hp, hl⟩ := (eI_iff ρ y nd).mp h
  obtain ⟨-, -, hgk, hro⟩ := (grows_iff _ _).mp hg
  have hro' := (roles_eq U).symm.trans (hro.trans (roles_eq (nd.st : Local ep _)))
  have hkU : U.key = ρ.ownKey y := hgk.trans hk
  rcases ho with ho | ho
  · obtain ⟨⟨ps, hps, hcl⟩, hr⟩ := (outOK_iff _ _ _).mp ho
    have hrole : ρ.ownKey y ∈ ρ.sel (msgRole m) := by
      rcases hr with ⟨a, rfl, -, hm⟩ | ⟨b, rfl, -, hm⟩
      · exact hh a.slot ((congrFun (congrArg Prod.fst hro') a.slot).symm.trans hm)
      · exact hp b.slot ((congrFun (congrArg Prod.snd hro') b.slot).symm.trans hm)
    refine ⟨_, mem_signedCandidate ρ y d _ (List.mem_append_left _ hps) hd hrole,
      ⟨rfl, fun a ha => (by cases ha), _, Or.inr rfl, rfl, ?_⟩, hcl⟩
    rcases hr with ⟨a, rfl, ha, -⟩ | ⟨b, rfl, hb, -⟩
    · change Model.Auth.signed _ _ = _; rw [← hkU, ha]; rfl
    · change Model.Auth.signed _ _ = _; rw [← hkU, hb]; rfl
  · obtain ⟨⟨t, fm, cs⟩, hf, hfm, hcl, z, hz, hzm, hza⟩ := (fwdOK_iff _ _ _).mp ho
    simp only at hfm hcl hz
    subst hfm
    exact ⟨_, mem_signedCandidate ρ y d _ (List.mem_append_right _
      (List.mem_map_of_mem (f := forwardCandidate) hf)) hd hl,
      ⟨rfl, fun a ha => (by cases ha), z, Or.inl hz, hzm, hza⟩, hcl⟩

/-- Every networked message a call of the event emits or newly holds is published, queued in the
outbox, or said by a candidate that the engine will release. -/
theorem pubInd (nd₀ : EngineNode ep E) {m : Message (Model.pubOf E).n} (hn : Networked m) :
    EventInd ρ y nd₀ fun nd R ℓ cs => EI ρ y nd ∧
      (∀ c ∈ cs, ∀ m', c.msg = .data (.ac m') → c.signer? = some (ρ.ownKey y)) ∧
      ∀ e ∈ ℓ, EmitAdmit e m → Pub ρ y R m ∨ OutOK nd.seen m nd.st ∨
        ∃ c ∈ cs, Says ρ y c m ∧ ∀ z ∈ c.carried, InCl nd.seen z where
  record nd R ℓ c cs d := fun ⟨h, hcs, hℓ⟩ => by
    have hS := ((eI_iff ρ y nd).mp h).1.mono (List.subset_append_left nd.seen [c])
    obtain ⟨a₁, a₂, a₃⟩ := recordOwnLog_pub nd.st c
      (Model.digests (P := Model.protoOf (epbsFamily ep) E) ρ.hash c) d hS
      (InCl.of_mem (List.mem_append_right _ List.mem_cons_self))
    have pub (h : Says ρ y c m) : Pub ρ y (R ++ [c]) m := ⟨c, by simp, h⟩
    refine ⟨h.grows a₁ a₂, fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc'), fun e he hea => ?_⟩
    rcases List.mem_append.mp he with he | he
    · rcases hℓ e he hea with hp | hO | ⟨c', hc', hs, hcl⟩
      · exact .inl (hp.mono (List.subset_append_left _ _))
      · exact .inr (.inl ((hO.grows a₂).mono (List.subset_append_left _ _)))
      · rcases List.mem_cons.mp hc' with rfl | hc'
        · exact .inl (pub hs)
        · exact .inr (.inr ⟨c', hc', hs, fun z hz =>
            (hcl z hz).mono (List.subset_append_left _ _)⟩)
    · rcases a₃ e he m hn hea with hO | ⟨hm, hau⟩
      · exact .inr (.inl hO)
      · exact .inl (pub ⟨hcs c List.mem_cons_self m hm, fun a ha => (by cases ha.symm.trans hm),
          c, .inr rfl, hm, hau⟩)
  skip nd R ℓ c cs hr := fun ⟨h, hcs, hℓ⟩ =>
    ⟨h, fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc'), fun e he hea => by
      refine (hℓ e he hea).imp_right (Or.imp_right fun ⟨c', hc', hs, hcl⟩ => ?_)
      rcases List.mem_cons.mp hc' with rfl | hc'
      · refine absurd (List.all_eq_true.mpr fun z hz => ?_) (Bool.eq_false_iff.mp hr)
        obtain ⟨w, hw, hwz⟩ := inCl_iff.mp (hcl z hz)
        exact decide_eq_true (List.mem_flatMap.mpr ⟨w, hw, hwz⟩)
      · exact ⟨c', hc', hs, hcl⟩⟩
  act nd R ℓ d hd := fun ⟨h, _, hℓ⟩ => by
    have hsig := signedCandidate_signer ρ y d (actLog (nd.st : Local ep _) d).1.2
    obtain ⟨hMI, ⟨hg, hq⟩ | ⟨U, hU, hg, hdr, hob⟩⟩ := actLog_pub (S := nd.seen)
      (nd.st : Local ep _) d ((eI_iff ρ y nd).mp h).1
    · refine ⟨h.grows hMI hg, fun c hc _ _ => hsig c hc, fun e he hea => ?_⟩
      rcases List.mem_append.mp he with he | he
      · rcases hℓ e he hea with hp | hO | ⟨_, hc, _⟩
        · exact .inl hp
        · exact .inr (.inl (hO.grows hg))
        · cases hc
      · exact absurd hea (hq e he m)
    · have hdr' := (drains_iff _ _).mp hdr
      have cand (ho : OutOK nd.seen m U ∨ FwdOK nd.seen m U) := drained_says d nd h hg hd ho
      rw [show U.outbox ++ U.forwards.map forwardCandidate = (actLog (nd.st : Local ep _) d).1.2
        by rw [hdr']] at cand
      refine ⟨h.keep hMI ?_ ?_, fun c hc _ _ => hsig c hc, fun e he hea => ?_⟩
      · rw [hdr']; exact ((grows_iff _ _).mp hg).2.2.1
      · rw [hdr']
        exact (roles_eq _).trans ((roles_eq U).symm.trans ((grows_iff _ _).mp hg).2.2.2)
      · rcases List.mem_append.mp he with he | he
        · rcases hℓ e he hea with hp | hO | ⟨_, hc, _⟩
          · exact .inl hp
          · exact .inr (.inr (cand (.inl (hO.grows hg))))
          · cases hc
        · exact .inr (.inr (cand ((owes_iff _ _ _).mp (hob e he) m hn hea)))
  gossip nd R ℓ t := fun ⟨h, _, hℓ⟩ =>
    ⟨h, fun c hc m' hm => absurd hm (gossip_not_ac _ t c hc m'), fun e he hea =>
      (hℓ e he hea).imp_right (Or.imp_right fun ⟨_, hc, _⟩ => by cases hc)⟩

end Consensus.EpbsGoldilocks.CallLog

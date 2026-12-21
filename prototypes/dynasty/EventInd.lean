module
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.NoEarlyCopyRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.EventInd
import all ConsensusLean.Instances.EpbsGoldilocks.Lemmas.EventInd
import all ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.MsgRelease

/-! # `MsgRelease` on the shared event induction

Prototype for lane M2, checked at 7f08bd9fd5 (`work/fradamt/event-induction`). `eventInd_of_log`
takes the obligations on the logged ePBS operations; `pubInd` is the engine part of `MsgRelease`. -/

namespace Consensus.EpbsGoldilocks.CallLog
open Family Wire
variable {ep : EpbsParams} {V : Type} [Fintype V] {E : Env V}
  {ρ : Model.Run (epbsFamily ep) E} {y : V}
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

/-- The engine induction for ePBS, with the obligations stated on the logged operations. -/
theorem eventInd_of_log {L₀ : Local ep (Model.pubOf E)}
    {Due : (Model.protoOf (epbsFamily ep) E).Duty → Prop}
    {J : EngineNode ep E → List (Model.protoOf (epbsFamily ep) E).Object →
      List (LogEntry (params L₀)) → List (Model.protoOf (epbsFamily ep) E).Object → Prop}
    (record : ∀ nd R ℓ c cs d, J nd R ℓ (c :: cs) → J ⟨(recordOwnLog nd.st c
      (Model.digests (P := Model.protoOf (epbsFamily ep) E) ρ.hash c) d).1, nd.seen ++ [c]⟩
      (R ++ [c]) (ℓ ++ (recordOwnLog nd.st c
        (Model.digests (P := Model.protoOf (epbsFamily ep) E) ρ.hash c) d).2) cs)
    (skip : ∀ nd R ℓ c cs, ¬ Model.Accepts (Model.protoOf (epbsFamily ep) E) nd.seen c →
      J nd R ℓ (c :: cs) → J nd R ℓ cs)
    (act : ∀ nd R ℓ d, Due d → ρ.ownKey y ∈ ρ.sel ((Model.protoOf (epbsFamily ep) E).role d) →
      J nd R ℓ [] → J ⟨(actLog nd.st d).1.1, nd.seen⟩ R (ℓ ++ (actLog nd.st d).2)
        (ρ.signedCandidate y d (actLog nd.st d).1.2))
    (gossip : ∀ nd R ℓ t, J nd R ℓ [] →
      J nd R ℓ (Model.gossipCandidates (Model.protoOf (epbsFamily ep) E) nd.st t)) :
    ρ.EventInd (stepCalls L₀) y Due J where
  record nd R ℓ c cs d _ hJ :=
    cast (congrArg (fun L => J ⟨L, nd.seen ++ [c]⟩ (R ++ [c]) _ cs) (recordOwnLog_state _ _ _ _)) <|
      record nd R ℓ c cs d hJ
  skip := skip
  act nd R ℓ d hD hd hJ :=
    cast (congrArg (fun x : _ × _ => J ⟨x.1, nd.seen⟩ R _ (ρ.signedCandidate y d x.2))
      (actLog_state _ _)) <| act nd R ℓ d hD hd hJ
  gossip := gossip

/-- Every networked message a call of the event emits or newly holds is published, queued in the
outbox, or said by a candidate that the engine will release. -/
theorem pubInd (L₀ : Local ep (Model.pubOf E)) {m : Message (Model.pubOf E).n} (hn : Networked m)
    (Due : (Model.protoOf (epbsFamily ep) E).Duty → Prop) :
    ρ.EventInd (stepCalls L₀) y Due fun nd R ℓ cs => EI ρ y nd ∧
      (∀ c ∈ cs, ∀ m', c.msg = .data (.ac m') → c.signer? = some (ρ.ownKey y)) ∧
      ∀ e ∈ ℓ, EmitAdmit e m → Pub ρ y R m ∨ OutOK nd.seen m nd.st ∨
        ∃ c ∈ cs, Says ρ y c m ∧ ∀ z ∈ c.carried, InCl nd.seen z := by
  refine eventInd_of_log (fun nd R ℓ c cs d => fun ⟨h, hcs, hℓ⟩ => by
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
    ) (fun nd R ℓ c cs hr => fun ⟨h, hcs, hℓ⟩ =>
    have hr : ¬ Model.releasable nd.seen c = true := fun h =>
      hr ((Model.accepts_iff _ _ _).mpr ⟨h, rfl⟩)
    ⟨h, fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc'), fun e he hea => by
      refine (hℓ e he hea).imp_right (Or.imp_right fun ⟨c', hc', hs, hcl⟩ => ?_)
      rcases List.mem_cons.mp hc' with rfl | hc'
      · refine absurd (List.all_eq_true.mpr fun z hz => ?_) hr
        obtain ⟨w, hw, hwz⟩ := inCl_iff.mp (hcl z hz)
        exact decide_eq_true (List.mem_flatMap.mpr ⟨w, hw, hwz⟩)
      · exact ⟨c', hc', hs, hcl⟩⟩
    ) (fun nd R ℓ d _ hd => fun ⟨h, _, hℓ⟩ => by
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
    ) (fun nd R ℓ t => fun ⟨h, _, hℓ⟩ =>
    ⟨h, fun c hc m' hm => absurd hm (gossip_not_ac _ t c hc m'), fun e he hea =>
      (hℓ e he hea).imp_right (Or.imp_right fun ⟨_, hc, _⟩ => by cases hc)⟩)

end Consensus.EpbsGoldilocks.CallLog

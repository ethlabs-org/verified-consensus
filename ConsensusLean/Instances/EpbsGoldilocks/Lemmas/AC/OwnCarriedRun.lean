module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedMsgs
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.OwnCarried
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.WrapRun
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Provenance
import ConsensusLean.Lemmas.Model.Credentials
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Carried
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OffersBacked
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ReceiptFG
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Blocked

/-! # What a node releases carries AC messages it has seen

A draining duty releases its outbox candidates before its forwards; the node's own emission
that a forward carries is released and recorded, so marked seen, before it. Every AC message an
object a node releases carries is in its `seen` list after the event, and no released object is
of a later slot than its event (`release_carried_seen_own`, `released_now`). A proposal carries
only objects its proposer has seen (`propose_carried_seen`), so every carried object of a release
is seen or signed by the node (`carried_seen_of_release`). -/

public section

namespace Consensus.EpbsGoldilocks

open Family Wire Model

namespace Family

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

section Engine

variable (r : (epbsSystem ep V).Run) (v : V)

/-- The carried-objects invariant of the node, whose permissions are its HEAD and PTC seats. -/
abbrev CarriedCut (L : Local ep (pubOf r.1)) (C : List (Candidate (pubOf r.1).n) := [])
    (F : List (Forward (pubOf r.1).n) := []) : Prop :=
  CQ (r.2.ownKey v) (fun s => r.2.ownKey v ∈ r.2.sel (.c1 s))
    (fun s => r.2.ownKey v ∈ r.2.sel (.ptc s)) C F L

/-- **What an event at time `T` keeps**, beside the wrapper invariant: the carried-objects
invariant, and every object released so far carries AC messages the node has seen and is not of a
future slot. The clock reads at most `T`, and `T` at a tick. -/
private structure Carrying (T : Time) (tick : Prop) (L : Local ep (pubOf r.1))
    (R : List (Object (pubOf r.1).n)) (C : List (Candidate (pubOf r.1).n))
    (F : List (Forward (pubOf r.1).n)) : Prop where
  cq : CarriedCut r v L C F
  claim : ∀ O ∈ R, (∀ x ∈ O.carried, IsAC x → x ∈ L.seen) ∧ ¬ futureSlot L O
  le : L.time ≤ T
  eq : tick → L.time = T

variable {r v} {T : Time} {tick : Prop}

private theorem Carrying.record {L : Local ep (pubOf r.1)} {R C F}
    (h : Carrying r v T tick L R C F) {o : Object (pubOf r.1).n} (ds)
    (ho : ∀ x ∈ o.carried, IsAC x → x ∈ L.seen) (hf : ¬ futureSlot L o) :
    Carrying r v T tick (recordOwn L o ds) (R ++ [o]) C F := by
  have hs := FGProjection.Calls.seen_recordOwn L o ds
  have ht : (recordOwn L o ds).time = L.time := (Prod.mk.inj (recordOwn_key_time L o ds)).2
  exact ⟨h.cq.recordOwn o ds, List.forall_mem_append.mpr
    ⟨fun O hO => ⟨fun x hx ha => hs ((h.claim O hO).1 x hx ha),
      not_future_mono (h.claim O hO).2 ht.ge⟩,
      List.forall_mem_singleton.mpr ⟨fun x hx ha => hs (ho x hx ha), not_future_mono hf ht.ge⟩⟩,
    ht.trans_le h.le, fun hT => ht.trans (h.eq hT)⟩

end Engine

section Pop

variable {p : Model.Public} {k : Fin p.n} {sH sP : Nat → Prop}

/-- The head in-flight candidate leaves, its own emissions seen. -/
private theorem CQ.pop {L : Local ep p} {c0 : Candidate p.n} {C : List (Candidate p.n)}
    {F : List (Forward p.n)} (h : CQ k sH sP (c0 :: C) F L)
    (hp : ∀ x, Pend k sH sP L [c0] x → x ∈ L.seen) : CQ k sH sP C F L := by
  have pend {D x} (h : x ∈ L.seen ∨ Pend k sH sP L (c0 :: D) x) :
      x ∈ L.seen ∨ Pend k sH sP L D x := h.elim .inl fun h => by
    obtain ⟨m, cs, h1, h2, h3⟩ := pend_iff.mp h
    rcases List.mem_cons.mp h2 with h2 | h2
    · exact .inl (hp x (pend_iff.mpr ⟨m, cs, h1, h2 ▸ List.mem_singleton_self _, h3⟩))
    · exact .inr (pend_iff.mpr ⟨m, cs, h1, h2, h3⟩)
  exact { h with
    out := fun c hc => h.out c (List.mem_cons_of_mem _ hc)
    fly := fun f hf x hx ha => pend (h.fly f hf x hx ha)
    fwd := fun f hf x hx ha => pend (h.fwd f hf x hx ha)
    now := fun c hc => h.now c (List.mem_cons_of_mem _ hc)
    held := fun m hm o hb => pend (h.held m hm o hb) }

private theorem Pend.not_nil {L : Local ep p} {x : Object p.n} : ¬ Pend k sH sP L [] x := by
  rw [pend_iff]
  rintro ⟨m, cs, -, h, -⟩
  cases h

/-- With an empty outbox, the bare object of every held message is seen. -/
private theorem CQ.held_seen {L : Local ep p} (h : CQ k sH sP [] [] L) (ho : L.outbox = [])
    (m : Message p.n) (hm : HoldsMsg L.node.ac m) (o : Object p.n) (hb : BareMsg o m) :
    o ∈ L.seen :=
  (h.held m hm o hb).resolve_right (by rw [ho]; exact Pend.not_nil)

end Pop

section Events

variable {r : (epbsSystem ep V).Run} {v : V} {T : Time} {tick : Prop}

/-- An own ballot candidate that the node may cast is signed. -/
private theorem pend_selected {L : Local ep (pubOf r.1)} {c0 : Candidate (pubOf r.1).n}
    {x : Object (pubOf r.1).n} (h : Pend (r.2.ownKey v) (fun s => r.2.ownKey v ∈ r.2.sel (.c1 s))
      (fun s => r.2.ownKey v ∈ r.2.sel (.ptc s)) L [c0] x) :
    r.2.ownKey v ∈ r.2.sel (Wire.signRole c0.1) ∧ x = signedObj r v c0 ∧
      ∃ m, c0.1 = .data (.ac m) := by
  obtain ⟨m, cs, h1, h2, h3⟩ := pend_iff.mp h
  obtain rfl := List.mem_singleton.mp h2
  refine ⟨?_, by rw [h1]; rfl, m, rfl⟩
  change r.2.ownKey v ∈ r.2.sel (msgRole m)
  rcases rec_iff.mp h3 with ⟨a, rfl, ha, -⟩ | ⟨b, rfl, hb, -⟩
  exacts [ha, hb]

/-- **The records of an event** keep `Carrying`: an own emission is recorded, so marked seen, before
the forwards that carry it. -/
private theorem carrying_inv : FlightInv r v (Carrying r v T tick) where
  own {L R c C F} ds h := by
    have hnow : ¬ futureSlot L (signedObj r v c) :=
      msgNow_iff.mp (h.cq.now c List.mem_cons_self) _ _
    have h' := h.record ds (o := signedObj r v c)
      (fun x hx _ => h.cq.out c List.mem_cons_self x hx) hnow
    refine { h' with cq := h'.cq.pop fun x hx => ?_ }
    obtain ⟨-, rfl, m, hm⟩ := pend_selected hx
    refine mem_seen_recordOwn L _ ds ?_ hnow fun i h' => ?_
    · rintro ⟨t, h' | ⟨m', h'⟩⟩ <;> cases hm.symm.trans h'
    · cases hm.symm.trans h'
  drop {L R S c C F} hS h hb := { h with
    cq := h.cq.pop fun x hx => by
      have := hb (pend_selected hx).1
      rw [releasable_of_inCl (o := signedObj r v c) fun z hz =>
        hS z (h.cq.out c List.mem_cons_self z hz)] at this
      cases this }
  forward {L R f F} ds h := by
    have h' := h.record ds (o := signedObj r v (forwardCandidate f)) (fun x hx ha =>
      (h.cq.fly f List.mem_cons_self x (by obtain ⟨t, _ | m, cs⟩ := f <;> exact hx)
        ha).resolve_right Pend.not_nil) fun hf => by
      obtain ⟨t, _ | m, cs⟩ := f <;> unfold futureSlot at hf <;>
        rcases hf with ⟨x, hx, -⟩ | ⟨x, hx, -⟩ | ⟨x, hx, -⟩ <;> cases hx
    exact { h' with
      cq := { h'.cq with fly := fun f hf => h'.cq.fly f (List.mem_cons_of_mem _ hf) } }
  dropForward h := { h with
    cq := { h.cq with fly := fun f hf => h.cq.fly f (List.mem_cons_of_mem _ hf) } }
  gossip {L R} ds h := h.record ds (fun x hx _ => h.cq.relay x hx) fun hf => by
    unfold futureSlot at hf
    rcases hf with ⟨x, hx, -⟩ | ⟨x, hx, -⟩ | ⟨x, hx, -⟩ <;> cases hx

/-- A duty at `T` puts candidates and forwards that satisfy `Carrying` in flight. -/
private theorem carrying_launch {W0} {L : Local ep (pubOf r.1)} {d : Duty}
    (hd : (∀ t, d = .tick t → t = T ∧ tick) ∧ (∀ t, d = .receive t → t = T))
    (hprop : ∀ s, d = .propose s → tick ∧ s ≤ (params L).slot T ∧
      ∀ c ∈ (act L d).2, ∀ x ∈ c.2, x ∈ L.seen) : Launches r v (Carrying r v T tick) W0 L d := by
  intro R S hW h
  have ht := (Prod.mk.inj (act_key_time L d)).2
  have hle : L.time ≤ (act L d).1.time := by
    rw [ht]
    cases d with
    | receive t => exact h.le.trans (hd.2 t rfl).ge
    | _ => exact le_rfl
  have hseen := FGProjection.Calls.seen_act L d
  have hC := h.cq.act d (fun t e => (hd.1 t e).1.trans (h.eq (hd.1 t e).2).symm)
    (fun t e => h.le.trans (hd.2 t e).ge) fun s e =>
      ⟨h.eq (hprop s e).1 ▸ (hprop s e).2.1, (hprop s e).2.2⟩
  have done {C F} (h' : CarriedCut r v (act L d).1 C F) :
      Carrying r v T tick (act L d).1 R C F :=
    ⟨h', fun O hO => ⟨fun x hx ha => hseen ((h.claim O hO).1 x hx ha),
      not_future_mono (h.claim O hO).2 hle⟩, by
        rw [ht]
        cases d with
        | receive t => exact (hd.2 t rfl).le
        | _ => exact h.le, fun hT => by
        rw [ht]
        cases d with
        | receive t => exact hd.2 t rfl
        | _ => exact h.eq hT⟩
  cases hU : drainedState L d with
  | some U =>
    have he := act_of_drained hU
    rw [he] at done ⊢
    exact ⟨_, _, rfl, ((hW.act d).1 U hU).drain, done (hC.1 U hU).drain⟩
  | none => exact ⟨_, [], (List.append_nil _).symm, (hW.act d).2 hU, done (hC.2 hU)⟩

/-- The slot of a proposal duty of a tick is the tick's slot. -/
theorem duties_propose (L : Local ep (pubOf r.1)) {t : Time} (ht : 0 ≤ t) {s : Nat}
    (hs : Duty.propose s ∈ (protoOf (epbsFamily ep) r.1).duties t) :
    s ≤ (params L).slot t := by
  have he := ProtocolBlocks.slot_eq (params L) ht
  change Duty.propose s ∈ [Duty.tick t] ++
    (if t > 0 ∧ t % (4 * r.1.ΔAC) = 0 then [.propose (t / (4 * r.1.ΔAC)).toNat] else []) ++
    (if t % (4 * r.1.ΔAC) = 2 * r.1.ΔAC then [.offer ((t / (4 * r.1.ΔAC)).toNat + 1)] else []) ++
    [.receive t, .release, .attest, .retry] at hs
  split_ifs at hs <;> simp at hs
  all_goals
    subst hs
    change ((params L).slot t : Int) = t / (4 * r.1.ΔAC) at he
    omega

private theorem duties_ok {p : Model.Public} {t : Time} {d : Duty}
    (hd : d ∈ (epbsFamily ep p).duties t) :
    (∀ t', d = .tick t' → t' = t) ∧ (∀ t', d = .receive t' → t' = t) := by
  change d ∈ [Duty.tick t] ++
    (if t > 0 ∧ t % (4 * p.ΔAC) = 0 then [.propose (t / (4 * p.ΔAC)).toNat] else []) ++
    (if t % (4 * p.ΔAC) = 2 * p.ΔAC then [.offer ((t / (4 * p.ΔAC)).toNat + 1)] else []) ++
    [.receive t, .release, .attest, .retry] at hd
  refine ⟨fun t' h' => ?_, fun t' h' => ?_⟩ <;> subst h' <;> split_ifs at hd <;> simp at hd <;>
    exact hd

/-- A vote in a head view's support is held. -/
private theorem mem_heads_of_support {n : Nat} {A : State n} {Φ : Frame n} {s : Nat}
    {T : Goldilocks.AC.ETime} {a : HeadVote n} (h : a ∈ (A.headView Φ s T).support) :
    ∃ u, (a, u) ∈ A.heads := by
  classical
  unfold State.headView Pool.read at h
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter] at h
  obtain ⟨⟨⟨_, u⟩, ⟨hu, -⟩, rfl⟩, -⟩ := h
  exact ⟨u, hu⟩

/-- `propose_carried_seen`, from the cut before the tick. -/
private theorem propose_carried_of_cut (hv : (epbsSystem ep V).Valid r) {k : Nat} {t : Time}
    (he : r.2.events[k]? = some (.tick v t)) (h : CarriedCut r v (Reads.atCut r v k))
    {ds₁ ds₂ : List Duty} {s : Nat}
    (hd : (protoOf (epbsFamily ep) r.1).duties t = ds₁ ++ .propose s :: ds₂) :
    let nd := r.2.stateBefore k v
    let U := (r.2.runDuties v ⟨(protoOf (epbsFamily ep) r.1).clock nd.st t
      (mempool r.2.inbox v t), nd.seen⟩ ds₁).1.st
    ∀ c ∈ (act U (.propose s)).2, ∀ x ∈ c.2, x ∈ U.seen := by
  classical
  intro nd U c hc x hx
  obtain ⟨hs, henv, hk, hfg, hheads, hoff, hpk, -, -⟩ := proposal_read_fields hv he hd
  change U.seen = _ at hs
  change U.node.ac.envelopes = _ at henv
  change U.key = _ at hk
  change U.node.fg = _ at hfg
  change U.node.ac.heads = _ at hheads
  change U.node.ac.offers = _ at hoff
  change U.node.ac.proposerKey = _ at hpk
  have held := h.held_seen (outbox_nil_atCut r hv v k)
  obtain ⟨hpkey, hoffers⟩ := (offersOk_iff _).mp (offersOk_atCut r v k)
  rw [hs]
  cases hp : (Goldilocks.Node.acProposal U.node U.time).2.2 with
  | none => simp only [Family.act, hp] at hc; cases hc
  | some q =>
    obtain ⟨d, h⟩ := q
    simp only [Family.act, hp] at hc
    obtain rfl := List.mem_singleton.mp hc
    have hbid : h.bid.builder = U.node.ac.proposerKey ∨ h.bid ∈ U.node.ac.offers :=
      (AC.proposal_bid (params U) (eraseState U.node.ac)
        (eraseFrame (Goldilocks.Node.frame U.node)) U.time (Prod.ext rfl hp)).2
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨e, he', rfl⟩ := List.mem_map.mp hx
          replace he' := Option.mem_toList.mp he'
          split at he'
          · obtain ⟨⟨e', u⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp he'
            have hm := List.mem_of_find?_eq_some hf
            exact held (.envelope e') (holdsMsg_envelope.mpr ⟨u, henv ▸ hm⟩) _
              (bareMsg_iff.mpr ⟨rfl, rfl, rfl⟩)
          · cases he'
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
          exact pooled_att_seen hv v k (hfg ▸ (List.mem_filter.mp ha).1)
      · dsimp only at hx
        split at hx
        · cases hx
        · rename_i hne
          obtain rfl := List.mem_singleton.mp hx
          exact hoffers _ (hoff ▸ hbid.resolve_left fun h' =>
            hne (h'.trans (hpk.trans (hpkey.trans hk.symm))))
    · obtain ⟨e, he', hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      obtain ⟨B, -, hB⟩ := List.mem_filterMap.mp he'
      dsimp only at hB
      split at hB
      · cases hB
        obtain ⟨u, hu⟩ : ∃ u, (w, u) ∈ U.node.ac.heads := by
          let := ballotOrder (pubOf r.1).n
          exact mem_heads_of_support (A := eraseState U.node.ac)
            (Finset.mem_filter.mp ((Finset.mem_sort _).mp hw)).1
        exact held (.head w) (holdsMsg_head.mpr ⟨u, hheads ▸ hu⟩) _
          (bareMsg_iff.mpr ⟨rfl, rfl, rfl⟩)
      · cases hB

private theorem time_le_event (hv : (epbsSystem ep V).Valid r) (v : V) {i : Nat}
    {ev : Model.Event V (protoOf (epbsFamily ep) r.1).Object} (he : r.2.events[i]? = some ev) :
    (Reads.atCut r v i).time ≤ ev.time := by
  have hi := (List.getElem?_eq_some_iff.mp he).1
  have hc : r.2.cutTime (i + 1) = ev.time := by simp only [Model.Run.cutTime, he]
  exact hc ▸ (key_time_queuedHeads r hv v hi.le).2.2.1.trans
    (((sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono i (i + 1)
      (Nat.le_succ i) hi)

/-- **What an event of a node keeps**, from the cut before it. -/
private theorem event_carrying (hv : (epbsSystem ep V).Valid r) {i : Nat} {t : Time}
    (hs : r.2.SendsAt v i t) (h : CarriedCut r v (Reads.atCut r v i)) :
    ∃ tick, Carrying r v t tick (Reads.atCut r v (i + 1)) (r.2.releasesAt i) [] [] := by
  have hob := outbox_nil_atCut r hv v i
  have hle : (Reads.atCut r v i).time ≤ t := by
    rcases hs with h | ⟨_, h⟩ <;> exact time_le_event hv v h
  refine ⟨r.2.events[i]? = some (.tick v t), (inFlight_iff.mp (event_lands hv hs
    (wcut_atCut r hv v i) (carrying_inv (T := t))
    (fun he => ⟨⟨h.step (ht := hle) (hr := List.forall_mem_nil _) (hh := fun m hm => .inl
        (hm.of_sub (fun _ h => h) (fun _ h => h) (fun _ h => h) fun _ h => h)),
      List.forall_mem_nil _, le_rfl, fun _ => rfl⟩, fun ds₁ d ds₂ hd => ?_⟩)
    fun nd ⟨o, ho, hnd⟩ => ⟨⟨hnd ▸ h.step (hr := List.forall_mem_nil _), List.forall_mem_nil _,
      hnd ▸ hle, fun he => ?_⟩, fun ds₁ d ds₂ hd => ?_⟩)).2⟩
  · have hm : d ∈ (protoOf (epbsFamily ep) r.1).duties t :=
      hd ▸ List.mem_append_right _ List.mem_cons_self
    refine carrying_launch ⟨fun t' e => ⟨(duties_ok hm).1 t' e, he⟩, (duties_ok hm).2⟩ ?_
    rintro s rfl
    exact ⟨he, duties_propose _ (hv.in_horizon _ (List.mem_of_getElem? he)).1 hm,
      propose_carried_of_cut hv he h hd⟩
  · cases ho.symm.trans he
  · have hm : d ∈ ([.receive t, .release] : List Duty) :=
      hd ▸ List.mem_append_right _ List.mem_cons_self
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    refine carrying_launch ⟨fun t' e => ?_, fun t' e => ?_⟩ fun s e => ?_ <;> subst e
    · simp at hm
    · simpa using hm
    · simp at hm

/-- **The carried-objects invariant at every cut.** -/
private theorem carriedCut_atCut (hv : (epbsSystem ep V).Valid r) (v : V) (i : Nat) :
    CarriedCut r v (Reads.atCut r v i) := by
  induction i with
  | zero =>
    have hold ro (h : r.2.holds v ro = true) : r.2.ownKey v ∈ r.2.sel ro :=
      of_decide_eq_true ((r.2.holds_eq v ro).symm.trans h)
    exact ⟨rfl, fun s => hold (.c1 s), fun s => hold (.ptc s), List.forall_mem_nil _,
      List.forall_mem_nil _, List.forall_mem_nil _, List.forall_mem_nil _, List.forall_mem_nil _,
      List.forall_mem_nil _, List.forall_mem_nil _,
      fun m hm => (not_holdsMsg rfl rfl rfl rfl m hm).elim⟩
  | succ i ih =>
    by_cases hs : ∃ t, r.2.SendsAt v i t
    · obtain ⟨t, hs⟩ := hs
      exact (event_carrying hv hs ih).choose_spec.cq
    · have hob := outbox_nil_atCut r hv v i
      unfold Reads.atCut at ih hob ⊢
      rcases node_of_not_sends hs with h | ⟨t, he, h⟩ <;> rw [h]
      · exact ih
      · exact ih.step (ht := time_le_event hv v he) (ho := hob ▸ List.nil_subset _)
          (ho' := List.forall_mem_nil _) (hh := fun m hm => .inl (hm.of_sub (List.nil_subset _)
            (List.nil_subset _) (fun _ h => h) fun _ h => h))

end Events

section Final

variable {r : (epbsSystem ep V).Run}

/-- **No object in a node's `seen` list is of a future slot at its clock.** -/
theorem seen_not_future (hv : (epbsSystem ep V).Valid r) (v : V) (k : Nat) :
    ∀ o ∈ (Reads.atCut r v k).seen, ¬ futureSlot (Reads.atCut r v k) o :=
  (carriedCut_atCut hv v k).fut

/-- **Every AC message an object a node releases carries is in its `seen` list after the
event.** -/
theorem release_carried_seen_own (hv : (epbsSystem ep V).Valid r)
    {y : V} {k : Nat} {t : Time} (hs : r.2.SendsAt y k t)
    {O : (Model.protoOf (epbsFamily ep) r.1).Object} (hO : O ∈ r.2.releasesAt k)
    {o : Object (Fintype.card V)} (ho : o ∈ O.carried) {m : Message (Fintype.card V)}
    (hm : o.msg = .data (.ac m)) : o ∈ (Reads.atCut r y (k+1)).seen :=
  let ⟨_, h⟩ := event_carrying hv hs (carriedCut_atCut hv y k)
  (h.claim O hO).1 o ho (isAC_iff.mpr ⟨m, hm⟩)

/-- **No object a node releases is of a later slot than its event.** -/
private theorem released_now (hv : (epbsSystem ep V).Valid r) {y : V} {k : Nat} {t : Time}
    (hs : r.2.SendsAt y k t) {O : (Model.protoOf (epbsFamily ep) r.1).Object}
    (hO : O ∈ r.2.releasesAt k) : ¬ futureSlot {Reads.atCut r y (k + 1) with time := t} O :=
  let ⟨_, h⟩ := event_carrying hv hs (carriedCut_atCut hv y k)
  not_future_mono (h.claim O hO).2 h.le

/-- **A part signed by a key honest at the release is not of a later slot than the release.** -/
theorem released_signed_parts_now (hv : (epbsSystem ep V).Valid r) :
    ∀ x j t (O : (Model.protoOf (epbsFamily ep) r.1).Object), r.2.point.HonestAt x t →
      r.2.SendsAt x j t → O ∈ r.2.releasesAt j →
      ∀ o ∈ O.parts, ∀ k ro, o.auth = .signed k ro → r.2.key k ∉ r.2.faultyAt t →
        ¬ futureSlot {Reads.atCut r x j with time := t} o := by
  intro x j t O _ hs hO o ho k ro ha hk
  have hv' : r.2.ExecutionValid := hv
  obtain ⟨j', hj', τ', hs', ho'⟩ :=
    FGProjection.RunCuts.signed_part_released r.2 hv' (Or.inl ⟨hs, hO⟩) ho ha
      hk
  have h1 := released_now hv hs' ho'
  have hτ : τ' ≤ t := by
    have := FGProjection.RunCuts.evTime_mono r.2 hv' hj'
    rwa [FGProjection.RunCuts.sendsAt_time r.2 hs',
      FGProjection.RunCuts.sendsAt_time r.2 hs] at this
  exact not_future_mono h1 hτ

end Final

end Family

section Run

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **What a proposal carries, its proposer has seen**, in the state in which a tick of a valid run
proposes. The reason: a node's AC messages, and the attestations of its pool that did not come in a
block, were put in `seen` when their call was made; an accepted block carries the bare object of
each of its attestations, which `process` ingests before the block; and a node processes its own
released objects too (`recordOwn`). Validity is needed for the node's own ballots: every key holds
the local-duty role, so each duty releases what it queued, and clocks never go back, so a released
ballot is not of a future slot. -/
theorem propose_carried_seen {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {k : Nat} {y : V} {t : Time} (he : r.2.events[k]? = some (.tick y t))
    {ds₁ ds₂ : List Duty} {s : Nat}
    (hd : (Model.protoOf (epbsFamily ep) r.1).duties t = ds₁ ++ .propose s :: ds₂) :
    let nd := r.2.stateBefore k y
    let U := (r.2.runDuties y ⟨(Model.protoOf (epbsFamily ep) r.1).clock nd.st t
      (Model.mempool r.2.inbox y t), nd.seen⟩ ds₁).1.st
    ∀ c ∈ (act U (.propose s)).2, ∀ x ∈ c.2, x ∈ U.seen :=
  propose_carried_of_cut hv he (carriedCut_atCut hv y k) hd

/-- **An event of a node** keeps `CarriedSeen`, and what it releases carries owned objects. -/
private theorem carried_event {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {y : V}
    {k : Nat} {t : Time} (hs : r.2.SendsAt y k t) (h : CarriedSeen (Reads.atCut r y k)) :
    CarriedSeen (Reads.atCut r y (k + 1)) ∧
      ∀ O ∈ r.2.releasesAt k, ∀ o ∈ O.carried, Owned (Reads.atCut r y (k + 1)) o := by
  unfold Reads.atCut at h ⊢
  rcases hs with he | ⟨o', he⟩ <;> rw [r.2.stateBefore_succ he] <;>
    simp only [Model.Run.releasesAt, he, Model.Run.step, Function.update_self]
  · exact (carriedStep_iff _ _).mp
      (tick_carried r.2 _ y t h fun _ _ _ => propose_carried_seen hv he)
  · exact (carriedStep_iff _ _).mp (deliver_carried r.2 _ y o' t h)

theorem carriedSeen_atCut {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) (y : V)
    (k : Nat) :
    CarriedSeen (Reads.atCut r y k) := by
  induction k with
  | zero =>
    exact (carriedSeen_iff _).mpr ⟨List.nil_subset _, List.forall_mem_nil _, List.forall_mem_nil _,
      List.forall_mem_nil _⟩
  | succ k ih =>
    by_cases hs : ∃ t, r.2.SendsAt y k t
    · exact (carried_event hv hs.choose_spec ih).1
    · unfold Reads.atCut at ih ⊢
      rcases node_of_not_sends hs with h | ⟨t, -, h⟩ <;> rw [h]
      · exact ih
      · obtain ⟨h1, -, h3, h4⟩ := (carriedSeen_iff _).mp ih
        exact (carriedSeen_iff _).mpr ⟨h1, List.forall_mem_nil _,
          fun f hf x hx => (h3 f hf x hx).mono (fun _ h => h) rfl, h4⟩

/-- **What a node releases, it has seen or signed.** Signed forwards carry the node's own
emissions and its parent block wrappers, which are not in `seen`. -/
theorem carried_seen_of_release {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {y : V} {k : Nat} {t : Time}
    (hs : r.2.SendsAt y k t) {O : (Model.protoOf (epbsFamily ep) r.1).Object}
    (hO : O ∈ r.2.releasesAt k) : ∀ o ∈ O.carried, Owned (Reads.atCut r y (k+1)) o :=
  (carried_event hv hs (carriedSeen_atCut hv y k)).2 O hO

end Run

end Consensus.EpbsGoldilocks

end

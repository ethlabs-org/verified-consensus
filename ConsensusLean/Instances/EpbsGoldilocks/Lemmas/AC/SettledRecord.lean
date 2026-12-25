module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledFinal
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.PayloadSide
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Pending
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries

/-! # Records on a final node

After an event's last outbox-draining duty, the node is *final* (`Final`): empty outbox, quiet
release, and queued items that each still miss a dependency or are refused by the store. A retry of
refused items leaves at most declarations at roots that name no held block, so it keeps the node
final (`Final.retry`).

Recording a candidate that a drain or the gossip sends on a final node (`FinalCand`) keeps it final
and queues nothing (`Final.record`): an own HEAD whose seat is held or a PTC ballot past the HEAD
deadline meets an idle HEAD attempt; an own envelope of a fired release and its local sample are
current-slot payload messages on a settled state (`AC.settled_payload_quiet`, with the side
conditions of `AC.payload_side_conditions`); wrappers and own attestations make no AC call. -/

public section

namespace Consensus.EpbsGoldilocks.Family

open Wire

variable {ep : EpbsParams} {p : Model.Public}

/-! ## A node in a slot -/

/-- A node whose clock is in slot `s`: its queued items and its locks are of a slot at most `s`. -/
structure InSlot (s : Nat) (L : Local ep p) : Prop extends Stored L where
  slot : (params L).slot L.time = s
  locks : AC.LockSlot (sp := params L) s L.node
  items : ∀ e ∈ L.pending, ∀ i, e.1.msg = .item i → i.slot ≤ s

theorem inSlot_inv (s : Nat) : LocalInv (ep := ep) (p := p) AnyObj (InSlot s) where
  pending _ _ _ := trivial
  step {L _ _} st h := by
    classical
    have hS := stored_inv.step st h.toStored
    cases st with
    | defer o ds pd _ hd hpd =>
      refine ⟨hS, h.slot, h.locks, fun e he i hi => ?_⟩
      rcases (hpd e).mp he with he | rfl
      · exact h.items e he i hi
      · exact h.slot ▸ Nat.le_of_not_lt fun hc => hd (.inr (.inr (.inr (.inr ⟨i, hi, hc⟩))))
    | drop e => exact ⟨hS, h.slot, h.locks, fun e he => h.items e (List.erase_subset he)⟩
    | take o ds pd _ _ hpd => exact ⟨hS, h.slot, h.locks, fun e he => h.items e (hpd he)⟩
    | message o m => exact ⟨hS, h.slot, AC.lockSlot_acCall h.chain h.locks _ h.slot.le _, h.items⟩
    | attestation o a =>
      exact ⟨hS, h.slot, AC.lockSlot_keep h.locks ((Goldilocks.Store.tree_grows _ _ _ L.node.fg
        (AC.nodeChain_iff.mp h.chain).1).2 a) rfl, h.items⟩
    | block o ds B d _ _ hc =>
      exact ⟨hS, h.slot, AC.lockSlot_onBlock (nd := (declared L d).node)
        (AC.nodeChain_keep h.chain rfl rfl) (AC.lockSlot_keep h.locks rfl rfl) _ h.slot.le B
        hc.binds, h.items⟩
    | receipts r => exact ⟨hS, h.slot, AC.lockSlot_keep h.locks rfl rfl, h.items⟩
    | _ => exact ⟨hS, h.slot, h.locks, h.items⟩

/-- An own AC call that adds only tallies changes nothing that a node reads. -/
theorem InSlot.setNode {s : Nat} {L : Local ep p} (h : InSlot s L)
    {nd : Goldilocks.NodeState (epbsAC (params L))} {tal : List (Tally (params L).n)}
    (hf : nd.fg = L.node.fg) (hac : nd.ac = { L.node.ac with tallies := tal }) :
    SameReads L { L with node := nd } ∧ InSlot s { L with node := nd } := by
  obtain ⟨fg, ac, R⟩ := nd
  obtain rfl : fg = _ := hf
  obtain rfl : ac = _ := hac
  exact ⟨{ ac := (AC.walkAgree_refl _).tallies tal }, ⟨⟨AC.nodeChain_keep h.chain rfl rfl,
    h.headers.keep⟩, h.slot, AC.lockSlot_keep h.locks rfl rfl, h.items⟩⟩

/-- A node in a slot between two duties: nothing is queued to send, and a release is quiet. -/
structure Idle (s : Nat) (L : Local ep p) : Prop extends InSlot s L where
  outbox : L.outbox = []
  quiet : QuietRelease L
  /-- Every queued forward names a message. -/
  forwards : ∀ f ∈ L.forwards, f.2.1 ≠ none

/-- The root `r` names no held block below slot `s`. -/
def LateRoot (s : Nat) (L : Local ep p) (r : Nat) : Prop :=
  ∀ P, L.node.fg.blocks r = some P → s ≤ P.slot

/-- The store refuses the item: its parent is held, at a slot at least the item's. -/
def Refused (L : Local ep p) (o : Object p.n) : Prop :=
  ∃ i, o.msg = .item i ∧ ∃ P, L.node.fg.blocks (parentRoot ep.genesisRoot i.parent) = some P ∧
    i.slot ≤ P.slot

/-- **A final node** in slot `s`. Its queued items are blocked or refused, unless it is at a tick,
whose records retry nothing. -/
structure Final (s : Nat) (L : Local ep p) : Prop extends Idle s L where
  blocked : L.atTick = false → ∀ e ∈ L.pending, missingDependency L e.1 ∨ Refused L e.1

/-- **Queued items stay blocked or refused** when the new payload receipts are of late roots: an
item whose parent becomes ready is refused. -/
theorem InSlot.blocked {s : Nat} {L U : Local ep p} (h : InSlot s L)
    (hb : U.node.fg.blocks = L.node.fg.blocks)
    (hh : ∀ P, U.node.ac.holds P → L.node.ac.holds P ∨ LateRoot s L P.root)
    (hs : ∀ P, U.node.ac.sampled P → L.node.ac.sampled P ∨ LateRoot s L P.root) {e}
    (he : e ∈ L.pending) (hm : missingDependency L e.1 ∨ Refused L e.1) :
    missingDependency U e.1 ∨ Refused U e.1 := by
  rcases hm with ⟨i, k, s', env, hi, ha, hE, hcar, hm⟩ | hm
  · refine or_iff_not_imp_left.mpr fun hU => ?_
    unfold missingDependency at hU
    unfold Refused
    rw [hb] at hU ⊢
    cases hP : L.node.fg.blocks (parentRoot ep.genesisRoot i.parent) with
    | none => exact (hU ⟨i, k, s', env, hi, ha, hE, hcar, by rw [hP]; trivial⟩).elim
    | some P =>
      rw [hP] at hm
      have hr : P.root = parentRoot ep.genesisRoot i.parent :=
        Goldilocks.Store.Reachable.blocks_root (AC.nodeChain_iff.mp h.chain).1 hP
      obtain ⟨Q, hQh, hQb, hQs⟩ : ReadyPayload P U.node.ac.holds U.node.ac.sampled id := by
        by_contra hc
        exact hU ⟨i, k, s', env, hi, ha, hE, hcar, by rw [hP]; exact ⟨hm.1, hm.2.1, hc⟩⟩
      refine ⟨i, hi, P, hP, (h.items e he i hi).trans ?_⟩
      have late (hl : LateRoot s L Q.root) : s ≤ P.slot := hl P (by rw [hQb.2.2.1, hr, hP])
      exact (hh Q hQh).elim (fun h1 => (hs Q hQs).elim
        (fun h2 => (hm.2.2 ⟨Q, h1, hQb, h2⟩).elim) late) late
  · unfold Refused at hm ⊢
    exact .inr (hb ▸ hm)

/-- **A change of nothing that a HEAD attempt, a release or a dependency reads** keeps a final
node. -/
theorem Final.same {s : Nat} {L U : Local ep p} (h : Final s L) (hs : SameReads L U)
    (hI : InSlot s U) (ho : U.outbox = L.outbox := by rfl)
    (hp : U.pending ⊆ L.pending := by exact fun _ h => h) (hf : U.forwards = L.forwards := by rfl)
    (ha : U.atTick = L.atTick := by rfl)
    (hb : U.node.fg.blocks = L.node.fg.blocks := by rfl) : Final s U ∧ KeepsSett L U := by
  obtain ⟨_, _, hac, -⟩ := AC.walkAgree_iff.mp hs.ac
  refine ⟨⟨⟨hI, ho.trans h.outbox, hs.quiet h.quiet, hf ▸ h.forwards⟩, fun hat e he =>
    h.toInSlot.blocked hb (fun P hP => .inl ?_) (fun P hP => .inl ?_) (hp he)
      (h.blocked (ha ▸ hat) e (hp he))⟩, hs.mono, hs.sett, ha⟩ <;>
  · rw [hac] at hP
    exact hP

/-! ## Releases and retries on a final node -/

theorem Final.release {s : Nat} {L : Local ep p} (h : Final s L) :
    Final s (release L) ∧ KeepsSett L (release L) := by
  have hI := (inSlot_inv s).release h.toInSlot
  obtain ⟨cs, he⟩ := release_of_quiet h.quiet
  rw [he] at hI ⊢
  exact h.same {} hI

/-- Ingesting a refused item changes at most a declaration that nothing reads. -/
private theorem Final.ingest_refused {s : Nat} {L : Local ep p} (h : Final s L) {o : Object p.n}
    (ho : Refused L o) (hm : ¬ missingDependency L o) (ds : List (Item p.n × Nat)) :
    Final s (ingest L o ds) ∧ KeepsSett L (ingest L o ds) := by
  obtain ⟨i, hi, P, hP, hs⟩ := ho
  refine ingest_shape (Q := fun U => InSlot s U → Final s U ∧ KeepsSett L U) (h.same {})
    (fun hd => (hm hd).elim) (fun _ _ => h.same {})
    (fun _ m hm => by cases hi.symm.trans hm) (fun a ha => by cases hi.symm.trans ha)
    (fun B d hc r c => h.same (U := { declared { L with seen := o :: L.seen } d with
      relay := r, certificates := c }) { ac := h.headers.declared hc })
    (fun B d hc fg hfg => ?_) ((inSlot_inv s).ingest h.toInSlot trivial)
  obtain ⟨j, k, s, dg, hj, -, -, rfl, -⟩ := hc
  cases hi.symm.trans hj
  exact (onBlock_refused (AC.nodeChain_iff.mp h.chain).1 hP (by rfl) hs fg hfg).elim

/-- **A retry on a final node keeps it final**: it takes refused items only. -/
theorem Final.retry {s : Nat} (k : Nat) {L : Local ep p} (h : Final s L)
    (hk : k = 0 ∨ L.atTick = false) : Final s (retry k L) ∧ KeepsSett L (retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact ⟨h, SameReads.mono {}, id, rfl⟩
  | succ k ih =>
    have ha := hk.resolve_left (Nat.succ_ne_zero k)
    unfold Family.retry
    split
    · exact ⟨h, SameReads.mono {}, id, rfl⟩
    · rename_i e he
      have hm : ¬ missingDependency L e.1 := by simpa using List.find?_some he
      obtain ⟨h₀, k₀⟩ := h.same (U := { L with pending := L.pending.erase e }) {}
        ⟨⟨h.chain, h.headers.keep⟩, h.slot, h.locks, fun e he => h.items e (List.erase_subset he)⟩
        (hp := List.erase_subset)
      obtain ⟨h₁, k₁⟩ := h₀.ingest_refused
        ((h.blocked ha e (List.mem_of_find?_eq_some he)).resolve_left hm)
        (by rwa [missingDependency_pending]) e.2
      obtain ⟨h₂, k₂⟩ := h₁.release
      have hK := (k₀.trans k₁).trans k₂
      obtain ⟨h₃, k₃⟩ := ih h₂ (.inr (hK.atTick.trans ha))
      exact ⟨h₃, hK.trans k₃⟩

/-! ## Records -/

/-- A message that is safe to record on a final node: no item, an attestation only at a tick, and
only a safe AC message. -/
structure FinalCand (L : Local ep p) (m : Model.Msg (Item p.n) (Body p.n)) : Prop where
  item : ∀ i, m ≠ .item i
  attestation : ∀ a, m = .data (.fg a) → L.atTick = true
  ac : ∀ x, m = .data (.ac x) → CandOK L m

theorem CandOK.final {L : Local ep p} {m : Model.Msg (Item p.n) (Body p.n)} (h : CandOK L m) :
    FinalCand L m := by
  cases h with
  | head v h1 h2 => exact ⟨nofun, nofun, fun _ _ => .head v h1 h2⟩
  | ptc v h1 => exact ⟨nofun, nofun, fun _ _ => .ptc v h1⟩
  | envelope E h1 h2 h3 => exact ⟨nofun, nofun, fun _ _ => .envelope E h1 h2 h3⟩

theorem FinalCand.mono {L U : Local ep p} {m : Model.Msg (Item p.n) (Body p.n)}
    (h : FinalCand L m) (hK : KeepsSett L U) : FinalCand U m :=
  ⟨h.item, fun a ha => hK.atTick.trans (h.attestation a ha),
    fun x hx => (h.ac x hx).mono hK.toMono hK.sett⟩

private theorem receive_envelope_fields {sp : Goldilocks.AC.ACParams} (A : State sp.n) (τ : Time)
    (E : Envelope sp.n) :
    (AC.receive sp A τ (.envelope E)).heads = A.heads ∧
      (∀ P, (AC.receive sp A τ (.envelope E)).holds P → A.holds P ∨ P.root = E.root) ∧
      ∀ P, (AC.receive sp A τ (.envelope E)).sampled P → A.sampled P ∨ P.root = E.root := by
  classical
  have hold P (u : Time) (h : (P, u) ∈ (E, τ) :: A.envelopes) : A.holds P ∨ P.root = E.root :=
    (List.mem_cons.mp h).symm.imp (⟨u, ·⟩) fun h => by rw [(Prod.mk.inj h).1]
  have sample (P : Envelope sp.n) (u : Time) (h : ((⟨P.slot, P.root, P.payload⟩ : SampleObs), u) ∈
      (⟨E.slot, E.root, E.payload⟩, τ) :: A.observations) : A.sampled P ∨ P.root = E.root :=
    (List.mem_cons.mp h).symm.imp (⟨u, ·⟩) fun h => congrArg PayloadId.root (Prod.mk.inj h).1
  unfold AC.receive
  dsimp only
  split_ifs
  · exact ⟨rfl, fun _ => .inl, fun _ => .inl⟩
  · exact ⟨rfl, fun P ⟨u, hu⟩ => hold P u hu, fun _ => .inl⟩
  · exact ⟨rfl, fun P ⟨u, hu⟩ => hold P u hu, fun P ⟨u, hu⟩ => sample P u hu⟩

/-- **The receipt of a safe AC message** `m` leaves the state `X`: the HEAD attempt on it emits
nothing, the pool stays, and new payload receipts are of late roots, after a fired release. -/
private theorem InSlot.receipt {s : Nat} {L : Local ep p} (h : InSlot s L) {m : Message p.n}
    (hc : CandOK L (.data (.ac m))) :
    let X := AC.receive (params L) L.node.ac L.time m
    (attempt L (acFrame L) X).2 = [] ∧ X.heads = L.node.ac.heads ∧
      (X.envelopes = L.node.ac.envelopes ∨ Fired L) ∧
      (∀ P, X.holds P → L.node.ac.holds P ∨ LateRoot s L P.root) ∧
      ∀ P, X.sampled P → L.node.ac.sampled P ∨ LateRoot s L P.root := by
  cases hc with
  | head v h1 h2 =>
    have hX := AC.receive_of_headHeld (sp := params L) h2 L.time
    exact ⟨((AC.headIdle_iff.mpr (.inr (.inl h1))).receive_optimistic _).tryHead_nil _,
      congrArg State.heads hX, .inl (congrArg State.envelopes hX),
      fun P hP => .inl (congrArg (State.holds · P) hX ▸ hP),
      fun P hP => .inl (congrArg (State.sampled · P) hX ▸ hP)⟩
  | ptc v h1 =>
    exact ⟨((AC.headIdle_iff.mpr (.inr (.inr h1))).receive_optimistic _).tryHead_nil _, rfl,
      .inl rfl, fun _ => .inl, fun _ => .inl⟩
  | envelope E hf hS hB =>
    obtain ⟨e, he, her, hes⟩ := hB
    obtain ⟨X, hX, hXr, hXs⟩ := h.headers.stored he
    rw [her] at hXr
    rw [hes, h.slot] at hXs
    have late {r} (hr : r = E.root) : LateRoot s L r := fun P hP => by
      rw [hr, ← hXr, show L.node.fg.blocks X.root = some X from hX] at hP
      exact Option.some.inj hP ▸ hXs.ge
    obtain ⟨f1, f2, f3⟩ := receive_envelope_fields (sp := params L) L.node.ac L.time E
    refine ⟨?_, f1, .inr hf, fun P hP => (f2 P hP).imp_right late,
      fun P hP => (f3 P hP).imp_right late⟩
    obtain ⟨c1, c2, c3, c4⟩ := AC.payload_side_conditions h.chain h.locks h.slot hX hXs
    obtain ⟨hr, hb, -, -⟩ := AC.nodeChain_iff.mp h.chain
    simp only [h.headers.eraseState_eq] at c2 c3 c4
    exact AC.settled_payload_quiet (AC.erase_finite hr) (AC.erase_injOn hr) (AC.erase_anchored hb)
      (AC.erase_F_mem hr) hS _ (.inl ⟨E, rfl, hXr.symm⟩) c1 c2 c3 c4

/-- A message call queues only forwards that name a message. -/
private theorem message_forwards (L : Local ep p) (o : Object p.n) (m : Message p.n) :
    ∀ f ∈ (publish L (some o) (Goldilocks.Node.onMessage L.key L.node L.time m)).forwards,
      f ∈ L.forwards ∨ f.2.1 ≠ none := by
  intro f hf
  refine (List.mem_append.mp hf).imp id fun hf => ?_
  obtain ⟨m', -, hm⟩ := List.mem_filterMap.mp hf
  obtain ⟨o', -, rfl⟩ := Option.map_eq_some_iff.mp hm
  simp

/-- **A safe AC message on a final node** keeps it final. -/
private theorem Final.message {s : Nat} {L : Local ep p} (h : Final s L) {m : Message p.n}
    (hc : CandOK L (.data (.ac m))) (o : Object p.n) :
    let U := publish L (some o) (Goldilocks.Node.onMessage L.key L.node L.time m)
    InSlot s U → Final s U ∧ KeepsSett L U := by
  intro U hI
  obtain ⟨hq, hh, he, hE, hO⟩ := h.receipt hc
  obtain ⟨hm, hS, -⟩ := message_good h.toStored (some o) m
  have hac : U.node.ac =
      (attempt L (acFrame L) (AC.receive (params L) (eraseState L.node.ac) L.time m)).1 := rfl
  have hout (c) (hc : c ∈ U.outbox) : c ∈ L.outbox ∨ ∃ e ∈ (attempt L (acFrame L)
      (AC.receive (params L) (eraseState L.node.ac) L.time m)).2, c.1 = .data (.ac e.msg) := by
    refine (mem_publish_outbox hc).imp_right fun ⟨l, hl, h⟩ => ?_
    obtain rfl := Goldilocks.Cut.ac.inj (List.mem_singleton.mp hl)
    exact h
  rw [h.headers.eraseState_eq] at hac hout
  rw [hq, h.outbox] at hout
  obtain ⟨q1, q2, q3, q4⟩ := AC.tryHead_quiet_fields _ _ _ _ hq
  obtain ⟨f1, -, f3, -, -, f6, f7, -⟩ := AC.optimistic_fields (Φ := acFrame L) (t := L.time)
    (AC.receive (params L) L.node.ac L.time m)
  have hb : U.node.ac.blocks = L.node.ac.blocks :=
    (congrArg State.blocks hac).trans (q2.trans (f3.trans (AC.receive_blocks ..)))
  have hv : U.node.ac.envelopes = _ := (congrArg State.envelopes hac).trans (q3.trans f6)
  have ho : U.node.ac.observations = _ := (congrArg State.observations hac).trans (q4.trans f7)
  have hQ : QuietRelease U := he.elim (fun he => h.quiet.of_inputs rfl rfl rfl rfl rfl hb
      (headView_eq_of ((congrArg State.heads hac).trans (q1.trans (f1.trans hh))) hb
        (hv.trans he) _ _ _)) fun hf => quiet_of_fired (L := U) hf
  refine ⟨⟨⟨hI, List.eq_nil_iff_forall_not_mem.mpr fun c hc => ?_, hQ, fun f hf =>
    (message_forwards L o m f hf).elim (h.forwards f) id⟩, fun ha e he =>
    h.toInSlot.blocked (U := U) rfl (fun P ⟨u, hu⟩ => hE P ⟨u, hv ▸ hu⟩)
      (fun P ⟨u, hu⟩ => hO P ⟨u, ho ▸ hu⟩) he (h.blocked ha e he)⟩, hm, fun _ => hS, rfl⟩
  rcases hout c hc with h | ⟨_, h, -⟩ <;> cases h

private theorem Final.ingest {s : Nat} {L : Local ep p} (h : Final s L) {o : Object p.n}
    (hc : FinalCand L o.msg) (ds : List (Item p.n × Nat)) :
    Final s (ingest L o ds) ∧ KeepsSett L (ingest L o ds) := by
  refine ingest_shape (Q := fun U => InSlot s U → Final s U ∧ KeepsSett L U) (h.same {})
    (fun ⟨i, _, _, _, hi, _⟩ => (hc.item i hi).elim) (fun _ _ => h.same {})
    (fun _ m hm r hI => ?_) (fun a ha r hI => ?_)
    (fun B d ⟨i, _, _, _, hi, _⟩ => (hc.item i hi).elim)
    (fun B d ⟨i, _, _, _, hi, _⟩ => (hc.item i hi).elim)
    ((inSlot_inv s).ingest h.toInSlot trivial)
  · obtain ⟨h₁, k₁⟩ := h.same (U := { L with seen := o :: L.seen, relay := r }) {}
      ⟨⟨h.chain, h.headers.keep⟩, h.slot, h.locks, h.items⟩
    obtain ⟨h₂, k₂⟩ := h₁.message (hm ▸ (hc.ac m hm).mono k₁.toMono k₁.sett) o hI
    exact ⟨h₂, k₁.trans k₂⟩
  · exact h.same { frame := (Goldilocks.Store.accept_is_frame_step _ _ _ L.node.fg
      (AC.nodeChain_iff.mp h.chain).1).2 a } hI (hb := (Goldilocks.Store.onAttestation_fields ..).1)

/-- **Recording a final candidate** on a final node keeps it final. -/
theorem Final.record {s : Nat} {L : Local ep p} (h : Final s L) {o : Object p.n}
    (hc : FinalCand L o.msg) (ds : List (Item p.n × Nat)) :
    Final s (recordOwn L o ds) ∧ KeepsSett L (recordOwn L o ds) := by
  unfold recordOwn
  rw [noteProposals_of_not_item L o ds hc.item]
  obtain ⟨h₁, k₁⟩ := h.ingest hc ds
  obtain ⟨h₂, k₂⟩ := h₁.release
  have hK := k₁.trans k₂
  obtain ⟨h₃, k₃⟩ := h₂.retry
    (if L.atTick then 0 else (Family.release (Family.ingest L o ds)).pending.length) (by
      cases ha : L.atTick
      exacts [.inr (hK.atTick.trans ha), .inl rfl])
  exact ⟨h₃, hK.trans k₃⟩

end Consensus.EpbsGoldilocks.Family

end

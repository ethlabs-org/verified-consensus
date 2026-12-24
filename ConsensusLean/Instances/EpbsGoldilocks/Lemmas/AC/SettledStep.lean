module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledCore
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.NodeEffect
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields

/-! # Settled nodes through the steps of an event

Inside one node event, the node is *good* when its builder release is quiet or its AC state is
settled (`Sett`), and every queued AC candidate is safe to record (`CandOK`): an own HEAD whose seat
is held with the guard at the slot, a PTC ballot past the HEAD deadline, or an envelope of a fired
release of the slot queued while the AC state is settled. Every step keeps this, except a proposal
note that changes the receipts, which keeps it on a quiet node with an empty outbox. -/

public section

namespace Consensus.EpbsGoldilocks.Family

open Wire

variable {ep : EpbsParams} {p : Model.Public}

/-- The erased frame the node gives its AC. -/
noncomputable abbrev acFrame (L : Local ep p) : Frame p.n :=
  eraseFrame (Goldilocks.Node.frame L.node)

/-- **The node's AC state is settled** at its clock and key. -/
abbrev Sett (L : Local ep p) : Prop :=
  AC.Settled (sp := params L) L.node.ac (acFrame L) L.time L.key

/-- The node released an envelope in the slot of its clock. -/
abbrev Fired (L : Local ep p) : Prop := ∃ b ∈ L.released, b.slot = (params L).slot L.time

/-- A queued candidate that is safe to record. -/
inductive CandOK (L : Local ep p) : Model.Msg (Item p.n) (Body p.n) → Prop
  | head (v : HeadVote p.n) (voted : L.node.ac.voted = (params L).slot L.time)
      (held : AC.HeadHeld L.node.ac v) : CandOK L (.data (.ac (.head v)))
  | ptc (v : PtcVote p.n)
      (late : (params L).ts ((params L).slot L.time) + (params L).Δ < L.time) :
      CandOK L (.data (.ac (.ptc v)))
  | envelope (E : Envelope p.n) (fired : Fired L) (sett : Sett L)
      (block : ∃ e ∈ L.node.ac.blocks, e.1.root = E.root ∧ e.1.slot = (params L).slot L.time) :
      CandOK L (.data (.ac (.envelope E)))

/-- **A good node**: a quiet builder release or a settled AC state, and safe candidates. -/
structure Good (L : Local ep p) : Prop where
  release : QuietRelease L ∨ Sett L
  safe : ∀ c ∈ L.outbox, CandOK L c.1

/-- What only grows inside an event: the key and clock stay, released bids, held blocks and the
HEAD pool (at the front) grow, and a guard at the slot stays. -/
structure Mono (L U : Local ep p) : Prop where
  key : U.key = L.key := by rfl
  time : U.time = L.time := by rfl
  released : L.released ⊆ U.released := by exact fun _ h => h
  blocks : L.node.ac.blocks ⊆ U.node.ac.blocks := by exact fun _ h => h
  heads : ∃ l, U.node.ac.heads = l ++ L.node.ac.heads := by exact ⟨[], rfl⟩
  voted : L.node.ac.voted = (params L).slot L.time →
    U.node.ac.voted = (params L).slot L.time := by exact id

/-- Safe candidates stay safe along growth, given settledness when it is needed. -/
theorem CandOK.mono {L U : Local ep p} {m : Model.Msg (Item p.n) (Body p.n)} (h : CandOK L m)
    (hm : Mono L U) (hs : Sett L → Sett U) : CandOK U m := by
  have ht : (params U).slot U.time = (params L).slot L.time := congrArg _ hm.time
  cases h with
  | head v h1 h2 => exact .head v (ht ▸ hm.voted h1) (h2.mono hm.heads)
  | ptc v h => exact .ptc v (by rw [hm.time]; exact h)
  | envelope E hf h2 he =>
    exact .envelope E (hf.imp fun _ h => ⟨hm.released h.1, h.2.trans ht.symm⟩) (hs h2)
      (he.imp fun _ h => ⟨hm.blocks h.1, h.2.1, h.2.2.trans ht.symm⟩)

/-- `U` equals `L` in what a HEAD attempt and a builder release read. -/
structure Same (L U : Local ep p) : Prop where
  key : U.key = L.key := by rfl
  time : U.time = L.time := by rfl
  released : U.released = L.released := by rfl
  offered : U.offered = L.offered := by rfl
  reservations : U.reservations = L.reservations := by rfl
  frame : Goldilocks.Node.frame U.node = Goldilocks.Node.frame L.node := by rfl
  ac : AC.WalkAgree U.node.ac L.node.ac := by exact AC.walkAgree_refl _

theorem Same.sett {L U : Local ep p} (h : Same L U) (hs : Sett L) : Sett U := by
  change AC.Settled (sp := params L) U.node.ac (eraseFrame (Goldilocks.Node.frame U.node))
    U.time U.key
  rw [h.frame, h.time, h.key]
  exact AC.Settled.of_walkAgree hs h.ac

theorem Same.quiet {L U : Local ep p} (h : Same L U) (hq : QuietRelease L) : QuietRelease U := by
  obtain ⟨_, _, ha, -⟩ := AC.walkAgree_iff.mp h.ac
  refine hq.of_inputs h.key h.time h.released h.offered h.reservations (by rw [ha]) ?_
  rw [ha, h.frame, h.time]
  rfl

theorem Same.mono {L U : Local ep p} (h : Same L U) : Mono L U := by
  obtain ⟨_, _, ha, -⟩ := AC.walkAgree_iff.mp h.ac
  exact ⟨h.key, h.time, h.released ▸ fun _ h => h, ha ▸ fun _ h => h,
    ⟨[], by rw [ha]; rfl⟩, by rw [ha]; exact id⟩

theorem Good.same {L U : Local ep p} (h : Good L) (hs : Same L U)
    (ho : U.outbox ⊆ L.outbox := by exact fun _ h => h) : Good U :=
  ⟨h.release.imp hs.quiet hs.sett, fun c hc => (h.safe c (ho hc)).mono hs.mono hs.sett⟩

/-! ## Stored headers -/

/-- Stored headers make the erased AC state the AC state. -/
theorem Headers.eraseState_eq {L : Local ep p} (h : Headers L) :
    eraseState L.node.ac = L.node.ac := by
  have hb : L.node.ac.blocks.map (Prod.map eraseBlock id) = L.node.ac.blocks := by
    conv_rhs => rw [← List.map_id L.node.ac.blocks]
    apply List.map_congr_left
    rintro ⟨⟨_, _, _, _, _, _, ⟨_, _, _, pe⟩⟩, u⟩ hB
    obtain rfl : pe = [] := ((headers_iff L).mp h _ hB).2.1
    rfl
  change {L.node.ac with blocks := L.node.ac.blocks.map (Prod.map eraseBlock id)} = L.node.ac
  rw [hb]
  rfl

/-- Stored headers read only the AC blocks and the stored blocks. -/
theorem Headers.keep {L U : Local ep p} (h : Headers L)
    (hb : U.node.ac.blocks = L.node.ac.blocks := by rfl)
    (hf : U.node.fg.blocks = L.node.fg.blocks := by rfl) : Headers U := by
  rw [headers_iff] at h ⊢
  rwa [hb, hf]

/-- A held block of the AC log is the erased image of a stored block. -/
theorem Headers.stored {L : Local ep p} (h : Headers L) {e} (he : e ∈ L.node.ac.blocks) :
    ∃ D ∈ L.node.fg.tree, D.root = e.1.root ∧ D.slot = e.1.slot := by
  obtain ⟨-, -, D, hD, hDe⟩ := (headers_iff L).mp h e he
  have hr : D.root = e.1.root := congrArg (·.root) hDe
  exact ⟨D, by change L.node.fg.blocks D.root = some D; rwa [hr], hr, congrArg (·.slot) hDe⟩

/-- A step logs at most the admitted block that it stores. -/
private theorem headers_inv (hn : 0 < p.n) : DutyInv (ep := ep) (p := p) AnyObj Headers := by
  let I (st : NodeSt ep p hn) : Prop := ∀ e ∈ st.ac.blocks, e.1.slot = e.1.acPayload.bid.slot ∧
    e.1.acPayload.paymentEvidence = [] ∧ ∃ B, st.fg.blocks e.1.root = some B ∧ eraseBlock B = e.1
  suffices h : ∀ k, NodeInv (ep := ep) (hn := hn) k I from
    have h := NodeInv.duty h
    ⟨⟨fun s hL => (headers_iff _).mpr (h.step s ((headers_iff _).mp hL)), fun _ _ _ => trivial⟩,
      fun s hL => (headers_iff _).mpr (h.own s ((headers_iff _).mp hL))⟩
  intro k st st' hs h
  have he : (eraseState st.ac).blocks = st.ac.blocks := congrArg State.blocks
    (Headers.eraseState_eq (L := {Family.init ep p k fun _ => true with node := st})
      ((headers_iff _).mpr h))
  have hl : ∀ B ∈ st.ac.blocks.map Prod.fst, st.fg.blocks B.root ≠ none := by
    rintro _ hB hn
    obtain ⟨e, hm, rfl⟩ := List.mem_map.mp hB
    obtain ⟨-, -, D, hD, -⟩ := h e hm
    cases hn.symm.trans hD
  rcases hs.log hl with ⟨hf, ha⟩ | ⟨B, t, hB, hf, ha⟩
  · change ∀ e ∈ st'.ac.blocks, _
    rw [show st'.ac.blocks = st.ac.blocks from ha.elim id (·.trans he), hf]
    exact h
  · change ∀ e ∈ st'.ac.blocks, _
    rw [ha, hf, he]
    refine List.forall_mem_cons.mpr ⟨⟨hB.slot,
      congrArg (·.acPayload.paymentEvidence) hB.erased.symm, B, Function.update_self .., hB.erased⟩,
      fun e hm => ?_⟩
    obtain ⟨hs, hp, D, hD, heq⟩ := h e hm
    refine ⟨hs, hp, D, ?_, heq⟩
    rwa [Function.update_of_ne fun hr => hl _ (List.mem_map_of_mem hm) (by
      rw [show e.1.root = B.root from hr]; exact hB.fresh)]

/-- The node chain and the stored headers. -/
structure Stored (L : Local ep p) : Prop where
  chain : AC.NodeChain (sp := params L) L.node
  headers : Headers L

theorem stored_inv : LocalInv (ep := ep) (p := p) AnyObj Stored where
  pending _ _ _ := trivial
  step {L _ _} s h := ⟨nodeChain_inv.step s h.chain,
    (headers_inv (Nat.zero_lt_of_lt L.key.isLt)).step s h.headers⟩

/-! ## AC calls -/

/-- The own AC emissions of a transition are queued after the old entries. -/
theorem mem_publish_outbox {L : Local ep p} {origin : Option (Object p.n)}
    {r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L)))}
    {c : Candidate p.n} (hc : c ∈ (publish L origin r).outbox) :
    c ∈ L.outbox ∨ ∃ l, .ac l ∈ r.2 ∧ ∃ e ∈ l.emits, c.1 = .data (.ac e.msg) := by
  refine (List.mem_append.mp hc).imp_right fun hc => ?_
  obtain ⟨q, hq, hc⟩ := List.mem_flatMap.mp hc
  cases q with
  | fg _ => cases hc
  | ac l =>
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    exact ⟨l, hq, e, he, rfl⟩

/-- The HEAD attempt with which the AC call of a message or of an accepted block ends: `X` is the
state after its receipt. -/
noncomputable abbrev attempt (L : Local ep p) (Φ : Frame p.n) (X : State p.n) :=
  AC.tryHead (params L) (AC.optimistic (params L) X Φ L.time) Φ L.time L.key

/-- **An AC call of a message or of an accepted block** leaves a settled node and queues only safe
HEADs. -/
theorem call_good {L U : Local ep p} {X : State (params L).n}
    (hac : U.node.ac = (attempt L (acFrame U) X).1) (hout : ∀ c ∈ U.outbox, c ∈ L.outbox ∨
      ∃ e ∈ (attempt L (acFrame U) X).2, c.1 = .data (.ac e.msg))
    (hX : AC.LockChain (sp := params L) (acFrame U) X) (hb : L.node.ac.blocks ⊆ X.blocks)
    (hh : ∃ l, X.heads = l ++ L.node.ac.heads) (hv : X.voted = L.node.ac.voted)
    (hk : U.key = L.key := by rfl) (ht : U.time = L.time := by rfl)
    (hr : U.released = L.released := by rfl) : Sett U ∧ (Good L → Good U) := by
  have hS : Sett U := by
    change AC.Settled (sp := params L) U.node.ac (acFrame U) U.time U.key
    rw [hac, ht, hk]
    exact AC.settled_tryHead_optimistic hX L.key
  obtain ⟨⟨l, h1⟩, h2, h3, he⟩ := AC.tryHead_facts (sp := params L)
    (AC.optimistic (params L) X (acFrame U) L.time) (acFrame U) L.time L.key
  rw [← hac] at h1 h2 h3 he
  replace h1 := h1.trans (congrArg (l ++ ·) (AC.optimistic_heads ..))
  replace h2 := h2.trans (AC.optimistic_blocks ..)
  replace h3 := h3.imp_left (·.trans ((AC.optimistic_voted ..).trans hv))
  refine ⟨hS, fun hg => ⟨.inr hS, fun c hc => ?_⟩⟩
  rcases hout c hc with hc | ⟨e, hem, hm⟩
  · exact (hg.safe c hc).mono ⟨hk, ht, hr ▸ fun _ h => h, h2 ▸ hb,
      let ⟨l', h⟩ := hh; ⟨l ++ l', by rw [h1, h, List.append_assoc]⟩,
      fun h => h3.elim (·.trans h) id⟩ fun _ => hS
  · obtain ⟨v, hv1, hv2, hv3⟩ := he e hem
    rw [hm, hv1]
    exact .head v (by rw [ht]; exact hv2) hv3

theorem message_good {L : Local ep p} (hs : Stored L) (origin : Option (Object p.n))
    (m : Message p.n) :
    let U := publish L origin (Goldilocks.Node.onMessage L.key L.node L.time m)
    Sett U ∧ (Good L → Good U) := by
  have hlk : (AC.receive (params L) (eraseState L.node.ac) L.time m).locks = L.node.ac.locks :=
    (AC.receive_locks (A := eraseState L.node.ac) m).1
  refine call_good (X := AC.receive (params L) (eraseState L.node.ac) L.time m) rfl
    (fun c hc => (mem_publish_outbox hc).imp_right fun ⟨l, hl, h⟩ => ?_)
    (AC.lockChain_of_locks_eq hlk (AC.nodeChain_iff.mp hs.chain).2.2.2) ?_
    (by rw [hs.headers.eraseState_eq]; exact (AC.receive_heads_blocks (sp := params L) _ _ m).1)
    (AC.receive_voted ..)
  · rw [hs.headers.eraseState_eq, AC.receive_blocks]
    exact fun _ h => h
  · obtain rfl := Goldilocks.Cut.ac.inj (List.mem_singleton.mp hl)
    exact h

/-- **What one received object does to the node**: `ingest_ind`, with the call of a refused block
apart. Such a call changes only the declarations. -/
theorem ingest_shape {L : Local ep p} {o : Object p.n} {ds : List (Item p.n × Nat)}
    {Q : Local ep p → Prop} (same : Q L)
    (wait : missingDependency L o → ∀ pd, (∀ e, e ∈ pd ↔ e ∈ L.pending ∨ e = (o, ds)) →
      Q { L with pending := pd })
    (mark : Passed L o → ∀ r : Relayed L o, Q {L with seen := o :: L.seen, relay := r})
    (message : Passed L o → ∀ m, o.msg = .data (.ac m) → ∀ r : Relayed L o,
      let S := {L with seen := o :: L.seen, relay := r}
      Q (publish S (some o) (Goldilocks.Node.onMessage S.key S.node S.time m)))
    (attestation : ∀ a, o.msg = .data (.fg a) → ∀ r : Relayed L o, Q {L with
      seen := o :: L.seen, relay := r, node := {L.node with fg := L.node.fg.onAttestation a}})
    (refused : ∀ B d, Carries L o ds B d → ∀ (r : Relayed L o) c,
      Q {declared {L with seen := o :: L.seen} d with relay := r, certificates := c})
    (accepted : ∀ B d, Carries L o ds B d → ∀ fg, L.node.fg.onBlock B = some fg →
      ∀ (r : Relayed L o) c v,
      let S := declared {L with seen := o :: L.seen} d
      let a := Goldilocks.Node.acCall S.key {S.node with fg := fg} S.time (.block B)
      Q {publish S (some o) (a.1, [.fg (.block B true), a.2]) with
        relay := r, certificates := c, reservations := v}) : Q (ingest L o ds) := by
  classical
  -- A reservation is made for an accepted block only.
  have hres : (ingest L o ds).reservations = L.reservations ∨
      (ingest L o ds).node.fg.blocks ≠ L.node.fg.blocks := by
    let P (U : Local ep p) := U.reservations = L.reservations ∨ U.node.fg.blocks ≠ L.node.fg.blocks
    change P (ingest L o ds)
    have same {U : Local ep p} (h : U.reservations = L.reservations) : P U := .inl h
    have new {U : Local ep p} (h : U.node.fg.blocks ≠ L.node.fg.blocks) : P U := .inr h
    clear_value P
    unfold ingest
    dsimp only
    repeat' split
    all_goals first
      | exact same rfl
      | (rename_i hg hB
         refine new fun h => ?_
         have hb := (congrFun h _).symm.trans hB
         cases (Option.isNone_iff_eq_none.mp hg.1).symm.trans hb)
  revert hres
  rw [← CallLog.ingestLog_state L o ds .restart]
  refine CallLog.ingestLog_cases (Q := fun U _ => U.reservations = L.reservations ∨
      U.node.fg.blocks ≠ L.node.fg.blocks → Q U) (fun _ _ => same) (fun _ hm pd h _ => wait hm pd h)
    (fun h r _ => mark h.toPassed r) (fun h m hm _ _ r _ => message h m hm r)
    (fun _ a ha _ _ _ r _ => attestation a ha r) fun _ B d hc hs r c v => ?_
  let S := declared {L with seen := o :: L.seen} d
  rcases CallLog.onBlock_cases (S := S) hs with ⟨-, he⟩ | ⟨fg, hfg, he⟩ <;> dsimp only <;> rw [he]
  · have hS : publish S (some o) (S.node, [.fg (.block B false)]) = S := by
      simp [publish, transition]
    rw [hS]
    intro hv
    obtain rfl : v = L.reservations := hv.resolve_right fun h => h rfl
    exact refused B d hc r c
  · exact fun _ => accepted B d hc fg hfg r c v

/-- **An ingest step** keeps a good node. -/
theorem Good.ingest {L : Local ep p} (h : Good L) (hs : Stored L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : Good (ingest L o ds) := by
  have declared {B d} (hc : Carries L o ds B d) : AC.WalkAgree (sp := params L)
      {L.node.ac with declarations := d} L.node.ac := by
    obtain ⟨i, k, s, dg, -, -, -, rfl, hn, -, -, -, -, rfl⟩ := hc
    refine AC.walkAgree_declare (fun e he hr => ?_) _
    obtain ⟨D, hD, hDr, -⟩ := hs.headers.stored he
    change L.node.fg.blocks D.root = some D at hD
    rw [hDr, hr, hn] at hD
    cases hD
  refine ingest_shape h (fun _ _ _ => h.same {}) (fun _ _ => h.same {})
    (fun _ m _ r => (message_good (L := {L with seen := o :: L.seen, relay := r})
      ⟨hs.chain, hs.headers.keep⟩ (some o) m).2 (h.same {}))
    (fun a _ _ => h.same { frame := (Goldilocks.Store.accept_is_frame_step _ _ _ L.node.fg
      (AC.nodeChain_iff.mp hs.chain).1).2 a }) (fun B d hc r c => h.same { ac := declared hc })
    fun B d hc fg hfg r c v => ?_
  let S := Family.declared {L with seen := o :: L.seen} d
  refine (call_good (L := S) rfl (fun c hc => (mem_publish_outbox hc).imp_right
      fun ⟨l, hl, h⟩ => ?_) (AC.lockChain_of_locks_eq ?_ (AC.nodeChain_iff.mp
        (AC.nodeChain_fgBlock hs.chain hfg hc.binds)).2.2.2) ?_ ⟨[], ?_⟩ ?_).2
    (h.same { ac := declared hc })
  · obtain rfl := Goldilocks.Cut.ac.inj (List.mem_singleton.mp ((List.mem_cons.mp hl).resolve_left
      nofun))
    exact h
  all_goals sorry

/-! ## The builder release -/

/-- A node that released in the slot of its clock has a quiet release. -/
theorem quiet_of_fired {L : Local ep p} (h : Fired L) : QuietRelease L := by
  classical
  obtain ⟨b, hb, hbs⟩ := h
  have hany : L.released.any (·.slot == (params L).slot L.time) = true :=
    List.any_eq_true.mpr ⟨b, hb, beq_iff_eq.mpr hbs⟩
  rw [quietRelease_iff]
  unfold Family.release
  dsimp only
  simp only [hany, ↓reduceIte]

/-- **The two outcomes of a release**: only the check log changes, or an own block of the slot,
held, is released, queueing its envelope. -/
theorem release_cases (L : Local ep p) :
    (∃ cs, release L = {L with releaseChecks := cs}) ∨
    ∃ B u cs, ∃ c : Candidate p.n, (B, u) ∈ L.node.ac.blocks ∧ B.slot = (params L).slot L.time ∧
      (∃ d, c.1 = .data (.ac (.envelope ⟨L.key, (params L).slot L.time, B.root, d⟩))) ∧
      release L = {L with
        releaseChecks := cs
        released := B.acPayload.bid :: L.released
        outbox := L.outbox ++ [c]} := by
  classical
  unfold release
  dsimp only
  split
  · exact Or.inl ⟨_, rfl⟩
  · rename_i B hB
    right
    split_ifs at hB
    all_goals
      obtain ⟨hm, hp⟩ := List.mem_filter.mp (List.mem_of_find?_eq_some hB)
      obtain ⟨⟨B', u⟩, hBu, rfl⟩ := List.mem_map.mp hm
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      exact ⟨B', u, _, _, hBu, hp.1.2, ⟨_, rfl⟩, rfl⟩

/-- A quiet release only rewrites its check log. -/
theorem release_of_quiet {L : Local ep p} (hq : QuietRelease L) :
    ∃ cs, release L = {L with releaseChecks := cs} := by
  rcases release_cases L with h | ⟨B, u, cs, c, -, -, -, he⟩
  · exact h
  · have := congrArg List.length ((quietRelease_iff L).mp hq)
    rw [he] at this
    simp at this

/-- **A release step** leaves a quiet release and keeps a good node: a release that fires does so on
a settled node and queues a safe envelope. -/
theorem release_step {L : Local ep p} (hh : Headers L) :
    QuietRelease (release L) ∧ (Good L → Good (release L)) := by
  rcases release_cases L with ⟨cs, he⟩ | ⟨B, u, cs, c, hBu, hBs, ⟨d, hc⟩, he⟩
  · have hq : QuietRelease L := by rw [quietRelease_iff, he]
    rw [he]
    exact ⟨Same.quiet {} hq, fun h => h.same {}⟩
  · have hf : Fired (release L) := by
      rw [he]
      exact ⟨B.acPayload.bid, List.mem_cons_self, ((headers_iff L).mp hh _ hBu).1.symm.trans hBs⟩
    refine ⟨quiet_of_fired hf, fun hg => ⟨.inl (quiet_of_fired hf), ?_⟩⟩
    have hs : Sett L := hg.release.resolve_left fun hq => by
      obtain ⟨_, h⟩ := release_of_quiet hq
      have := congrArg (List.length ∘ Local.outbox) (he.symm.trans h)
      simp at this
    rw [he] at hf ⊢
    refine List.forall_mem_append.mpr ⟨fun c' hc' =>
      (hg.safe c' hc').mono { released := fun _ h => List.mem_cons_of_mem _ h } id, ?_⟩
    rw [List.forall_mem_singleton, hc]
    exact .envelope _ hf hs ⟨(B, u), hBu, rfl, hBs⟩

/-! ## Composite steps -/

/-- **A retry** keeps a good node. -/
theorem Good.retry {L : Local ep p} (h : Good L) (hs : Stored L) (k : Nat) : Good (retry k L) :=
  (retry_ind (Q := fun U => Stored U ∧ Good U)
    (fun U _ _ h => ⟨⟨h.1.chain, h.1.headers.keep⟩, h.2.same {}⟩)
    (fun U o ds h => ⟨stored_inv.ingest h.1 trivial, h.2.ingest h.1 o ds⟩)
    (fun U h => ⟨stored_inv.release h.1, (release_step h.1.headers).2 h.2⟩) k ⟨hs, h⟩).2

/-- Without a proposer item, a proposal note of one object changes nothing. -/
theorem noteProposals_of_not_item (L : Local ep p) (o : Object p.n)
    (ds : List (Item p.n × Nat)) (h : ∀ i, o.msg ≠ .item i) : noteProposals L [o] ds = L := by
  unfold noteProposals
  simp only [List.foldl_cons, List.foldl_nil]
  split
  · rename_i i _ hi
    exact (h i hi).elim
  · rfl

/-- A proposal note on a quiet node with an empty outbox leaves a good node. -/
theorem good_note {L : Local ep p} (hq : QuietRelease L) (ho : L.outbox = [])
    (os : List (Object p.n)) (ds : List (Item p.n × Nat)) : Good (noteProposals L os ds) :=
  ⟨.inl (hq.of_inputs rfl rfl rfl rfl rfl rfl rfl), fun c hc => by
    change c ∈ L.outbox at hc
    rw [ho] at hc
    cases hc⟩

/-- **A process step** from a quiet node with an empty outbox leaves a good node. -/
theorem good_process {L : Local ep p} (hs : Stored L) (hq : QuietRelease L) (ho : L.outbox = [])
    (o : Object p.n) (ds : List (Item p.n × Nat)) : Good (process L o ds) := by
  unfold process
  exact (List.foldlRecOn (motive := fun U => Stored U ∧ Good U) _ _
    ⟨stored_inv.note hs _ _, good_note hq ho _ _⟩ fun U h x _ =>
      have h₁ := stored_inv.ingest (o := x) (ds := ds) h.1 trivial
      have h₂ := stored_inv.release h₁
      ⟨stored_inv.retry _ h₂, ((release_step h₁.headers).2 (h.2.ingest h.1 x ds)).retry h₂ _⟩).2

/-- **A recording step** keeps a good node, when its proposal note does. -/
theorem good_recordOwn {L : Local ep p} (hs : Stored L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) (hg : Good (noteProposals L [o] ds)) : Good (recordOwn L o ds) :=
  have hn := stored_inv.note hs [o] ds
  (recordOwn_ind (Q := fun U => Stored U ∧ Good U)
    ⟨stored_inv.ingest hn trivial, hg.ingest hn o ds⟩
    (fun _ h => ⟨stored_inv.release h.1, (release_step h.1.headers).2 h.2⟩)
    fun k _ h => ⟨stored_inv.retry k h.1, h.2.retry h.1 k⟩).2

end Consensus.EpbsGoldilocks.Family

end

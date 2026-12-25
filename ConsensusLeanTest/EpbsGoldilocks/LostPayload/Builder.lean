module
public import ConsensusLeanTest.EpbsGoldilocks.RunKit.AC
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.IngestInd
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledStep
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.EventInd
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.MsgAdmit

@[expose] public section

/-! # A late payload: what a builder releases

Any state that a node reaches while it handles objects and runs its duties is good (`Good`): the
envelopes it queues are ones that the release rule allows (`EnvOK`), and it queues one for each bid
that it counts as released. -/

namespace Consensus.EpbsGoldilocks.LostPayload
open Family Wire

variable {ep : EpbsParams} {p : Model.Public}

/-- The records that grow while a node handles an event. -/
structure Grows (L U : Local ep p) : Prop where
  key : U.key = L.key
  blocks : L.node.ac.blocks ⊆ U.node.ac.blocks
  heads : L.node.ac.heads ⊆ U.node.ac.heads
  offered : L.offered ⊆ U.offered

theorem Grows.refl (L : Local ep p) : Grows L L :=
  ⟨rfl, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩

theorem Grows.trans {L U W : Local ep p} (h : Grows L U) (h' : Grows U W) : Grows L W :=
  ⟨h'.key.trans h.key, fun _ hx => h'.blocks (h.blocks hx), fun _ hx => h'.heads (h.heads hx),
    fun _ hx => h'.offered (h.offered hx)⟩

/-- The signers of the HEAD votes of slot `s` for the block `root` in the pool. -/
def voters {n : Nat} (A : State n) (s root : Nat) : Finset (Fin n) :=
  ((A.heads.filter fun e => e.1.slot = s ∧ e.1.target.root = root).map (·.1.signer)).toFinset

/-- **The envelope `P` is one that the builder may release**: it is for a held block, and for a
block of another proposer with a bid that the builder offered and with enough votes. -/
def EnvOK (L : Local ep p) (P : Envelope p.n) : Prop :=
  P.signer = L.key ∧ ∃ B u, (B, u) ∈ L.node.ac.blocks ∧ B.slot = P.slot ∧ B.root = P.root ∧
    B.acPayload.bid.builder = L.key ∧
    (B.proposer ≠ L.key → ep.eager L.key.val = false → (B.acPayload.bid, P.payload) ∈ L.offered ∧
      releaseCount (min p.n ep.headSeats) ≤ (voters L.node.ac P.slot P.root).card)

theorem EnvOK.mono {L U : Local ep p} (h : Grows L U) {P : Envelope p.n} (hP : EnvOK L P) :
    EnvOK U P := by
  obtain ⟨hs, B, u, hB, h1, h2, h3, h4⟩ := hP
  refine ⟨hs.trans h.key.symm, B, u, h.blocks hB, h1, h2, h3.trans h.key.symm, ?_⟩
  rw [h.key]
  refine fun hp he => ⟨h.offered (h4 hp he).1, (h4 hp he).2.trans (Finset.card_le_card ?_)⟩
  intro k hk
  simp only [voters, List.mem_toFinset, List.mem_map, List.mem_filter] at hk ⊢
  obtain ⟨e, ⟨he, hc⟩, rfl⟩ := hk
  exact ⟨e, ⟨h.heads he, hc⟩, rfl⟩

/-- A queued candidate: an envelope is one that the builder may release, and no bid is queued. -/
def CandOK (L : Local ep p) (c : Candidate p.n) : Prop :=
  (∀ P, c.1 = .data (.ac (.envelope P)) → c.2 = [] ∧ EnvOK L P) ∧ ∀ b, c.1 ≠ .data (.ac (.bid b))

/-- **What handling keeps**, from the state `L₀` on: the records grow, queued candidates are good,
and each bid released since then has its envelope in the queue. -/
structure Handles (L₀ L : Local ep p) : Prop where
  grows : Grows L₀ L
  headers : Headers L
  digests : ∀ e ∈ L.offered, e.2 = e.1.digest
  queue : ∀ c ∈ L.outbox, CandOK L c
  released : ∀ b ∈ L.released, b ∈ L₀.released ∨
    ∃ P, (.data (.ac (.envelope P)), []) ∈ L.outbox ∧ P.slot = b.slot
  kept : L₀.outbox ⊆ L.outbox

theorem Handles.base {L : Local ep p} (hh : Headers L) (hd : ∀ e ∈ L.offered, e.2 = e.1.digest)
    (hq : ∀ c ∈ L.outbox, CandOK L c) : Handles L L :=
  ⟨.refl L, hh, hd, hq, fun _ h => Or.inl h, List.Subset.refl _⟩

/-- A change that keeps the queue and the bids. -/
theorem Handles.keep {L₀ L U : Local ep p} (h : Handles L₀ L) (hg : Grows L U) (hh : Headers U)
    (ho : U.offered = L.offered) (hr : U.released = L.released) {new : List (Candidate p.n)}
    (hq : U.outbox = L.outbox ++ new) (hn : ∀ c ∈ new, CandOK U c) : Handles L₀ U where
  grows := h.grows.trans hg
  headers := hh
  digests := ho ▸ h.digests
  queue c hc := by
    rw [hq] at hc
    rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨h1, h2⟩ := h.queue c hc
      exact ⟨fun P hP => ⟨(h1 P hP).1, (h1 P hP).2.mono hg⟩, h2⟩
    · exact hn c hc
  released b hb := by
    rw [hr] at hb
    refine (h.released b hb).imp_right fun ⟨P, hP, hs⟩ => ⟨P, ?_, hs⟩
    rw [hq]; exact List.mem_append_left _ hP
  kept _ hc := by rw [hq]; exact List.mem_append_left _ (h.kept hc)

/-! ## The handlers -/

section AC
open Goldilocks.AC (ACParams)
variable {sp : ACParams}

/-- An AC call that is no restart keeps the HEAD pool. -/
theorem step_heads (self : Fin sp.n) (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (c : (epbsAC sp).Call) (hc : c ≠ .restart) :
    A.heads ⊆ ((epbsAC sp).step self A Φ t c).1.heads := by
  classical
  intro e he
  cases c with
  | tick =>
    change e ∈ (AC.tick sp (eraseState A) (eraseFrame Φ) t self).1.heads
    unfold AC.tick
    dsimp only
    split
    · exact he
    split
    · exact AC.tryHead_heads_sub self e he
    split
    · have hU : e ∈ (if sp.slot t = 0 then eraseState A else
          AC.regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)).heads := by
        split
        · exact he
        · unfold AC.regular AC.record; dsimp only
          split
          · exact he
          · split_ifs <;> exact he
      generalize (if sp.slot t = 0 then eraseState A else
          AC.regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)) = U at hU
      split
      · exact hU
      · exact hU
    · exact he
  | proposal =>
    change e ∈ (AC.proposal sp (eraseState A) (eraseFrame Φ) t).1.heads
    unfold AC.proposal; dsimp only
    split
    · exact he
    · exact he
  | toFG => exact he
  | message m =>
    refine AC.tryHead_heads_sub self e ?_
    rw [Kit.heads_optimistic]
    cases m with
    | head v =>
      dsimp only [AC.receive, Pool.receive]
      split
      · exact List.mem_cons_of_mem _ he
      · exact he
    | _ => dsimp only [AC.receive]; first | exact he | (split <;> exact he)
  | block B =>
    refine AC.tryHead_heads_sub self e ?_
    rw [Kit.heads_optimistic]
    split <;> exact he
  | restart => exact absurd rfl hc

end AC

/-- The queue after a publication: what the calls `cuts` emit is added. -/
theorem publish_queue {L : Local ep p} (o : Option (Object p.n))
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L))))
    (hr : ∀ l, .ac l ∈ r.2 → ∀ em ∈ l.emits, (∃ a, em.msg = .head a) ∨ ∃ a, em.msg = .ptc a) :
    ∃ new, (publish L o r).outbox = L.outbox ++ new ∧
      ∀ U : Local ep p, ∀ x ∈ new, CandOK U x := by
  refine ⟨_, rfl, fun U x hx => ?_⟩
  obtain ⟨q, hq, hx⟩ := List.mem_flatMap.1 hx
  cases q with
  | fg _ => cases hx
  | ac l =>
    obtain ⟨em, hem, rfl⟩ := List.mem_map.1 hx
    rcases hr l hq em hem with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
      exact ⟨fun _ h => (by rw [ha] at h; cases h), fun _ h => by rw [ha] at h; cases h⟩

/-- An AC call that is no restart emits votes only, and the records grow. -/
theorem acCall_grows {sp : Goldilocks.AC.ACParams} (k : Fin sp.n)
    (st : Goldilocks.NodeState (epbsAC sp)) (hst : eraseState st.ac = st.ac) (t : Time)
    (c : (epbsAC sp).Call) (hc : c ≠ .restart) :
    let r := Goldilocks.Node.acCall k st t c
    st.ac.blocks ⊆ r.1.ac.blocks ∧ st.ac.heads ⊆ r.1.ac.heads ∧
      ∀ l, .ac l = r.2 → ∀ em ∈ l.emits, (∃ a, em.msg = .head a) ∨ ∃ a, em.msg = .ptc a := by
  intro r
  refine ⟨fun e he => ?_, step_heads k st.ac (Goldilocks.Node.frame st) t c hc,
    fun l hl em hem => ?_⟩
  · exact Kit.blocks_step_mono k st.ac (Goldilocks.Node.frame st) t c e (by rw [hst]; exact he)
  · obtain rfl := Goldilocks.Cut.ac.inj hl
    exact (AC.step_emits_self _ k st.ac (Goldilocks.Node.frame st) t c em hem).imp
      (fun ⟨a, h, _⟩ => ⟨a, h⟩) fun ⟨a, h, _⟩ => ⟨a, h⟩

theorem Handles.note {L₀ L : Local ep p} (h : Handles L₀ L) (os : List (Object p.n))
    (ds : List (Item p.n × Nat)) : Handles L₀ (noteProposals L os ds) :=
  h.keep (new := []) ⟨rfl, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
    (h.headers.of_eq rfl rfl) rfl rfl (List.append_nil _).symm fun _ h => by cases h

theorem Handles.ingest {L₀ L : Local ep p} (h : Handles L₀ L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : Handles L₀ (Family.ingest L o ds) := by
  have hH := h.headers.ingest o ds
  revert hH
  have same : ∀ U : Local ep p, U.key = L.key → U.node.ac = L.node.ac → U.offered = L.offered →
      U.released = L.released → U.outbox = L.outbox → Headers U → Handles L₀ U :=
    fun U h1 h2 h3 h4 h5 hU => h.keep (new := [])
      ⟨h1, by rw [h2], by rw [h2], by rw [h3]⟩ hU h3 h4 (by rw [h5, List.append_nil])
      fun _ h => absurd h List.not_mem_nil
  refine ingest_ind (Q := fun U => Headers U → Handles L₀ U) ?_ (fun _ _ _ _ _ => ?_)
    (fun _ _ => ?_) (fun _ m _ _ _ r => ?_) (fun _ a _ _ _ _ _ => ?_) (fun _ B d _ r c v => ?_)
  · exact same L rfl rfl rfl rfl rfl
  · exact same _ rfl rfl rfl rfl rfl
  · exact same _ rfl rfl rfl rfl rfl
  · intro S hU
    obtain ⟨h1, h2, h3⟩ := acCall_grows S.key S.node (h.headers.of_eq rfl rfl).eraseState_eq S.time
      (.message m) nofun
    obtain ⟨new, hq, hn⟩ := publish_queue (L := S) (some o)
      (Goldilocks.Node.onMessage S.key S.node S.time m)
      fun l hl => h3 l (List.mem_singleton.1 hl)
    exact h.keep ⟨rfl, h1, h2, List.Subset.refl _⟩ hU rfl rfl hq (hn _)
  · exact same _ rfl rfl rfl rfl rfl
  · intro S hU
    have hS : eraseState S.node.ac = S.node.ac :=
      Headers.eraseState_eq (L := S) (h.headers.of_eq rfl rfl)
    have key : ∃ r, Goldilocks.Node.onBlock S.key S.node S.time B = r ∧
        S.node.ac.blocks ⊆ r.1.ac.blocks ∧ S.node.ac.heads ⊆ r.1.ac.heads ∧
        ∀ l, .ac l ∈ r.2 → ∀ em ∈ l.emits, (∃ a, em.msg = .head a) ∨ ∃ a, em.msg = .ptc a := by
      refine ⟨_, rfl, ?_⟩
      unfold Goldilocks.Node.onBlock
      split
      · exact ⟨List.Subset.refl _, List.Subset.refl _, fun _ h => by cases h⟩
      split
      · exact ⟨List.Subset.refl _, List.Subset.refl _, fun _ h => by
          cases List.mem_singleton.1 h⟩
      · rename_i fg _
        obtain ⟨h1, h2, h3⟩ := acCall_grows S.key {S.node with fg := fg} hS S.time (.block B) nofun
        refine ⟨h1, h2, fun l hl => h3 l ?_⟩
        rcases List.mem_cons.1 hl with hl | hl
        · cases hl
        · exact List.mem_singleton.1 hl
    obtain ⟨r', hr, h1, h2, h3⟩ := key
    obtain ⟨new, hq, hn⟩ := publish_queue (L := S) (some o) r' h3
    rw [hr] at hU ⊢
    exact h.keep ⟨rfl, h1, h2, List.Subset.refl _⟩ hU rfl rfl hq (hn _)

theorem mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} {b : β}
    (h : l.lookup a = some b) : (a, b) ∈ l := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.1 h
  exact List.mem_append_right _ List.mem_cons_self

theorem Handles.release {L₀ L : Local ep p} (h : Handles L₀ L) :
    Handles L₀ (Family.release L) := by
  classical
  have hH := h.headers.release
  revert hH
  unfold Family.release
  dsimp only
  split
  · exact fun hU => h.keep (new := []) ⟨rfl, List.Subset.refl _, List.Subset.refl _,
      List.Subset.refl _⟩ hU rfl rfl (List.append_nil _).symm fun _ h => absurd h List.not_mem_nil
  rename_i B hB
  split at hB
  · cases hB
  intro hU
  obtain ⟨hm, hp⟩ := List.mem_filter.1 (List.mem_of_find?_eq_some hB)
  obtain ⟨u, hBu⟩ : ∃ u, (B, u) ∈ L.node.ac.blocks := by
    obtain ⟨e, he, heB⟩ := List.mem_map.1 hm
    exact ⟨e.2, heB ▸ he⟩
  have hel := List.find?_some hB
  replace hel := of_decide_eq_true hel
  rw [Bool.and_eq_true, Bool.and_eq_true] at hp
  obtain ⟨⟨hb, hs⟩, -⟩ := hp
  replace hb : B.acPayload.bid.builder = L.key := eq_of_beq (α := Fin p.n) hb
  replace hs : B.slot = (params L).slot L.time := eq_of_beq hs
  have hbs : B.acPayload.bid.slot = B.slot := ((headers_iff L).1 h.headers _ hBu).1.symm
  refine ⟨h.grows.trans ⟨rfl, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩, hU,
    h.digests, fun c hc => ?_, fun b hb' => ?_, fun _ hc => List.mem_append_left _ (h.kept hc)⟩
  · rcases List.mem_append.1 hc with hc | hc
    · exact h.queue c hc
    · rw [List.mem_singleton.1 hc]
      refine ⟨fun P hP => ⟨rfl, ?_⟩, fun _ h => by cases h⟩
      cases hP
      refine ⟨rfl, B, u, hBu, hs, rfl, hb, fun hpr he => ?_⟩
      replace hpr : B.proposer ≠ L.key := hpr
      split at hel
      · exact absurd ‹_› hpr
      obtain ⟨ho, hel⟩ := hel
      split at hel
      · rename_i ht; exact absurd (he.symm.trans ht) nofun
      obtain ⟨-, hcount⟩ := hel
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ho
      refine ⟨?_, hcount.trans (Finset.card_le_card fun k hk => ?_)⟩
      · have hd : (if B.proposer = L.key then B.input else
            (L.offered.lookup B.acPayload.bid).getD B.input) = x := by
          rw [ite_eq_right hpr, hx]; rfl
        exact hd.symm ▸ mem_of_lookup hx
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hk
        obtain ⟨hv, hr⟩ := Finset.mem_filter.1 hv
        obtain ⟨w, hw, hvs⟩ := AC.mem_headView_held (Φ := Goldilocks.Node.frame L.node)
          (Finset.mem_filter.1 hv).1
        refine List.mem_toFinset.2 (List.mem_map.2 ⟨(v, w), List.mem_filter.2 ⟨hw, ?_⟩, rfl⟩)
        exact decide_eq_true ⟨hvs, hr⟩
  · rcases List.mem_cons.1 hb' with rfl | hb'
    · exact Or.inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hs.symm.trans hbs.symm⟩
    · exact (h.released b hb').imp_right fun ⟨P, hP, h⟩ => ⟨P, List.mem_append_left _ hP, h⟩

/-! ## Retries and duties -/

theorem Handles.retry {L₀ L : Local ep p} (h : Handles L₀ L) (k : Nat) :
    Handles L₀ (Family.retry k L) :=
  retry_ind (Q := Handles L₀)
    (fun _ _ _ hU => hU.keep (new := []) ⟨rfl, List.Subset.refl _, List.Subset.refl _,
      List.Subset.refl _⟩ (hU.headers.of_eq rfl rfl) rfl rfl (List.append_nil _).symm
        fun _ h => absurd h List.not_mem_nil)
    (fun _ o ds hU => hU.ingest o ds) (fun _ hU => hU.release) k h

theorem Handles.recordOwn {L₀ L : Local ep p} (h : Handles L₀ L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : Handles L₀ (Family.recordOwn L o ds) :=
  (((h.note [o] ds).ingest o ds).release).retry _

theorem Handles.process {L₀ L : Local ep p} (h : Handles L₀ L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : Handles L₀ (Family.process L o ds) :=
  List.foldlRecOn (motive := Handles L₀) _ _ (h.note o.parts ds)
    fun _ hU x _ => ((hU.ingest x ds).release).retry _

/-- The good state before a duty or a recorded object. -/
structure Good (L : Local ep p) : Prop where
  headers : Headers L
  digests : ∀ e ∈ L.offered, e.2 = e.1.digest
  queue : ∀ c ∈ L.outbox, CandOK L c

theorem Good.handles {L : Local ep p} (h : Good L) : Handles L L :=
  .base h.headers h.digests h.queue

theorem Handles.good {L₀ L : Local ep p} (h : Handles L₀ L) : Good L :=
  ⟨h.headers, h.digests, h.queue⟩

/-- An envelope for the bid `b` is among the candidates `cs`. -/
def Covers {n : Nat} (cs : List (Candidate n)) (b : Bid n) : Prop :=
  ∃ P, (.data (.ac (.envelope P)), []) ∈ cs ∧ P.slot = b.slot

/-- **What a duty does**: the state stays good and grows, a sent envelope is one that the builder
may release, a sent bid is recorded as offered, and each bid released by the duty has its envelope
sent or queued. -/
structure Acts (L U : Local ep p) (cs : List (Candidate p.n)) : Prop where
  grows : Grows L U
  good : Good U
  envelope : ∀ c ∈ cs, ∀ P, c.1 = .data (.ac (.envelope P)) → c.2 = [] ∧ EnvOK U P
  bid : ∀ c ∈ cs, ∀ b, c.1 = .data (.ac (.bid b)) → (b, b.digest) ∈ U.offered
  released : ∀ b ∈ U.released, b ∈ L.released ∨ Covers cs b ∨ Covers U.outbox b
  queued : ∀ b, Covers L.outbox b → Covers cs b ∨ Covers U.outbox b

/-- A duty that drains the queue of a handled state. -/
theorem Handles.drain {L U : Local ep p} (h : Handles L U) :
    Acts L {U with outbox := [], forwards := []}
      (U.outbox ++ U.forwards.map forwardCandidate) := by
  have hg : Grows U {U with outbox := [], forwards := []} :=
    ⟨rfl, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
  have fwd : ∀ c ∈ U.forwards.map forwardCandidate, (∀ P, c.1 ≠ .data (.ac (.envelope P))) ∧
      ∀ b, c.1 ≠ .data (.ac (.bid b)) := by
    intro c hc
    obtain ⟨⟨t, m, cs⟩, -, rfl⟩ := List.mem_map.1 hc
    cases m <;> exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  refine ⟨h.grows.trans hg, ⟨h.headers.of_eq rfl rfl, h.digests, fun _ h => (by cases h)⟩,
    fun c hc P hP => ?_, fun c hc b hb => ?_, fun b hb => ?_, fun b ⟨P, hP, hs⟩ =>
      Or.inl ⟨P, List.mem_append_left _ (h.kept hP), hs⟩⟩
  · rcases List.mem_append.1 hc with hc | hc
    · exact ⟨((h.queue c hc).1 P hP).1, ((h.queue c hc).1 P hP).2.mono hg⟩
    · exact absurd hP ((fwd c hc).1 P)
  · rcases List.mem_append.1 hc with hc | hc
    · exact absurd hb ((h.queue c hc).2 b)
    · exact absurd hb ((fwd c hc).2 b)
  · exact (h.released b hb).imp_right fun ⟨P, hP, hs⟩ =>
      Or.inl ⟨P, List.mem_append_left _ hP, hs⟩

/-- A duty that sends neither an envelope nor a bid and keeps the queue. -/
theorem Good.still {L U : Local ep p} (h : Good L) (hh : Headers U) (hk : U.key = L.key)
    (hb : L.node.ac.blocks ⊆ U.node.ac.blocks) (hv : L.node.ac.heads ⊆ U.node.ac.heads)
    (ho : U.offered = L.offered) (hr : U.released = L.released) (hq : U.outbox = L.outbox)
    {cs : List (Candidate p.n)} (hc : ∀ c ∈ cs, (∀ P, c.1 ≠ .data (.ac (.envelope P))) ∧
      ∀ b, c.1 ≠ .data (.ac (.bid b))) : Acts L U cs := by
  have hU := h.handles.keep (new := []) ⟨hk, hb, hv, by rw [ho]⟩ hh ho hr
    (by rw [hq, List.append_nil]) fun _ h => absurd h List.not_mem_nil
  exact ⟨hU.grows, hU.good, fun c hcs P hP => absurd hP ((hc c hcs).1 P),
    fun c hcs b hb => absurd hb ((hc c hcs).2 b), fun b hb => Or.inl (hr ▸ hb),
    fun b hb => Or.inr (hq ▸ hb)⟩

/-- **Every duty of a good state acts well.** -/
theorem Good.act {L : Local ep p} (h : Good L) (d : Duty) :
    Acts L (Family.act L d).1 (Family.act L d).2 := by
  classical
  have hH := h.headers.act d
  have hE := h.headers.eraseState_eq
  have item {c : Candidate p.n} {i cs} (he : c = (.item i, cs)) :
      (∀ P, c.1 ≠ .data (.ac (.envelope P))) ∧ ∀ b, c.1 ≠ .data (.ac (.bid b)) := by
    subst he; exact ⟨fun _ h => (by cases h), fun _ h => by cases h⟩
  cases d with
  | retry => exact (h.handles.retry _).drain
  | receive t =>
    have h0 : Handles L {L with time := t, inbox := []} := h.handles.keep (new := [])
      ⟨rfl, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩ (h.headers.of_eq rfl rfl)
      rfl rfl (List.append_nil _).symm fun _ h => absurd h List.not_mem_nil
    exact Handles.drain (List.foldlRecOn (motive := Handles L) L.inbox _ h0
      fun _ hU x _ => hU.process x.1 x.2)
  | release => exact h.handles.release.drain
  | tick t =>
    obtain ⟨h1, h2, h3⟩ := acCall_grows L.key L.node hE t .tick nofun
    let r := Goldilocks.Node.acCall L.key L.node t .tick
    obtain ⟨new, hq, hn⟩ := publish_queue (L := L) none (r.1, [r.2])
      fun l hl => h3 l (List.mem_singleton.1 hl)
    exact Handles.drain (h.handles.keep (U := publish L none (r.1, [r.2]))
      ⟨rfl, h1, h2, List.Subset.refl _⟩ (hH.of_eq rfl rfl) rfl rfl hq (hn _))
  | propose s =>
    have hb : L.node.ac.blocks ⊆ (Goldilocks.Node.acProposal L.node L.time).1.ac.blocks :=
      fun e he => Kit.blocks_step_mono L.key L.node.ac (Goldilocks.Node.frame L.node) L.time
        .proposal e (by rw [hE]; exact he)
    have hv := step_heads L.key L.node.ac (Goldilocks.Node.frame L.node) L.time .proposal nofun
    revert hH
    simp only [Family.act]
    split
    · exact fun hH => h.still hH rfl hb hv rfl rfl rfl fun _ h => absurd h List.not_mem_nil
    · exact fun hH => h.still hH rfl hb hv rfl rfl rfl fun c hc => item (List.mem_singleton.1 hc)
  | attest =>
    have hb : L.node.ac.blocks ⊆ (Goldilocks.Node.acToFG L.node L.time).1.ac.blocks :=
      fun e he => Kit.blocks_step_mono L.key L.node.ac (Goldilocks.Node.frame L.node) L.time
        .toFG e (by rw [hE]; exact he)
    have hv := step_heads L.key L.node.ac (Goldilocks.Node.frame L.node) L.time .toFG nofun
    revert hH
    simp only [Family.act]
    split
    · exact fun hH => h.still hH rfl (List.Subset.refl _) (List.Subset.refl _) rfl rfl rfl
        fun _ h => absurd h List.not_mem_nil
    split
    · exact fun hH => h.still hH rfl hb hv rfl rfl rfl fun _ h => absurd h List.not_mem_nil
    split
    · exact fun hH => h.still hH rfl hb hv rfl rfl rfl fun _ h => absurd h List.not_mem_nil
    · refine fun hH => h.still hH rfl hb hv rfl rfl rfl fun c hc => ?_
      rw [List.mem_singleton.1 hc]
      exact ⟨fun _ h => (by cases h), fun _ h => by cases h⟩
  | offer s =>
    revert hH
    simp only [Family.act]
    split
    · intro hH
      have hg : Grows L {L with offered :=
          ((⟨s, L.key, L.node.ac.input, ep.bidValue L.key.val⟩ : Bid p.n), L.node.ac.input) ::
            L.offered} :=
        ⟨rfl, List.Subset.refl _, List.Subset.refl _, List.subset_cons_self _ _⟩
      refine ⟨hg, ⟨hH, fun e he => ?_, fun c hc => ⟨fun P hP => ⟨((h.queue c hc).1 P hP).1,
        ((h.queue c hc).1 P hP).2.mono hg⟩, (h.queue c hc).2⟩⟩, fun c hc P hP => ?_,
        fun c hc b hb => ?_, fun b hb => Or.inl hb, fun b hb => Or.inr hb⟩
      · rcases List.mem_cons.1 he with rfl | he
        · rfl
        · exact h.digests e he
      · rw [List.mem_singleton.1 hc] at hP; cases hP
      · rw [List.mem_singleton.1 hc] at hb; cases hb
        exact List.mem_cons_self
    · exact fun hH => h.still hH rfl (List.Subset.refl _) (List.Subset.refl _) rfl rfl rfl
        fun _ h => absurd h List.not_mem_nil

end Consensus.EpbsGoldilocks.LostPayload
end

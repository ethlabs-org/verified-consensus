module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LocalStep
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.NodeEffect
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.MsgAdmit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.TreeFrom
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Laws

public section

/-! # What a builder remembers

* `offered_of_released`: a node remembers each bid that it has sent.
* `reserved_atCut`: a node that releases without waiting for votes has a block reserved for each of
  its bids that a held block takes. -/

namespace Consensus.EpbsGoldilocks

open Family Wire CallLog

variable {ep : EpbsParams}

section Handlers

variable {p : Model.Public} {L U : Local ep p}

private theorem ingest_offered (L : Local ep p) (o : Object p.n) (ds) :
    (Family.ingest L o ds).offered = L.offered :=
  ingest_ind (Q := fun U => U.offered = L.offered) rfl (fun _ _ _ _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl)

private theorem release_offered (L : Local ep p) : (Family.release L).offered = L.offered := by
  unfold Family.release
  dsimp only
  split <;> rfl

private theorem retry_offered (k : Nat) (L : Local ep p) :
    (Family.retry k L).offered = L.offered :=
  retry_ind (Q := fun U => U.offered = L.offered) (fun _ _ _ h => h)
    (fun _ _ _ h => (ingest_offered _ _ _).trans h) (fun _ h => (release_offered _).trans h) k rfl

private theorem process_offered (L : Local ep p) (o : Object p.n) (ds) :
    (Family.process L o ds).offered = L.offered :=
  process_ind (Q := fun U => U.offered = L.offered) (fun _ _ _ h => h) (fun _ _ _ h => h)
    (fun _ _ _ h => (ingest_offered _ _ _).trans h) (fun _ h => (release_offered _).trans h) rfl
    o ds

private theorem recordOwn_offered (L : Local ep p) (o : Object p.n) (ds) :
    (Family.recordOwn L o ds).offered = L.offered :=
  recordOwn_ind (Q := fun U => U.offered = L.offered) (ingest_offered _ _ _)
    (fun _ h => (release_offered _).trans h) fun k _ h => (retry_offered k _).trans h

/-- No queued candidate is a bid. -/
private def NoBid (L : Local ep p) : Prop :=
  ∀ c ∈ L.outbox, ∀ b, c.1 ≠ .data (.ac (.bid b))

private theorem noBid_publish (h : NoBid L) (o : Option (Object p.n))
    {r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L)))}
    (hr : ∀ l, .ac l ∈ r.2 → ∀ em ∈ l.emits, ∀ b, em.msg ≠ .bid b) :
    NoBid (publish L o r) := by
  intro c hc b hb
  rcases List.mem_append.1 hc with hc | hc
  · exact h c hc b hb
  obtain ⟨q, hq, hc⟩ := List.mem_flatMap.1 hc
  cases q with
  | fg _ => cases hc
  | ac l =>
    obtain ⟨em, hem, rfl⟩ := List.mem_map.1 hc
    exact hr l hq em hem b (Body.ac.inj (Model.Msg.data.inj hb))

private theorem call_noBid {sp : Goldilocks.AC.ACParams} (k : Fin sp.n)
    (st : Goldilocks.NodeState (epbsAC sp)) (t : Time) (c : (epbsAC sp).Call) :
    ∀ l, .ac l ∈ [(Goldilocks.Node.acCall k st t c).2] → ∀ em ∈ l.emits, ∀ b,
      em.msg ≠ .bid b := by
  intro l hl em hem b hb
  obtain rfl := Goldilocks.Cut.ac.inj (List.mem_singleton.1 hl)
  rcases AC.step_emits_self _ k st.ac (Goldilocks.Node.frame st) t c em hem with
    ⟨a, ha, -⟩ | ⟨a, ha, -⟩ <;> rw [hb] at ha <;> cases ha

private theorem noBid_inv : LocalInv (ep := ep) (p := p) AnyObj NoBid where
  pending _ _ _ := trivial
  step {L _ _} s h := by
    cases s with
    | message o m => exact noBid_publish h o (call_noBid _ _ _ _)
    | block o ds B d =>
      refine noBid_publish (L := declared L d) h _ fun l hl => ?_
      unfold Goldilocks.Node.onBlock at hl
      split at hl
      · cases hl
      split at hl
      · cases List.mem_singleton.1 hl
      rcases List.mem_cons.1 hl with hl | hl
      · cases hl
      exact call_noBid _ _ _ _ l hl
    | envelope e =>
      intro c hc b hb
      rcases List.mem_append.1 hc with hc | hc
      · exact h c hc b hb
      · rw [List.mem_singleton.1 hc] at hb; cases hb
    | _ => exact h

/-- **A duty keeps what is offered, and notes each bid that it sends.** -/
private theorem act_offered (h : NoBid L) (d : Duty) : NoBid (act L d).1 ∧
    L.offered ⊆ (act L d).1.offered ∧
    ∀ c ∈ (act L d).2, ∀ b, c.1 = .data (.ac (.bid b)) → ∃ x, (b, x) ∈ (act L d).1.offered := by
  classical
  have dr {U : Local ep p} (hU : NoBid U) (ho : U.offered = L.offered)
      (he : act L d = ({U with outbox := [], forwards := []},
        U.outbox ++ U.forwards.map forwardCandidate)) : NoBid (act L d).1 ∧
      L.offered ⊆ (act L d).1.offered ∧
      ∀ c ∈ (act L d).2, ∀ b, c.1 = .data (.ac (.bid b)) →
        ∃ x, (b, x) ∈ (act L d).1.offered := by
    rw [he]
    refine ⟨fun _ h => absurd h List.not_mem_nil, ho ▸ List.Subset.refl _, fun c hc b hb => ?_⟩
    exfalso
    rcases List.mem_append.1 hc with hc | hc
    · exact hU c hc b hb
    · obtain ⟨⟨t, m, cs⟩, -, rfl⟩ := List.mem_map.1 hc
      cases m <;> cases hb
  cases d with
  | retry => exact dr (noBid_inv.retry _ h) (retry_offered _ _) rfl
  | release => exact dr (noBid_inv.release h) (release_offered _) rfl
  | receive t =>
    refine dr (noBid_inv.receive (L := {L with time := t, inbox := []}) (inbox := L.inbox) h
      fun _ _ _ _ => trivial) ?_ rfl
    exact List.foldlRecOn (motive := fun U : Local ep p => U.offered = L.offered) L.inbox
      (fun u (e : Object p.n × List (Item p.n × Nat)) => Family.process u e.1 e.2)
      (b := {L with time := t, inbox := []}) rfl fun _ hU e _ => (process_offered _ _ _).trans hU
  | tick t =>
    let U := publish L none ((Goldilocks.Node.acCall L.key L.node t .tick).1,
      [(Goldilocks.Node.acCall L.key L.node t .tick).2])
    have hU : NoBid U := noBid_publish h none (call_noBid (sp := params L) L.key L.node t .tick)
    exact dr (U := U) hU rfl rfl
  | offer s =>
    simp only [act]
    split
    · refine ⟨h, List.subset_cons_self _ _, fun c hc b hb => ?_⟩
      rw [List.mem_singleton.1 hc] at hb
      cases hb
      exact ⟨_, List.mem_cons_self⟩
    · exact ⟨h, List.Subset.refl _, fun _ h => absurd h List.not_mem_nil⟩
  | propose s =>
    simp only [act]
    split
    · exact ⟨h, List.Subset.refl _, fun _ h => absurd h List.not_mem_nil⟩
    · exact ⟨h, List.Subset.refl _, fun c hc b hb => by
        rw [List.mem_singleton.1 hc] at hb; cases hb⟩
  | attest =>
    simp only [act]
    split
    · exact ⟨h, List.Subset.refl _, fun _ h => absurd h List.not_mem_nil⟩
    split
    · exact ⟨h, List.Subset.refl _, fun _ h => absurd h List.not_mem_nil⟩
    split
    · exact ⟨h, List.Subset.refl _, fun _ h => absurd h List.not_mem_nil⟩
    · exact ⟨h, List.Subset.refl _, fun c hc b hb => by
        rw [List.mem_singleton.1 hc] at hb; cases hb⟩

end Handlers

section Reservations

variable {p : Model.Public} {L U : Local ep p}

/-- Every reservation is for the bid of a held block, and a node that does not wait has one for
each held block that takes its bid. -/
private def Reserved (L : Local ep p) : Prop :=
  Headers L ∧
  (∀ b root, L.reservations.lookup b = some root → ∃ e ∈ L.node.ac.blocks,
    e.1.root = root ∧ e.1.acPayload.bid = b ∧ e.1.parent.isSome) ∧
  (ep.eager L.key.val = true → ∀ e ∈ L.node.ac.blocks, e.1.parent.isSome →
    e.1.acPayload.bid.builder = L.key → (L.reservations.lookup e.1.acPayload.bid).isSome)

private theorem Reserved.same (h : Reserved L) (hk : U.key = L.key)
    (hr : U.reservations = L.reservations) (hb : U.node.ac.blocks = L.node.ac.blocks)
    (hh : Headers U) : Reserved U := by
  refine ⟨hh, ?_, ?_⟩
  · rw [hr, hb]; exact h.2.1
  · rw [hr, hb, hk]; exact h.2.2

private theorem call_blocks (h : Headers L) (nd : Goldilocks.NodeState (epbsAC (params L)))
    (hn : nd.ac.blocks = L.node.ac.blocks) (t : Time)
    (c : (epbsAC (params L)).Call) (hc : ∀ B, c ≠ .block B) :
    (Goldilocks.Node.acCall L.key nd t c).1.ac.blocks = L.node.ac.blocks := by
  refine (AC.step_blocks (params L) L.key nd.ac (Goldilocks.Node.frame nd) t c hc).trans ?_
  have := congrArg State.blocks h.eraseState_eq
  simp only [eraseState] at this ⊢
  rw [hn]; exact this

open Classical in
/-- A new block is refused and nothing is stored, or it is stored and logged. -/
private theorem block_log (h : Headers L) {nd : Goldilocks.NodeState (epbsAC (params L))}
    (hn : nd.ac.blocks = L.node.ac.blocks) (hf : nd.fg = L.node.fg) {B : Beacon p.n}
    (hB : L.node.fg.blocks B.root = none) {t : Time} :
    let U := (Goldilocks.Node.onBlock L.key nd t B).1
    (U.fg.blocks B.root = none ∧ U.ac.blocks = L.node.ac.blocks) ∨
      (U.fg.blocks B.root = some B ∧ U.ac.blocks = (eraseBlock B, t) :: L.node.ac.blocks) := by
  intro U
  have he : (eraseState nd.ac).blocks = L.node.ac.blocks := by
    have := congrArg State.blocks h.eraseState_eq
    simp only [eraseState] at this ⊢
    rw [hn]; exact this
  change (((Goldilocks.Node.onBlock L.key nd t B).1.fg.blocks B.root = none) ∧ _) ∨ _
  unfold U Goldilocks.Node.onBlock
  split
  · exact .inl ⟨hf ▸ hB, hn⟩
  split
  · exact .inl ⟨hf ▸ hB, hn⟩
  rename_i fg hfg
  refine .inr ⟨?_, ?_⟩
  · change fg.blocks B.root = _
    rw [(store_onBlock_blocks hfg).2]
    exact Function.update_self ..
  · refine (AC.step_block_blocks (params L) L.key _ _ t B ?_).trans
      (congrArg (List.cons (eraseBlock B, t)) he)
    rintro ⟨C, u, hm, hr⟩
    rw [show (eraseState nd.ac).blocks = _ from he] at hm
    obtain ⟨-, -, D, hD, -⟩ := (headers_iff L).1 h _ hm
    rw [show C.root = B.root from hr, hB] at hD
    cases hD

open Classical in
private theorem Reserved.push (h : Reserved L) (hk : U.key = L.key) (hh : Headers U)
    {B : Beacon p.n} {t : Time} (hb : U.node.ac.blocks = (eraseBlock B, t) :: L.node.ac.blocks)
    (hp : B.parent.isSome) (h1 : ep.eager L.key.val = true ∧ B.acPayload.bid.builder = L.key ∧
      (L.reservations.lookup B.acPayload.bid).isNone →
        U.reservations = L.reservations ++ [(B.acPayload.bid, B.root)])
    (h2 : ¬ (ep.eager L.key.val = true ∧ B.acPayload.bid.builder = L.key ∧
      (L.reservations.lookup B.acPayload.bid).isNone) → U.reservations = L.reservations) :
    Reserved U := by
  have hr : U.reservations = if ep.eager L.key.val = true ∧ B.acPayload.bid.builder = L.key ∧
      (L.reservations.lookup B.acPayload.bid).isNone then
        L.reservations ++ [(B.acPayload.bid, B.root)] else L.reservations := by
    split
    · exact h1 ‹_›
    · exact h2 ‹_›
  have old : ∀ b root, L.reservations.lookup b = some root → ∃ e ∈ U.node.ac.blocks,
      e.1.root = root ∧ e.1.acPayload.bid = b ∧ e.1.parent.isSome := fun b root hl =>
    let ⟨e, hm, h1⟩ := h.2.1 b root hl
    ⟨e, hb ▸ List.mem_cons_of_mem _ hm, h1⟩
  refine ⟨hh, fun b root hl => ?_, fun he e hm hpe hke => ?_⟩
  · rw [hr] at hl
    split at hl
    · rw [List.lookup_append] at hl
      cases h0 : L.reservations.lookup b with
      | some x =>
        rw [h0] at hl
        exact old b root (h0.trans hl)
      | none =>
        rw [h0, Option.none_or, List.lookup_cons] at hl
        split at hl
        · rename_i hbb
          have hbb := eq_of_beq hbb
          cases hl
          exact ⟨_, hb ▸ List.mem_cons_self, rfl, hbb.symm, hp⟩
        · cases hl
    · exact old b root hl
  · rw [hk] at he hke
    rw [hr]
    have keep (b : Bid p.n) (hs : (L.reservations.lookup b).isSome) :
        ((if ep.eager L.key.val = true ∧ B.acPayload.bid.builder = L.key ∧
          (L.reservations.lookup B.acPayload.bid).isNone then
            L.reservations ++ [(B.acPayload.bid, B.root)] else
              L.reservations).lookup b).isSome := by
      split
      · rw [List.lookup_append]
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
        rw [hx]; rfl
      · exact hs
    rw [hb] at hm
    rcases List.mem_cons.1 hm with rfl | hm
    · by_cases h0 : (L.reservations.lookup B.acPayload.bid).isSome
      · exact keep _ h0
      have h1 : L.reservations.lookup B.acPayload.bid = none :=
        Option.not_isSome_iff_eq_none.1 h0
      change (List.lookup B.acPayload.bid _).isSome
      rw [ite_eq_left ⟨he, hke, by rw [h1]; rfl⟩, List.lookup_append, h1, Option.none_or]
      simp
    · exact keep _ (h.2.2 he e hm hpe hke)

private theorem Reserved.ingest (h : Reserved L) (o : Object p.n) (ds) :
    Reserved (Family.ingest L o ds) := by
  classical
  have hI := h.1.ingest o ds
  revert hI
  unfold Family.ingest
  dsimp only
  split
  · exact fun _ => h
  split
  · exact fun _ => h
  split
  · exact fun _ => h
  split
  · exact fun hI => h.same rfl rfl rfl hI
  split
  · split
    · exact fun hI => h.same rfl rfl (call_blocks (L := L) h.1 L.node rfl L.time _ nofun) hI
    · exact fun hI => h.same rfl rfl rfl hI
  · split
    · exact fun hI => h.same rfl rfl rfl hI
    · exact fun hI => h.same rfl rfl rfl hI
  · exact fun hI => h.same rfl rfl rfl hI
  split
  swap
  · exact fun hI => h.same rfl rfl rfl hI
  rename_i i _ _ _ k s dg _ _
  split
  swap
  · exact fun hI => h.same rfl rfl rfl hI
  rename_i hc
  have hB : L.node.fg.blocks (i.beacon ep.genesisRoot dg k).root = none :=
    Option.isNone_iff_eq_none.1 hc.1
  have log := block_log (L := L) h.1 (nd := {L.node with ac := {L.node.ac with
    declarations := Function.update L.node.ac.declarations (i.beacon ep.genesisRoot dg k).root
      ⟨i.header.heads.held.filter fun v => v.slot + 1 = s, i.header.heads.support ∩
        i.header.heads.held.filter fun v => v.slot + 1 = s⟩}}) rfl rfl hB (t := L.time)
  dsimp only at log
  split
  · rename_i hU
    intro hI
    rcases log with ⟨h0, -⟩ | ⟨-, hb⟩
    · exact absurd (hU.symm.trans h0) (by simp)
    exact h.push rfl hI hb rfl (fun c => ite_eq_left c) fun c => ite_eq_right c
  · rename_i hU
    intro hI
    rcases log with ⟨-, hb⟩ | ⟨h0, -⟩
    · exact h.same rfl rfl hb hI
    · exact absurd h0 hU

private theorem Reserved.release (h : Reserved L) : Reserved (Family.release L) := by
  have hI := h.1.release
  revert hI
  unfold Family.release
  dsimp only
  split <;> exact fun hI => h.same rfl rfl rfl hI

private theorem Reserved.retry (h : Reserved L) (k : Nat) : Reserved (Family.retry k L) :=
  retry_ind (Q := Reserved) (fun _ _ _ h => h.same rfl rfl rfl (h.1.of_eq rfl rfl))
    (fun _ _ _ h => h.ingest _ _) (fun _ h => h.release) k h

private theorem Reserved.process (h : Reserved L) (o : Object p.n) (ds) :
    Reserved (Family.process L o ds) :=
  process_ind (Q := Reserved) (fun _ _ _ h => h.same rfl rfl rfl (h.1.of_eq rfl rfl))
    (fun _ _ _ h => h.same rfl rfl rfl (h.1.of_eq rfl rfl)) (fun _ _ _ h => h.ingest _ _)
    (fun _ h => h.release) h o ds

private theorem Reserved.recordOwn (h : Reserved L) (o : Object p.n) (ds) :
    Reserved (Family.recordOwn L o ds) :=
  recordOwn_ind (Q := Reserved) ((h.same (U := noteProposals L [o] ds) rfl rfl rfl
    (h.1.of_eq rfl rfl)).ingest o ds) (fun _ h => h.release) fun k _ h => h.retry k

private theorem Reserved.act (h : Reserved L) (d : Duty) : Reserved (Family.act L d).1 := by
  classical
  have hI := h.1.act d
  have dr {U : Local ep p} (hU : Reserved U) :
      Reserved ({U with outbox := [], forwards := []} : Local ep p) :=
    hU.same rfl rfl rfl (hU.1.of_eq rfl rfl)
  cases d with
  | retry => exact dr (h.retry _)
  | release => exact dr h.release
  | receive t =>
    exact dr (List.foldlRecOn (motive := Reserved) L.inbox
      (fun u (e : Object p.n × List (Item p.n × Nat)) => Family.process u e.1 e.2)
      (b := {L with time := t, inbox := []}) (h.same rfl rfl rfl (h.1.of_eq rfl rfl))
      fun _ hU e _ => hU.process e.1 e.2)
  | tick t =>
    exact h.same (U := (Family.act L (.tick t)).1) rfl rfl
      (call_blocks h.1 L.node rfl t .tick nofun) hI
  | offer s =>
    revert hI; simp only [Family.act]
    split <;> exact fun hI => h.same rfl rfl rfl hI
  | propose s =>
    have hb := call_blocks h.1 L.node rfl L.time .proposal nofun
    revert hI; simp only [Family.act]
    split <;> exact fun hI => h.same rfl rfl hb hI
  | attest =>
    have hb := call_blocks h.1 L.node rfl L.time .toFG nofun
    revert hI; simp only [Family.act]
    split
    · exact fun hI => h
    split
    · exact fun hI => h.same rfl rfl hb hI
    split <;> exact fun hI => h.same rfl rfl hb hI

end Reservations

section Run

variable {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

omit [DecidableEq V] in
private theorem offered_event {E : Env V} {ρ : Model.Run (epbsFamily ep) E} (y : V)
    (nd₀ : EngineNode ep E) (Old : List (Bid (Model.pubOf E).n × Nat)) :
    EventInd ρ y (fun _ => True) nd₀ fun nd R _ cs => NoBid nd.st ∧ Old ⊆ nd.st.offered ∧
      ∀ o ∈ R ++ cs, ∀ b, Model.Obj.msg o = .data (.ac (.bid b)) →
        ∃ x, (b, x) ∈ nd.st.offered where
  record nd R ℓ c cs d h := by
    dsimp only
    erw [recordOwnLog_state]
    have e : (Family.recordOwn nd.st c (Model.digests (P := Model.protoOf (epbsFamily ep) E)
      ρ.hash c)).offered = nd.st.offered := recordOwn_offered _ _ _
    refine ⟨noBid_inv.recordAny h.1, fun x hx => e ▸ h.2.1 hx, fun o ho b hb => ?_⟩
    rw [List.append_assoc, List.singleton_append] at ho
    exact (h.2.2 o ho b hb).imp fun _ hx => e ▸ hx
  skip nd R ℓ c cs _ h := ⟨h.1, h.2.1, fun o ho => h.2.2 o ((List.mem_append.1 ho).elim
    (List.mem_append_left _) fun ho => List.mem_append_right _ (List.mem_cons_of_mem _ ho))⟩
  act nd R ℓ d hd h := by
    dsimp only
    erw [actLog_state]
    obtain ⟨h1, h2, h3⟩ := act_offered h.1 d
    refine ⟨h1, List.Subset.trans h.2.1 h2, fun o ho b hb => ?_⟩
    rcases List.mem_append.1 ho with ho | ho
    · obtain ⟨x, hx⟩ := h.2.2 o (List.mem_append_left _ ho) b hb
      exact ⟨x, h2 hx⟩
    · obtain ⟨r, m, cs', hmem, -, -, rfl⟩ := ρ.mem_signedCandidate.1 ho
      obtain ⟨⟨m', cs''⟩, hc, hw⟩ := List.mem_map.1 hmem
      change m = _ at hb
      subst hb
      cases hw
      exact h3 _ hc b rfl
  gossip nd R ℓ t h := by
    refine ⟨h.1, h.2.1, fun o ho b hb => ?_⟩
    rcases List.mem_append.1 ho with ho | ho
    · exact h.2.2 o (List.mem_append_left _ ho) b hb
    obtain ⟨mc, hmc, rfl⟩ := Model.mem_gossipCandidates.1 ho
    have hmc : mc ∈ (if nd.st.relay.isEmpty = true then [] else
        [((.data .forwarded, nd.st.relay) : Candidate (Model.pubOf E).n)]) := hmc
    by_cases he : nd.st.relay.isEmpty = true
    · rw [ite_eq_left he] at hmc; cases hmc
    · rw [ite_eq_right he] at hmc
      cases List.mem_singleton.1 hmc
      cases hb

private theorem offered_next (hv : (epbsSystem ep V).Valid r) (y : V) (i : Nat) :
    (Reads.atCut r y i).offered ⊆ (Reads.atCut r y (i + 1)).offered ∧
      ((∃ t, r.2.SendsAt y i t) → ∀ o ∈ r.2.releasesAt i, ∀ b,
        Model.Obj.msg o = .data (.ac (.bid b)) →
          ∃ x, (b, x) ∈ (Reads.atCut r y (i + 1)).offered) := by
  have hv : r.2.ExecutionValid := hv
  have h0 : NoBid (Reads.atCut r y i) := fun c hc => by
    rw [outbox_nil_atCut r hv y i] at hc; cases hc
  have step : ∃ R, ((Reads.atCut r y i).offered ⊆ (Reads.atCut r y (i + 1)).offered ∧ ∀ o ∈ R, ∀ b,
      Model.Obj.msg o = .data (.ac (.bid b)) → ∃ x, (b, x) ∈ (Reads.atCut r y (i + 1)).offered) ∧
      ∀ t, r.2.SendsAt y i t → r.2.releasesAt i = R := by
    refine next_cut_released (r := r) (y := y) (k := i)
      (I := fun U R _ => (Reads.atCut r y i).offered ⊆ U.offered ∧ ∀ o ∈ R, ∀ b,
        Model.Obj.msg o = .data (.ac (.bid b)) → ∃ x, (b, x) ∈ U.offered)
      ⟨List.Subset.refl _, fun _ h => by cases h⟩ (fun t he => ?_) (fun o t he => ?_) fun t he =>
        ⟨List.Subset.refl _, fun _ h => by cases h⟩
    · obtain ⟨-, h2, h3⟩ := (offered_event (ρ := r.2) y _ (Reads.atCut r y i).offered).tick
        (hv.tick_awake y t (List.mem_of_getElem? he)) (fun _ _ => trivial)
        ⟨h0, List.Subset.refl _, fun _ h => by cases h⟩
      exact ⟨h2, fun o ho => h3 o (List.mem_append_left _ ho)⟩
    · obtain ⟨-, h2, h3⟩ := (offered_event (ρ := r.2) y _ (Reads.atCut r y i).offered).deliver
        (o := o) (t := t) (fun _ _ => trivial) ⟨h0, List.Subset.refl _, fun _ h => by cases h⟩
      exact ⟨h2, fun o ho => h3 o (List.mem_append_left _ ho)⟩
  obtain ⟨R, ⟨h1, h2⟩, hR⟩ := step
  exact ⟨h1, fun ⟨t, ht⟩ o ho => h2 o (hR t ht ▸ ho)⟩

/-- **A node remembers each bid that it has sent.** -/
theorem offered_of_released (hv : (epbsSystem ep V).Valid r) {y : V} {j n : Nat} {t : Time}
    (hs : r.2.SendsAt y j t) {o : Object (Fintype.card V)} (ho : o ∈ r.2.releasesAt j)
    {b : Bid (Fintype.card V)} (hm : o.msg = .data (.ac (.bid b))) (hn : j < n) :
    ((Reads.atCut r y n).offered.lookup b).isSome := by
  obtain ⟨x, hx⟩ : ∃ x, (b, x) ∈ (Reads.atCut r y n).offered := by
    induction n, hn using Nat.le_induction with
    | base => exact (offered_next hv y j).2 ⟨t, hs⟩ o ho b hm
    | succ n _ ih => exact ih.imp fun _ hx => (offered_next hv y n).1 hx
  rw [List.lookup_isSome_iff]
  exact ⟨_, hx, beq_self_eq_true _⟩

omit [DecidableEq V] in
private theorem reserved_event {E : Env V} {ρ : Model.Run (epbsFamily ep) E} (y : V)
    (nd₀ : EngineNode ep E) :
    EventInd ρ y (fun _ => True) nd₀ fun nd _ _ _ => Reserved nd.st where
  record nd R ℓ c cs d h := by
    dsimp only
    erw [recordOwnLog_state]
    exact h.recordOwn _ _
  skip _ _ _ _ _ _ h := h
  act nd R ℓ d _ h := by
    dsimp only
    erw [actLog_state]
    exact h.act d
  gossip _ _ _ _ h := h

/-- **A node that does not wait for votes has a held block reserved for each of its bids that a held
block takes**, at every cut. -/
theorem reserved_atCut (hv : (epbsSystem ep V).Valid r) (y : V) (i : Nat)
    (hw : ep.eager (Reads.atCut r y i).key.val = true)
    {e : Beacon (Fintype.card V) × Time} (he : e ∈ (Reads.atCut r y i).node.ac.blocks)
    (hp : e.1.parent.isSome) (hk : e.1.acPayload.bid.builder = (Reads.atCut r y i).key) :
    ∃ e' ∈ (Reads.atCut r y i).node.ac.blocks,
      (Reads.atCut r y i).reservations.lookup e.1.acPayload.bid = some e'.1.root ∧
        e'.1.acPayload.bid = e.1.acPayload.bid ∧ e'.1.parent.isSome := by
  have hv' : r.2.ExecutionValid := hv
  have key : ∀ i, Reserved (Reads.atCut r y i) := by
    intro i
    induction i with
    | zero =>
      refine ⟨headers_atCut r y 0, fun _ _ h => (by cases h), fun _ e he hp => ?_⟩
      cases List.mem_singleton.1 he
      cases hp
    | succ i ih =>
      refine next_cut_cases (r := r) (y := y) (k := i) (I := fun U _ => Reserved U) ih
        (fun t he => ?_) (fun o t _ => ?_) fun t _ => ?_
      · exact (reserved_event (ρ := r.2) y _).tick (hv'.tick_awake y t (List.mem_of_getElem? he))
          (fun _ _ => trivial) (ih.same rfl rfl rfl (ih.1.of_eq rfl rfl))
      · exact (reserved_event (ρ := r.2) y _).deliver (o := o) (t := t) (fun _ _ => trivial)
          (ih.same rfl rfl rfl (ih.1.of_eq rfl rfl))
      · have hb : (restartLog r.2 (r.2.stateBefore i y) y t).1.st.node.ac.blocks =
            (Reads.atCut r y i).node.ac.blocks :=
          show (eraseState (Reads.atCut r y i).node.ac).blocks = _ from
            congrArg State.blocks ih.1.eraseState_eq
        exact ih.same rfl rfl hb (ih.1.of_eq hb rfl)
  obtain ⟨root, hroot⟩ := Option.isSome_iff_exists.1 ((key i).2.2 hw e he hp hk)
  obtain ⟨e', he', rfl, h2, h3⟩ := (key i).2.1 _ _ hroot
  exact ⟨e', he', hroot, h2, h3⟩

end Run

end Consensus.EpbsGoldilocks

end

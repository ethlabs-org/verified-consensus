module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LocalStep
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledStep
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.TreeFrom
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.IngestInd
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeenKnown
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Laws

public section

/-! # A node that marks its own block as released holds the envelope

The builder release of a node notes a bid as released and queues the envelope in one step. A queued
envelope is signed and sent by the duty that drains the queue, in the same event. So at every cut,
a node holds the envelope for each of its bids that it has noted (`paid_atCut`). -/

namespace Consensus.EpbsGoldilocks

open Family Wire CallLog

variable {ep : EpbsParams}

/-- The envelope that the builder of the block `C` releases. -/
abbrev paidEnvelope {n : Nat} (C : Beacon n) : Envelope n :=
  ⟨C.acPayload.bid.builder, C.slot, C.root, C.acPayload.bid.digest⟩

section Handlers

variable {p : Model.Public}

/-- The queue entry of an envelope. -/
private abbrev cand (P : Envelope p.n) : Candidate p.n := (.data (.ac (.envelope P)), [])

/-- **Every noted bid is paid**: it is the node's own bid, in a held block, whose envelope is queued
or satisfies `Old`. What the node has offered, it knows. -/
private def Paid (k : Fin p.n) (Old : Envelope p.n → Prop) (L : Local ep p) : Prop :=
  L.key = k ∧ (Headers L ∧ ∀ e ∈ L.offered, e.2 = e.1.digest) ∧
    ∀ b ∈ L.released, ∃ e ∈ L.node.ac.blocks,
      e.1.acPayload.bid = b ∧ e.1.parent.isSome ∧
        e.1.acPayload.bid.builder = k ∧
          (cand (paidEnvelope e.1) ∈ L.outbox ∨ Old (paidEnvelope e.1))

private theorem erase_of_headers {L : Local ep p} (h : Headers L) :
    ∀ e ∈ L.node.ac.blocks, eraseBlock e.1 = e.1 := by
  intro e he
  obtain ⟨-, -, D, -, hD⟩ := (headers_iff L).mp h e he
  exact hD ▸ eraseBlock_idem D

private theorem step_keeps {sp : Goldilocks.AC.ACParams} (k : Fin sp.n) {A : State sp.n}
    (Ψ : Frame sp.n) (t : Time) (c : (epbsAC sp).Call) {e : Beacon sp.n × Time}
    (he : e ∈ A.blocks) (hE : eraseBlock e.1 = e.1) :
    e ∈ ((epbsAC sp).step k A Ψ t c).1.blocks := by
  classical
  have h : e ∈ (eraseState A).blocks := List.mem_map.mpr ⟨e, he, Prod.ext hE rfl⟩
  by_cases hc : ∃ B, c = .block B
  · obtain ⟨B, rfl⟩ := hc
    by_cases hB : ∃ C u, (C, u) ∈ (eraseState A).blocks ∧ C.root = B.root
    · have : ((epbsAC sp).step k A Ψ t (.block B)).1.blocks = (eraseState A).blocks := by
        refine (AC.tryHead_blocks ..).trans ((AC.optimistic_blocks ..).trans ?_)
        rw [ite_eq_left (show ∃ C u, (C, u) ∈ (eraseState A).blocks ∧
          C.root = (eraseBlock B).root from hB)]
      exact this ▸ h
    · rw [AC.step_block_blocks _ _ _ _ _ _ hB]
      exact List.mem_cons_of_mem _ h
  · rw [AC.step_blocks _ _ _ _ _ _ fun B h => hc ⟨B, h⟩]
    exact h

private theorem onBlock_keeps (L : Local ep p) (B : Beacon p.n) {e : Beacon p.n × Time}
    (he : e ∈ L.node.ac.blocks) (hE : eraseBlock e.1 = e.1) :
    e ∈ (Goldilocks.Node.onBlock L.key L.node L.time B).1.ac.blocks := by
  rcases Compat.onBlock_ac L.key L.node L.time B with h | ⟨fg', h⟩
  · rw [h]; exact he
  · rw [h]; exact step_keeps (sp := params L) L.key _ L.time (.block B) he hE

/-- Handling keeps a held block, a queued message, the key. -/
private theorem keep_inv {e : Beacon p.n × Time} (hE : eraseBlock e.1 = e.1) :
    DutyInv (ep := ep) (p := p) AnyObj fun L => e ∈ L.node.ac.blocks where
  pending _ _ _ := trivial
  step {L _ _} s h := by
    cases s with
    | message o m =>
      exact step_keeps (sp := params L) L.key (Goldilocks.Node.frame L.node) L.time
        (.message m) h hE
    | block o ds B d =>
      exact onBlock_keeps (declared L d) B h hE
    | _ => exact h
  own {L _ _ _} s h := by
    cases s with
    | tick t => exact step_keeps (sp := params L) L.key (Goldilocks.Node.frame L.node) t .tick h hE
    | proposal =>
      exact step_keeps (sp := params L) L.key (Goldilocks.Node.frame L.node) L.time
        .proposal h hE
    | toFG =>
      exact step_keeps (sp := params L) L.key (Goldilocks.Node.frame L.node) L.time .toFG h hE
    | _ => exact h

private theorem queue_inv (c : Candidate p.n) :
    LocalInv (ep := ep) (p := p) AnyObj fun L => c ∈ L.outbox where
  pending _ _ _ := trivial
  step s h := by
    cases s with
    | message => exact List.mem_append_left _ h
    | block => exact List.mem_append_left _ h
    | envelope => exact List.mem_append_left _ h
    | _ => exact h

private theorem ingest_released (L : Local ep p) (o : Object p.n) (ds) :
    (Family.ingest L o ds).released = L.released :=
  ingest_ind (Q := fun U => U.released = L.released) rfl (fun _ _ _ _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl)

private theorem ingest_offered (L : Local ep p) (o : Object p.n) (ds) :
    (Family.ingest L o ds).offered = L.offered :=
  ingest_ind (Q := fun U => U.offered = L.offered) rfl (fun _ _ _ _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl)

variable {k : Fin p.n} {Old : Envelope p.n → Prop} {L U : Local ep p}

private theorem Paid.grow (h : Paid k Old L) (hk : U.key = L.key) (hh : Headers U)
    (hd : ∀ e ∈ U.offered, e.2 = e.1.digest) (hr : U.released = L.released)
    (hb : ∀ e ∈ L.node.ac.blocks, eraseBlock e.1 = e.1 → e ∈ U.node.ac.blocks)
    (ho : ∀ c ∈ L.outbox, c ∈ U.outbox) : Paid k Old U := by
  refine ⟨hk.trans h.1, ⟨hh, hd⟩, fun b hb' => ?_⟩
  obtain ⟨e, he, h1, h2, h3, h4⟩ := h.2.2 b (hr ▸ hb')
  exact ⟨e, hb e he (erase_of_headers h.2.1.1 e he), h1, h2, h3, h4.imp_left (ho _)⟩

private theorem Paid.same (h : Paid k Old L) (hk : U.key = L.key) (hr : U.released = L.released)
    (hb : U.node.ac.blocks = L.node.ac.blocks) (hf : U.node.fg = L.node.fg)
    (ho : U.outbox = L.outbox) (hd : U.offered = L.offered) : Paid k Old U :=
  h.grow hk (h.2.1.1.of_eq hb hf) (hd ▸ h.2.1.2) hr (fun _ he _ => hb ▸ he) fun _ hc => ho ▸ hc

/-- Wire ingestion does not change the key. -/
private theorem ingest_key (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    (ingest L o ds).key = L.key :=
  ingest_ind (Q := fun U => U.key = L.key) rfl (fun _ _ _ _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl) fun _ _ _ _ _ _ _ => rfl

private theorem Paid.ingest (h : Paid k Old L) (o : Object p.n) (ds) :
    Paid k Old (Family.ingest L o ds) :=
  h.grow (ingest_key L o ds) (h.2.1.1.ingest o ds)
    (ingest_offered L o ds ▸ h.2.1.2) (ingest_released L o ds)
    (fun _ he hE => (keep_inv hE).ingest he trivial) (fun c hc => (queue_inv c).ingest hc trivial)

private theorem Paid.release (h : Paid k Old L) : Paid k Old (Family.release L) := by
  classical
  have hh := h.2.1.1.release
  revert hh
  unfold Family.release
  dsimp only
  split
  · exact fun hh => ⟨h.1, ⟨hh, h.2.1.2⟩, h.2.2⟩
  · rename_i B hB
    intro hh
    refine ⟨h.1, ⟨hh, h.2.1.2⟩, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · split at hB
      · cases hB
      obtain ⟨hm, hp⟩ := List.mem_filter.mp (List.mem_of_find?_eq_some hB)
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
      simp only [Bool.and_eq_true] at hp
      have hk : e.1.acPayload.bid.builder = L.key := eq_of_beq (α := Fin p.n) hp.1.1
      have hs : e.1.slot = (params L).slot L.time := eq_of_beq hp.1.2
      refine ⟨e, he, rfl, hp.2, hk.trans h.1, Or.inl (List.mem_append_right _ ?_)⟩
      refine List.mem_singleton.mpr ?_
      have hdata : (if e.1.proposer = L.key then e.1.acPayload.bid.digest else
          (L.offered.lookup e.1.acPayload.bid).getD e.1.acPayload.bid.digest) =
            e.1.acPayload.bid.digest := by
        split
        · rfl
        cases hl : L.offered.lookup e.1.acPayload.bid with
        | none => rfl
        | some d =>
          obtain ⟨l₁, l₂, hle, -⟩ := List.lookup_eq_some_iff.1 hl
          exact h.2.1.2 _ (hle ▸ List.mem_append_right _ List.mem_cons_self)
      exact congrArg cand ((Envelope.mk.injEq ..).mpr
        ⟨hk, hs, rfl, hdata.symm.trans (by congr)⟩)
    · obtain ⟨e, he, h1, h2, h3, h4⟩ := h.2.2 b hb
      exact ⟨e, he, h1, h2, h3, h4.imp_left (List.mem_append_left _)⟩

private theorem Paid.retry (j : Nat) (h : Paid k Old L) : Paid k Old (Family.retry j L) := by
  classical
  induction j generalizing L with
  | zero => exact h
  | succ j ih =>
    unfold Family.retry
    split
    · exact h
    · rename_i e _
      exact ih (((h.same (U := {L with pending := L.pending.erase e}) rfl rfl rfl rfl
        rfl rfl).ingest _ _).release)

private theorem Paid.process (h : Paid k Old L) (o : Object p.n) (ds) :
    Paid k Old (Family.process L o ds) := by
  unfold Family.process
  have hn : Paid k Old (noteProposals L o.parts ds) := h.same rfl rfl rfl rfl rfl rfl
  exact List.foldlRecOn (motive := Paid k Old) _ _ hn fun _ hU x _ =>
    ((hU.ingest x ds).release).retry _

private theorem Paid.recordOwn (h : Paid k Old L) (o : Object p.n) (ds) :
    Paid k Old (Family.recordOwn L o ds) :=
  recordOwn_ind
    ((h.same (U := noteProposals L [o] ds) rfl rfl rfl rfl rfl rfl).ingest o ds)
    (fun _ h => h.release)
    (fun j _ h => h.retry j)

private theorem Paid.drain (h : Paid k Old L) :
    Paid k (fun P => Old P ∨ cand P ∈ L.outbox) {L with outbox := [], forwards := []} :=
  ⟨h.1, ⟨h.2.1.1.of_eq rfl rfl, h.2.1.2⟩, fun b hb => by
    obtain ⟨e, he, h1, h2, h3, h4⟩ := h.2.2 b hb
    exact ⟨e, he, h1, h2, h3, Or.inr h4.symm⟩⟩

private theorem Paid.imp {New : Envelope p.n → Prop} (h : Paid k Old L)
    (hi : ∀ P, P.signer = k → Old P → New P) : Paid k New L :=
  ⟨h.1, h.2.1, fun b hb => by
    obtain ⟨e, he, h1, h2, h3, h4⟩ := h.2.2 b hb
    exact ⟨e, he, h1, h2, h3, h4.imp_right (hi _ h3)⟩⟩

/-- **A duty** keeps the noted bids paid: a queued envelope is among the candidates of a duty that
drains the queue. -/
private theorem Paid.act (h : Paid k Old L) (d : Duty) :
    Paid k (fun P => Old P ∨ cand P ∈ (Family.act L d).2 ∧ (∀ s, d ≠ .propose s) ∧ d ≠ .attest)
      (Family.act L d).1 := by
  classical
  have own (hr : (Family.act L d).1.released = L.released)
      (ho : (Family.act L d).1.outbox = L.outbox)
      (hf : ∀ e ∈ (Family.act L d).1.offered, e.2 = e.1.digest) (hd : OwnDuty d) :=
    (h.grow (congrArg Prod.fst (act_key_time L d)) (h.2.1.1.act d) hf hr
      (fun e he hE => (keep_inv hE).ownDuty he hd) (fun c hc => ho ▸ hc)).imp
      (New := fun P => Old P ∨ cand P ∈ (Family.act L d).2 ∧ (∀ s, d ≠ .propose s) ∧ d ≠ .attest)
      fun _ _ => Or.inl
  have dr {U : Local ep p} (hU : Paid k Old U)
      (he : Family.act L d = ({U with outbox := [], forwards := []},
        U.outbox ++ U.forwards.map forwardCandidate)) (hd : (∀ s, d ≠ .propose s) ∧ d ≠ .attest) :
      Paid k (fun P => Old P ∨ cand P ∈ (Family.act L d).2 ∧ (∀ s, d ≠ .propose s) ∧ d ≠ .attest)
        (Family.act L d).1 := by
    rw [he]
    exact hU.drain.imp fun _ _ => Or.imp_right fun hc => ⟨List.mem_append_left _ hc, hd⟩
  cases d with
  | retry => exact dr (h.retry _) rfl ⟨nofun, nofun⟩
  | release => exact dr h.release rfl ⟨nofun, nofun⟩
  | receive t =>
    exact dr (List.foldlRecOn (motive := Paid k Old) L.inbox
      (fun u (e : Object p.n × List (Item p.n × Nat)) => Family.process u e.1 e.2)
      (b := {L with time := t, inbox := []}) (h.same rfl rfl rfl rfl rfl rfl)
      fun _ hU e _ => hU.process e.1 e.2) rfl
      ⟨nofun, nofun⟩
  | tick t =>
    let U := publish L none ((Goldilocks.Node.acCall L.key L.node t .tick).1,
      [(Goldilocks.Node.acCall L.key L.node t .tick).2])
    have hb : U.node.ac.blocks = L.node.ac.blocks :=
      (AC.step_blocks (params L) L.key L.node.ac (Goldilocks.Node.frame L.node) t .tick
        nofun).trans (congrArg State.blocks h.2.1.1.eraseState_eq)
    exact dr (U := U) (h.grow rfl (h.2.1.1.of_eq hb rfl) h.2.1.2 rfl (fun e he _ => hb ▸ he)
      (fun c hc => List.mem_append_left _ hc)) rfl ⟨nofun, nofun⟩
  | propose s =>
    refine own ?_ ?_ ?_ (.inl ⟨s, rfl⟩) <;> simp only [Family.act] <;> split
    exacts [rfl, rfl, rfl, rfl, h.2.1.2, h.2.1.2]
  | offer s =>
    refine own ?_ ?_ ?_ (.inr (.inl ⟨s, rfl⟩)) <;> simp only [Family.act] <;> split
    exacts [rfl, rfl, rfl, rfl, List.forall_mem_cons.2 ⟨rfl, h.2.1.2⟩, h.2.1.2]
  | attest =>
    have hf : (Family.act L .attest).1.offered = L.offered := by
      simp only [Family.act]; split; · rfl
      split; · rfl
      split <;> rfl
    refine own ?_ ?_ (hf ▸ h.2.1.2) (.inr (.inr rfl)) <;>
      (simp only [Family.act]; split; · rfl
       split; · rfl
       split <;> rfl)

end Handlers

section Run

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The object that signs an envelope. -/
private abbrev envObj {n : Nat} (P : Envelope n) : Object n :=
  .mk (.signed P.signer .builder) (.data (.ac (.envelope P))) []

omit [DecidableEq V] in
/-- Through the engine steps of an event, every noted bid stays paid: a queued envelope is signed
and released by the duty that drains it. -/
private theorem paid_event {E : Env V} {ρ : Model.Run (epbsFamily ep) E} (y : V)
    (hb : ρ.sel .builder = Finset.univ) (hl : ρ.sel .localDuty = Finset.univ)
    (nd₀ : EngineNode ep E) (Old : Envelope (Fintype.card V) → Prop) :
    EventInd ρ y (fun _ => True) nd₀ fun nd R _ cs => Paid (p := Model.pubOf E) (ρ.ownKey y)
      (fun P => Old P ∨ envObj P ∈ R ∨ envObj P ∈ cs) nd.st where
  record nd R ℓ c cs d h := by
    refine (congrArg (Paid (p := Model.pubOf E) (ρ.ownKey y) _)
      (recordOwnLog_state nd.st c _ d)).mpr ?_
    refine (h.recordOwn c _).imp fun P _ => Or.imp_right fun hP => ?_
    rcases hP with hP | hP
    · exact Or.inl (List.mem_append_left _ hP)
    · rcases List.mem_cons.mp hP with rfl | hP
      · exact Or.inl (List.mem_append_right _ List.mem_cons_self)
      · exact Or.inr hP
  skip nd R ℓ c cs hc h := h.imp fun P _ => Or.imp_right (Or.imp_right fun hP => by
    rcases List.mem_cons.mp hP with rfl | hP
    · cases hc
    · exact hP)
  act nd R ℓ d _ h := by
    have ha := actLog_state nd.st d
    refine (congrArg (Paid (p := Model.pubOf E) (ρ.ownKey y) _) (congrArg Prod.fst ha)).mpr ?_
    refine (h.act d).imp fun P hk hP => ?_
    rw [← ha] at hP
    rcases hP with (hP | hP | hP) | ⟨hP, hd⟩
    · exact Or.inl hP
    · exact Or.inr (Or.inl hP)
    · cases hP
    · refine Or.inr (Or.inr (ρ.mem_signedCandidate.mpr
        ⟨.builder, .data (.ac (.envelope P)), [], List.mem_map.mpr ⟨_, hP, rfl⟩, ?_, ?_, ?_⟩))
      · cases d with
        | propose s => exact absurd rfl (hd.1 s)
        | attest => exact absurd rfl hd.2
        | offer | release => exact hb ▸ Finset.mem_univ _
        | tick | receive | retry => exact hl ▸ Finset.mem_univ _
      · exact hb ▸ Finset.mem_univ _
      · exact congrArg (fun j => (Model.Obj.mk (.signed j .builder)
          (.data (.ac (.envelope P))) [] : Object (Model.pubOf E).n)) hk
  gossip nd R ℓ t h := h.imp fun P _ => Or.imp_right (Or.imp_right fun hP => by cases hP)

variable {r : (epbsSystem ep V).Run}

/-- A held block with a parent is a proposal, up to its payment evidence, that the node has seen
signed. -/
theorem heldBlock_signed {y : V} {i : Nat} (hh : Headers (Reads.atCut r y i))
    {e : Beacon (Fintype.card V) × Time} (he : e ∈ (Reads.atCut r y i).node.ac.blocks)
    (hp : e.1.parent.isSome) :
    (∃ D o, eraseBlock D = e.1 ∧ SignedProposal ep r o D ∧ o ∈ r.2.ViewIdx y i) ∧
      e.1.root ≠ ep.genesisRoot := by
  obtain ⟨-, -, D, hD, hDe⟩ := (headers_iff _).mp hh e he
  have hDr : D.root = e.1.root := by rw [← hDe]; rfl
  have hDt : D ∈ (Reads.atCut r y i).node.fg.tree := by
    change (Reads.atCut r y i).node.fg.blocks D.root = some D
    rw [hDr]; exact hD
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨y⟩
  rcases ((FGProjection.Calls.treeFrom_stateBefore r.2 (hn' := hn) i y).prov hDt).cases with
    hg | ⟨o, ho, it, hm, ha, hb⟩
  · have : e.1.parent = none := by rw [← hDe, hg]; rfl
    rw [this] at hp
    cases hp
  · refine ⟨⟨D, o, hDe, ⟨it, hm, ha, hb⟩, SeenKnown.seen_closure r (seenKnown_atCut r y i) ho⟩, ?_⟩
    rw [← hDr, hb]
    change taggedRoot ep.genesisRoot (r.2.hash it) ≠ _
    unfold taggedRoot
    split <;> omega

/-- **At every cut, a node holds its envelope for each bid that it has noted as released.** -/
theorem paid_atCut (hv : (epbsSystem ep V).Valid r) (y : V) {i : Nat}
    (hi : i ≤ r.2.events.length) : ∀ b ∈ (Reads.atCut r y i).released,
      ∃ e ∈ (Reads.atCut r y i).node.ac.blocks, e.1.acPayload.bid = b ∧ e.1.parent.isSome ∧
        (Reads.atCut r y i).node.ac.holds (paidEnvelope e.1) := by
  have hvS : r.2.ExecutionValid := hv
  suffices h : ∀ i ≤ r.2.events.length, Paid (p := Model.pubOf r.1) (r.2.ownKey y)
      (fun P => (Reads.atCut r y i).node.ac.holds P) (Reads.atCut r y i) by
    intro b hb
    obtain ⟨e, he, h1, h2, -, h3⟩ := (h i hi).2.2 b hb
    refine ⟨e, he, h1, h2, h3.resolve_left fun hc => ?_⟩
    rw [outbox_nil_atCut r hv y i] at hc
    cases hc
  intro i
  induction i with
  | zero =>
    exact fun _ => ⟨rfl, ⟨headers_atCut r y 0, fun _ h => by cases h⟩, fun _ h => by cases h⟩
  | succ i ih =>
    intro hi
    have h := ih (Nat.le_of_succ_le hi)
    have hout := outbox_nil_atCut r hv y i
    let Old : Envelope (Fintype.card V) → Prop := fun P => (Reads.atCut r y i).node.ac.holds P ∨
      (∃ t, r.2.SendsAt y i t) ∧ envObj P ∈ r.2.releasesAt i
    have hind (nd₀) := paid_event (ρ := r.2) y (hvS.selValid .builder) (hvS.selValid .localDuty)
      nd₀ fun P => (Reads.atCut r y i).node.ac.holds P
    have hnext : Paid (p := Model.pubOf r.1) (r.2.ownKey y) Old (Reads.atCut r y (i + 1)) := by
      refine next_cut_cases (r := r) (I := fun U _ => Paid (p := Model.pubOf r.1) (r.2.ownKey y)
        Old U) (h.imp fun _ _ => Or.inl) (fun t he => ?_) (fun o t he => ?_) fun t he => ?_
      · have hw : r.1.awake y t = true := hvS.tick_awake y t (List.mem_of_getElem? he)
        refine (((hind _).tick hw (fun _ _ => trivial)
          ((h.same (U := (Model.protoOf (epbsFamily ep) r.1).clock (Reads.atCut r y i) t
            (Model.mempool r.2.inbox y t)) rfl rfl rfl rfl rfl rfl).imp fun _ _ => Or.inl))).imp
            fun P _ => Or.imp_right ?_
        rintro (hP | hP)
        · refine ⟨⟨t, Or.inl he⟩, ?_⟩
          rw [tickLog_state] at hP
          simpa only [Model.Run.releasesAt, he] using hP
        · cases hP
      · refine (((hind _).deliver (fun _ _ => trivial)
          ((h.same (U := (Model.protoOf (epbsFamily ep) r.1).process (Reads.atCut r y i) o
            (Model.digests (P := Model.protoOf (epbsFamily ep) r.1) r.2.hash o)) rfl rfl rfl rfl
            rfl rfl).imp fun _ _ => Or.inl))).imp
            fun P _ => Or.imp_right ?_
        rintro (hP | hP)
        · refine ⟨⟨t, Or.inr ⟨o, he⟩⟩, ?_⟩
          rw [deliverLog_state] at hP
          simpa only [Model.Run.releasesAt, he] using hP
        · cases hP
      · exact (h.same (U := (restartLog r.2 (r.2.stateBefore i y) y t).1.st) rfl rfl
          (show (eraseState (Reads.atCut r y i).node.ac).blocks = _ from
            congrArg State.blocks h.2.1.1.eraseState_eq) rfl hout.symm rfl).imp
          fun _ _ => Or.inl
    refine ⟨hnext.1, hnext.2.1, fun b hb => ?_⟩
    obtain ⟨e, he, h1, h2, h3, h4⟩ := hnext.2.2 b hb
    refine ⟨e, he, h1, h2, h3, h4.imp_right ?_⟩
    rintro (⟨u, hP⟩ | ⟨⟨t, ht⟩, hP⟩)
    · exact ⟨u, (envelope_step r.2 hv y i).1 hP⟩
    · refine event_holds_released_envelope r rfl ?_ ht hP ?_
      · rfl
      · exact (heldBlock_signed hnext.2.1.1 he h2).2

end Run

end Consensus.EpbsGoldilocks

end
